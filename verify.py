#!/usr/bin/env python3
"""Exhaustive fixed-frame verification over GF(2), with no dependencies.

A frame has products p_j = xi_j(x) eta_j(y), gates
h_i = lambda_i(x) sum_j Q_ij p_j, and output sum_i c_i h_i.
Coordinates are bits, least significant first. Q may vary with the target.
The exhaustive search covers normalized (2,2,2; t=3,m=3) frames only.
"""

import itertools
import json
import sys


def parity(value):
    return value.bit_count() & 1


def truth_contributions(products, gates, y_bits, out_bits):
    """Truth-table vectors for the individual entries of the wiring matrix."""
    vectors = []
    for lam, output in gates:
        for xi, eta in products:
            vector = 0
            for x in range(4):
                for y in range(1 << y_bits):
                    if parity(lam & x) and parity(xi & x) and parity(eta & y):
                        vector |= output << ((x * (1 << y_bits) + y) * out_bits)
            vectors.append(vector)
    return vectors


def truth_targets(y_bits, out_bits):
    """All truth tables of bilinear targets, built from their basis tables."""
    basis = []
    for xb in range(2):
        for yb in range(y_bits):
            for ob in range(out_bits):
                vector = 0
                for x in range(4):
                    for y in range(1 << y_bits):
                        if (x >> xb) & 1 and (y >> yb) & 1:
                            vector |= 1 << ((x * (1 << y_bits) + y) * out_bits + ob)
                basis.append(vector)
    tables = [0]
    for vector in basis:
        tables += [table ^ vector for table in tables]
    return tables


def wiring_universal(products, gates, y_bits=2, out_bits=2):
    """Enumerate every wiring XOR, then test every bilinear truth table."""
    reachable = [0]
    for vector in truth_contributions(products, gates, y_bits, out_bits):
        reachable += [table ^ vector for table in reachable]
    available = set(reachable)
    return all(target in available for target in truth_targets(y_bits, out_bits))


def section_vectors(products, gates, y_bits, out_bits):
    """Represent each wiring entry by its three nonzero-x linear sections."""
    vectors = []
    for lam, output in gates:
        for xi, eta in products:
            vector = 0
            for x in (1, 2, 3):
                if parity(lam & x) and parity(xi & x):
                    for yb in range(y_bits):
                        for ob in range(out_bits):
                            if (eta >> yb) & 1 and (output >> ob) & 1:
                                bit = (x - 1) * y_bits * out_bits + yb * out_bits + ob
                                vector |= 1 << bit
            vectors.append(vector)
    return vectors


def section_targets(y_bits, out_bits):
    """Basis of bilinear targets represented on all three nonzero x sections."""
    targets = []
    for xb in range(2):
        for yb in range(y_bits):
            for ob in range(out_bits):
                vector = 0
                for x in (1, 2, 3):
                    if (x >> xb) & 1:
                        bit = (x - 1) * y_bits * out_bits + yb * out_bits + ob
                        vector |= 1 << bit
                targets.append(vector)
    return targets


def insert_basis(pivots, vector):
    while vector:
        pivot = vector.bit_length() - 1
        if pivot not in pivots:
            pivots[pivot] = vector
            return True
        vector ^= pivots[pivot]
    return False


def contained(pivots, vector):
    while vector:
        pivot = vector.bit_length() - 1
        if pivot not in pivots:
            return False
        vector ^= pivots[pivot]
    return True


def rank_check(products, gates, y_bits=2, out_bits=2):
    """GF(2) elimination on sections, checking each target basis vector."""
    pivots = {}
    for vector in section_vectors(products, gates, y_bits, out_bits):
        insert_basis(pivots, vector)
    results = [contained(pivots, target) for target in section_targets(y_bits, out_bits)]
    return results, len(pivots)


def main():
    if len(sys.argv) != 1:
        print('This verifier takes no arguments.', file=sys.stderr)
        return 2

    # Type A: four coordinate products and three diagonal/sum gates.
    type_a_products = [(1, 1), (1, 2), (2, 1), (2, 2)]
    type_a_gates = [(1, 1), (2, 2), (3, 3)]
    # Type B: three matching products and all coordinate gates.
    type_b_products = [(1, 1), (2, 2), (3, 3)]
    type_b_gates = [(1, 1), (1, 2), (2, 1), (2, 2)]
    zero_products = [(0, 0)] * 3
    zero_gates = [(0, 0)] * 3

    controls = {}
    for name, products, gates, expected in (
        ('type_a', type_a_products, type_a_gates, True),
        ('type_b', type_b_products, type_b_gates, True),
        ('zero', zero_products, zero_gates, False),
    ):
        truth = wiring_universal(products, gates)
        checks, rank = rank_check(products, gates)
        rank_result = all(checks)
        controls[name] = {'truth_table': truth, 'section_rank': rank_result,
                          'rank': rank, 'expected': expected,
                          'pass': truth == expected and rank_result == expected}

    # Products in the two y blocks have separate Q columns. The same four
    # gates are shared; their wiring coefficients are independent per block.
    large_products = type_b_products + [(xi, eta << 2) for xi, eta in type_b_products]
    large_checks, large_rank = rank_check(large_products, type_b_gates, 4, 2)
    large = {'products': len(large_products), 'gates': len(type_b_gates),
             'target_basis_count': len(large_checks),
             'target_basis_membership': large_checks,
             'rank': large_rank, 'universal': all(large_checks)}

    pairs = list(itertools.product((1, 2, 3), repeat=2))
    triples = list(itertools.combinations(pairs, 3))
    truth_ids = []
    rank_ids = []
    disagreements = []
    for ti, products in enumerate(triples):
        for mi, gates in enumerate(triples):
            frame_id = ti * len(triples) + mi
            truth = wiring_universal(products, gates)
            checks, _ = rank_check(products, gates)
            rank_result = all(checks)
            if truth:
                truth_ids.append(frame_id)
            if rank_result:
                rank_ids.append(frame_id)
            if truth != rank_result:
                disagreements.append(frame_id)

    passed = (len(triples) == 84 and all(c['pass'] for c in controls.values())
              and len(large_checks) == 16 and all(large_checks)
              and not disagreements)
    result = {'normalized': {'tested': len(triples) ** 2,
                             'truth_table_ids': truth_ids,
                             'section_rank_ids': rank_ids,
                             'disagreements': disagreements},
              'controls': controls, 'large_witness': large, 'pass': passed}
    print(json.dumps(result, sort_keys=True, separators=(',', ':')))
    return 0 if passed else 1


if __name__ == '__main__':
    sys.exit(main())