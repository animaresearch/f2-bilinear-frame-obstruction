# A shared-wire obstruction for homogeneous bilinear frames over F₂

**ANIMA Research**

Can a two-layer frame compute every bilinear map if only the wires between its layers are allowed to change? For dimensions `(2,2,2)`, three products in the first layer and three gates in the second do not suffice. The obstruction is a single wire that a single target forces to be both off and on.

## Model

Let `X = F₂²`, `Y = F₂ⁿ`, `Z = F₂ʳ`. A frame fixes `t` pairs `(ξⱼ,ηⱼ) ∈ X* × Y*` and `m` pairs `(λᵢ,cᵢ) ∈ X* × Z`. Zero and repeated entries are allowed. For a Boolean wiring matrix `Q` its output is

```
pⱼ(x,y) = ξⱼ(x)ηⱼ(y)
hᵢ(x,y) = λᵢ(x) Σⱼ Qᵢⱼ pⱼ(x,y)
out(x,y) = Σᵢ cᵢ hᵢ(x,y).
```

All sums are in F₂. “Homogeneous” here refers to these equations: no offsets or extra direct output wires. “Universal” means that for **every** bilinear target `B : X × Y → Z` there is **one** `Q` with `out(x,y)=B(x,y)` on all inputs. The frame cannot change with `B`, and `Q` cannot change with `x` or `y`. Some wirings may compute nonbilinear functions; the requirement is containment of the target space, not equality of dimensions.

## Results

**Theorem 1 (the two-bit case).** For `n=r=2` there is no universal frame with `t≤3` and `m≤3`.

**Theorem 2 (even dimensions).** For all positive integers `b,d`, if a frame with `n=2b` and `r=2d` is universal, then `t≥3b`, `m≥3d`, and at least one inequality is strict. These are necessary, not sufficient, conditions.

**Proof.** Fix a nonzero `x`. Any linear map `Y→Z` can be the `x`-slice of a bilinear target: multiply that map by a linear form on `X` taking value 1 at `x`. Consequently the `ηⱼ` with `ξⱼ(x)=1` span `Y*`; otherwise every possible output vanishes on a common nonzero input. Likewise the `cᵢ` with `λᵢ(x)=1` span `Z`; otherwise some desired output is outside their span. At least `2b` products and `2d` gates are therefore active on each of the three nonzero slices. Each nonzero form on `X` is active on exactly two. Counting activations gives `6b≤2t` and `6d≤2m`.

Suppose both bounds are equalities. On each slice the active `ηⱼ` and `cᵢ` are bases, and there are no zero `ξⱼ` or `λᵢ`. Exactly `b` input forms and `d` gate forms vanish at each nonzero `x`. Since precisely one nonzero form vanishes there, each of the three form types occurs on both sides. Pick a pair with `λᵢ=ξⱼ`. The two points `u,v` where this form is active are a basis of `X`. Specify **one** target by `B(u,·)=0` and `B(v,·)=cᵢηⱼ`. On each slice the active outer products are a basis of `Hom(Y,Z)` and their coefficients are the corresponding entries of `Q`. Uniqueness forces `Qᵢⱼ=0` at `u` and `Qᵢⱼ=1` at `v`. This proves Theorem 2; take `b=d=1` for Theorem 1.

## Sharpness, scope and credit

Yuki Obuchi's [Bilinear Maps in Fewer AND Gates than Rank, §2–3](https://github.com/ObuchiYuki/bilinear-mc-gap/blob/main/PROOF.md) supplies the model and universal Type A `(t,m)=(4,3)` and Type B `(3,4)` blocks. Theorem 1 makes these two budgets Pareto-optimal in this model. For `b=2,d=1`, take two Type B blocks on disjoint pairs of `y` coordinates and share the four output-side gates. The two groups of wiring columns can be set independently, so their outputs add to any desired target. This gives `(t,m)=(6,4)` and attains the one-extra-gate boundary in this particular case. It does not establish a general sufficiency theorem.

The coefficient 3 comes from the three nonzero points of the *two-dimensional* `X`. This is not a lower bound for unrestricted XOR–AND circuits, for any particular tensor's rank, or for an asymptotic exponent. For the classical circuit model see [Mirwald and Schnorr, *The multiplicative complexity of quadratic Boolean forms* (1992)](https://doi.org/10.1016/0304-3975(92)90235-8). We do not claim priority for either theorem.

## Reproduction

Run `python verify.py` with Python 3.10+ (standard library only). Compare the JSON with `results.json`. It checks all `C(9,3)²=7,056` normalized frames, plus the stated boundary examples. Deleting zero entries and merging duplicates preserves the set of realizable outputs. Padding smaller frames with unused slots preserves realizability in the larger frame; hence an exhaustive negative result at size `(3,3)` rules out smaller budgets. Finite tests do not establish Theorem 2.

`lean Round3.lean` (Lean 4.36.0, no Mathlib) checks separation certificates in the span-of-unit-wires formulation of Theorem 1. The checked file returned exit code 0 in 150.6 seconds. `noUniversal` reports `propext, Quot.sound`; `noThreeSlots` reports `propext, Classical.choice, Quot.sound`. The translation from the displayed circuit equations to the span formulation is mathematical, not a separate Lean equivalence theorem: summing selected unit wires gives exactly the output for that `Q`; the evaluator is linear in `y`, so basis inputs suffice. 

`lean Round4.lean` checks Theorem 2 for all positive `b,d`, without Mathlib. `Round4.theorem2_circuit` proves both lower bounds and rules out simultaneous equality for the displayed circuit equations. `Round4.universal_iff_circuit` proves that all-input realization by one wiring is equivalent to the slice-matrix formulation. At equality the proof uses a surjection between two finite sets of the same size to recover the active wiring uniquely. The checked file returned exit code 0 in 4.1 seconds. The circuit theorem reports `propext, Classical.choice, Quot.sound`; the equivalence reports `propext, Quot.sound`.

AI tools assisted in preparing this work; independent implementations and cross-checks were used to verify the finite calculations.

Code, including Lean sources: [MIT](LICENSE-CODE). Documentation and the accompanying results: [CC BY 4.0](LICENSE-DOCS.md).
