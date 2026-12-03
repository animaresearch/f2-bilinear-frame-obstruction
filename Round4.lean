import Std
import Std.Tactic

/-!
Round 4: homogeneous fixed frame over F₂, with arbitrary b and d.
This file is intentionally not claimed to have been checked by Lean.
Only propositions are introduced for the unproved full result.
The coefficient extraction hypotheses below are explicit: proving them from
universality and the frame is part of the remaining work.
-/

namespace Round4

abbrev Vec (n : Nat) := Fin n → Bool
abbrev Matrix (rows cols : Nat) := Fin rows → Fin cols → Bool

/-- XOR of a finite indexed family, including the empty family. -/
def xorSum {n : Nat} (f : Fin n → Bool) : Bool :=
  (List.ofFn f).foldl Bool.xor false

/-- The standard F₂ pairing. -/
def dot {n : Nat} (a x : Vec n) : Bool :=
  xorSum (fun k => a k && x k)

/-- A single fixed homogeneous frame. Repetitions and zero forms are allowed. -/
structure Frame (b d t m : Nat) where
  xi : Fin t → Vec 2
  eta : Fin t → Vec (2 * b)
  lam : Fin m → Vec 2
  c : Fin m → Vec (2 * d)

/-- Q is the only target-dependent wiring. It is shared by both slices. -/
abbrev Wiring (m t : Nat) := Fin m → Fin t → Bool

/-- Matrix of the x-slice of the original bilinear circuit. -/
def slice {b d t m : Nat} (F : Frame b d t m)
    (Q : Wiring m t) (x : Vec 2) : Matrix (2 * d) (2 * b) :=
  fun r k => xorSum (fun i => xorSum (fun j =>
    F.c i r && dot (F.lam i) x && Q i j && dot (F.xi j) x && F.eta j k))

/-- The two standard input basis vectors, in order. -/
def e0 : Vec 2 := fun k => decide (k.val = 0)
def e1 : Vec 2 := fun k => decide (k.val = 1)

/-- The bilinear target with prescribed standard-basis slices U and V. -/
def targetSlice {rows cols : Nat} (U V : Matrix rows cols)
    (x : Vec 2) : Matrix rows cols :=
  fun r k => Bool.xor (x ⟨0, by decide⟩ && U r k)
                        (x ⟨1, by decide⟩ && V r k)

/-- One Q must realize the target at every x, including e0 + e1. -/
def Universal {b d t m : Nat} (F : Frame b d t m) : Prop :=
  ∀ U V : Matrix (2 * d) (2 * b),
    ∃ Q : Wiring m t, ∀ x : Vec 2, slice F Q x = targetSlice U V x

/-- The full claimed result, stated as a proposition, not a proved theorem. -/
def Round4Statement : Prop :=
  ∀ (b d t m : Nat), 1 ≤ b → 1 ≤ d →
    t ≤ 3 * b → m ≤ 3 * d →
    ∀ F : Frame b d t m, ¬ Universal F

/--
The three nonzero F₂² form types occur A, B, C times; z counts zero
forms. Each nonzero x activates two types. If each active count is at
least 2k and the total budget is at most 3k, all four counts are forced.
This is a numerical lemma: the identification of frame counts with these
four numbers and the lower bounds are additional obligations.
-/
theorem three_type_counts (A B C z k : Nat)
    (hAB : 2 * k ≤ A + B)
    (hAC : 2 * k ≤ A + C)
    (hBC : 2 * k ≤ B + C)
    (hbudget : A + B + C + z ≤ 3 * k) :
    A = k ∧ B = k ∧ C = k ∧ z = 0 := by
  omega

/--
A fixed Q-bit cannot simultaneously be decoded as 0 and 1. The two
extraction identities must hold for every wiring, not merely for a chosen
wiring. The two extraction functions may differ: each is the coordinate
functional for its own active outer-product basis. This lemma deliberately
does not assume or claim that those bases have already been constructed.
-/
theorem one_bit_collision {m t rows cols : Nat}
    (i : Fin m) (j : Fin t)
    (S T : Wiring m t → Matrix rows cols)
    (U V : Matrix rows cols)
    (decodeS decodeT : Matrix rows cols → Bool)
    (hS : ∀ Q, decodeS (S Q) = Q i j)
    (hT : ∀ Q, decodeT (T Q) = Q i j)
    (hU : decodeS U = false)
    (hV : decodeT V = true) :
    ¬ ∃ Q, S Q = U ∧ T Q = V := by
  intro h
  obtain ⟨Q, hQU, hQV⟩ := h
  have hfalse : Q i j = false := by
    calc
      Q i j = decodeS (S Q) := (hS Q).symm
      _ = decodeS U := congrArg decodeS hQU
      _ = false := hU
  have htrue : Q i j = true := by
    calc
      Q i j = decodeT (T Q) := (hT Q).symm
      _ = decodeT V := congrArg decodeT hQV
      _ = true := hV
  have hbad : false = true := hfalse.symm.trans htrue
  cases hbad

#print axioms three_type_counts
#print axioms one_bit_collision

end Round4
