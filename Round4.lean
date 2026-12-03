import Std
import Std.Tactic

/-! Homogeneous fixed frames over F₂, with arbitrary positive b and d. -/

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

/-- Original joint budget obstruction. -/
def Round4Statement : Prop :=
  ∀ (b d t m : Nat), 1 ≤ b → 1 ≤ d →
    t ≤ 3 * b → m ≤ 3 * d →
    ∀ F : Frame b d t m, ¬ Universal F

/--
The three nonzero F₂² form types occur A, B, C times; z counts zero
forms. Each nonzero x activates two types. If each active count is at
least 2k and the total budget is at most 3k, all four counts are forced.
The general proof below establishes the active-count conditions directly.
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
functional for its own active outer-product basis. The main proof below proves uniqueness by counting active wirings.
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


/-- Active index count for a Boolean mask. -/
def cnt {n : Nat} (a : Vec n) : Nat := (List.ofFn a).count true
def onX {n : Nat} (f : Fin n → Vec 2) (x : Vec 2) : Vec n := fun i => dot (f i) x
def both : Vec 2 := fun _ => true
end Round4

namespace Round4

/-- Extend a function on `Fin n` by prepending one value. -/
private def prepend {α : Type} {n : Nat} (a : α) (g : Fin n → α) : Fin (n + 1) → α :=
  Fin.cases a g

/-- Enumerate all functions on `Fin n` by choosing the head and then the tail. -/
private def enumFns {α : Type} (values : List α) : (n : Nat) → List (Fin n → α)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 => values.flatMap fun a => (enumFns values n).map (prepend a)

private theorem mem_enumFns {α : Type} {values : List α}
    (full : ∀ a, a ∈ values) (n : Nat) (g : Fin n → α) : g ∈ enumFns values n := by
  induction n with
  | zero =>
    have he : g = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
    simp [enumFns, he]
  | succ n ih =>
    have he : prepend (g 0) (fun i : Fin n => g i.succ) = g := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    exact List.mem_flatMap.mpr ⟨g 0, full _,
      List.mem_map.mpr ⟨_, ih (fun i => g i.succ), he⟩⟩

private theorem nodup_enumFns {α : Type} {values : List α}
    (distinct : values.Nodup) (n : Nat) : (enumFns values n).Nodup := by
  induction n with
  | zero => simp [enumFns]
  | succ n ih =>
    change List.Pairwise (fun x y => x ≠ y)
      (values.flatMap fun a => (enumFns values n).map (prepend a))
    rw [List.pairwise_flatMap]
    constructor
    · intro a _
      rw [List.pairwise_map]
      apply ih.imp
      intro g k hneq he
      apply hneq
      funext i
      exact congrFun he i.succ
    · apply distinct.imp
      intro a b hneq x hx y hy he
      obtain ⟨g, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hy
      exact hneq (congrFun he 0)

private theorem length_flatMap_const {α β : Type} (xs : List α) (f : α → List β)
    (k : Nat) (hc : ∀ a, (f a).length = k) : (xs.flatMap f).length = xs.length * k := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [List.flatMap_cons, hc, ih, Nat.succ_mul, Nat.add_comm]

private theorem length_enumFns {α : Type} (values : List α) (n : Nat) :
    (enumFns values n).length = values.length ^ n := by
  induction n with
  | zero => simp [enumFns]
  | succ n ih =>
    change (values.flatMap fun a => (enumFns values n).map (prepend a)).length = _
    rw [length_flatMap_const values _ (enumFns values n).length (fun _ => List.length_map _),
      ih, Nat.pow_succ, Nat.mul_comm]

private def vecs (n : Nat) : List (Vec n) := enumFns [false, true] n

private theorem mem_vecs (n : Nat) (v : Vec n) : v ∈ vecs n :=
  mem_enumFns (fun b => by cases b <;> simp) n v

private theorem nodup_vecs (n : Nat) : (vecs n).Nodup :=
  nodup_enumFns (by simp) n

private theorem length_vecs (n : Nat) : (vecs n).length = 2 ^ n :=
  length_enumFns [false, true] n

private def matrices (p q : Nat) : List (Matrix p q) := enumFns (vecs q) p

private theorem length_matrices (p q : Nat) : (matrices p q).length = 2 ^ (q * p) := by
  rw [matrices, length_enumFns, length_vecs, Nat.pow_mul]

/-- A surjection must cover the duplicate-free target list with its source image. -/
private theorem length_le_of_surj {α β : Type} (xs : List α) (ys : List β)
    (hy : ys.Nodup) (f : α → β) (hf : ∀ y, ∃ x, f x = y)
    (hxs : ∀ x, x ∈ xs) : ys.length ≤ xs.length := by
  have hsub : ys ⊆ xs.map f := by
    intro y _
    obtain ⟨x, hx⟩ := hf y
    exact List.mem_map.mpr ⟨x, hxs x, hx⟩
  simpa using hy.length_le_of_subset hsub

/-- If two inputs have the same image, deleting one still covers the whole target. -/
private theorem inj_of_surj_endomap {α : Type} (xs : List α) (hn : xs.Nodup)
    (hxs : ∀ x, x ∈ xs) (f : α → α) (hf : ∀ y, ∃ x, f x = y)
    {u v : α} (he : f u = f v) : u = v := by
  classical
  apply Classical.byContradiction
  intro hne
  have hsub : xs ⊆ (xs.erase u).map f := by
    intro y _
    obtain ⟨w, hw⟩ := hf y
    by_cases huw : w = u
    · subst w
      exact List.mem_map.mpr ⟨v, (List.mem_erase_of_ne (Ne.symm hne)).mpr (hxs v), he.symm.trans hw⟩
    · exact List.mem_map.mpr ⟨w, (List.mem_erase_of_ne huw).mpr (hxs w), hw⟩
  have hle := hn.length_le_of_subset hsub
  rw [List.length_map, List.length_erase_of_mem (hxs u)] at hle
  have hpos : 0 < xs.length := List.length_pos_of_mem (hxs u)
  omega

theorem surj_dim {p q : Nat} (f : Vec p → Vec q) (h : ∀ y, ∃ x, f x = y) : q ≤ p := by
  have hle := length_le_of_surj (vecs p) (vecs q) (nodup_vecs q) f h (mem_vecs p)
  rw [length_vecs, length_vecs] at hle
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : Nat))).mp hle

theorem square_rect_inj {p q : Nat} (f : Matrix p q → Matrix p q)
    (h : ∀ y, ∃ x, f x = y) {u v} (he : f u = f v) : u = v :=
  inj_of_surj_endomap (matrices p q) (nodup_enumFns (nodup_vecs q) p)
    (mem_enumFns (mem_vecs q) p) f h he

end Round4

namespace Round4

private theorem cnt_succ {n : Nat} (a : Vec (n + 1)) :
    cnt a = (if a 0 then 1 else 0) + cnt (fun i : Fin n => a i.succ) := by
  cases h : a 0 <;> simp [cnt, List.ofFn_succ, h, Nat.add_comm]

private theorem dot_e0_eq (v : Vec 2) : dot v e0 = v 0 := by
  simp only [dot, xorSum, List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil]
  change Bool.xor (Bool.xor false (v 0 && true)) (v 1 && false) = v 0
  simp

private theorem dot_e1_eq (v : Vec 2) : dot v e1 = v 1 := by
  simp only [dot, xorSum, List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil]
  change Bool.xor (Bool.xor false (v 0 && false)) (v 1 && true) = v 1
  simp

private theorem dot_both_eq (v : Vec 2) : dot v both = Bool.xor (v 0) (v 1) := by
  simp only [dot, xorSum, List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil]
  change Bool.xor (Bool.xor false (v 0 && true)) (v 1 && true) = Bool.xor (v 0) (v 1)
  simp

-- The zero form activates no slice; each nonzero form activates exactly two.
private theorem head_activations (v : Vec 2) :
    (if dot v e0 then 1 else 0) + (if dot v e1 then 1 else 0) +
      (if dot v both then 1 else 0) = (if v 0 || v 1 then 2 else 0) := by
  rw [dot_e0_eq, dot_e1_eq, dot_both_eq]
  cases v 0 <;> cases v 1 <;> decide

private theorem activation_sum_le {n : Nat} (f : Fin n → Vec 2) :
    cnt (onX f e0) + cnt (onX f e1) + cnt (onX f both) ≤ 2 * n := by
  induction n with
  | zero => simp [cnt]
  | succ n ih =>
      have ht := ih (fun i : Fin n => f i.succ)
      rw [cnt_succ, cnt_succ, cnt_succ]
      change (if dot (f 0) e0 then 1 else 0) + cnt (onX (fun i : Fin n => f i.succ) e0) +
        ((if dot (f 0) e1 then 1 else 0) + cnt (onX (fun i : Fin n => f i.succ) e1)) +
        ((if dot (f 0) both then 1 else 0) + cnt (onX (fun i : Fin n => f i.succ) both)) ≤
        2 * (n + 1)
      have hh := head_activations (f 0)
      have hb : (if f 0 0 || f 0 1 then (2 : Nat) else 0) ≤ 2 := by
        split <;> decide
      omega

private theorem disjoint_count_le {n : Nat} (a b : Vec n)
    (h : ∀ i, ¬ (a i = true ∧ b i = true)) : cnt a + cnt b ≤ n := by
  induction n with
  | zero => simp [cnt]
  | succ n ih =>
      have ht := ih (fun i : Fin n => a i.succ) (fun i : Fin n => b i.succ)
        (fun i => h i.succ)
      have hb : (if a 0 then (1 : Nat) else 0) + (if b 0 then 1 else 0) ≤ 1 := by
        cases ha : a 0 <;> cases hb : b 0 <;> simp_all
      rw [cnt_succ, cnt_succ]
      omega

theorem budget_counts {n k : Nat} (f : Fin n → Vec 2)
    (h0 : 2 * k ≤ cnt (onX f e0)) (h1 : 2 * k ≤ cnt (onX f e1))
    (h2 : 2 * k ≤ cnt (onX f both)) : 3 * k ≤ n := by
  have hs := activation_sum_le f
  omega

theorem tight_counts {n k : Nat} (f : Fin n → Vec 2)
    (h0 : 2 * k ≤ cnt (onX f e0)) (h1 : 2 * k ≤ cnt (onX f e1))
    (h2 : 2 * k ≤ cnt (onX f both)) (hn : n = 3 * k) (hk : 0 < k) :
    cnt (onX f e0) = 2 * k ∧ cnt (onX f e1) = 2 * k ∧
      ∃ i, onX f e0 i = true ∧ onX f e1 i = true := by
  have hs := activation_sum_le f
  refine ⟨by omega, by omega, ?_⟩
  apply Classical.byContradiction
  intro h
  have hd := disjoint_count_le (onX f e0) (onX f e1) (fun i hi => h ⟨i, hi⟩)
  omega

end Round4

namespace Round4

def tail {n : Nat} (a : Vec (n+1)) : Vec n := fun i => a i.succ

theorem cnt_true {n : Nat} (a : Vec (n+1)) (h : a 0 = true) :
    cnt a = cnt (tail a) + 1 := by
  simp only [cnt, List.ofFn_succ, List.count_cons, h]
  rfl

theorem cnt_false {n : Nat} (a : Vec (n+1)) (h : a 0 = false) :
    cnt a = cnt (tail a) := by
  simp only [cnt, List.ofFn_succ, List.count_cons, h]
  rfl

theorem not_true_false (b : Bool) (h : b ≠ true) : b = false := by
  cases b <;> simp_all

def expand : {n : Nat} → (a : Vec n) → Vec (cnt a) → Vec n
  | 0, _, _ => fun i => Fin.elim0 i
  | _n+1, a, u =>
    if h : a 0 = true then
      Fin.cases (u (Fin.cast (cnt_true a h).symm 0))
        (fun i => expand (tail a) (fun j => u (Fin.cast (cnt_true a h).symm j.succ)) i)
    else
      have hf : a 0 = false := not_true_false _ h
      Fin.cases false
        (fun i => expand (tail a) (fun j => u (Fin.cast (cnt_false a hf).symm j)) i)

def compress : {n : Nat} → (a : Vec n) → Vec n → Vec (cnt a)
  | 0, a, _ => fun i => Fin.elim0 (Fin.cast (by simp [cnt]) i)
  | n+1, a, w =>
    if h : a 0 = true then
      fun j => Fin.cases (w 0) (fun i => compress (tail a) (tail w) i) (Fin.cast (cnt_true a h) j)
    else
      have hf : a 0 = false := not_true_false _ h
      fun j => compress (tail a) (tail w) (Fin.cast (cnt_false a hf) j)

theorem expand_compress {n} (a w : Vec n) (i : Fin n) (h : a i = true) :
    expand a (compress a w) i = w i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ ?_ i h
    · intro hi
      simp [expand, compress, hi]
    · intro j hj
      by_cases ha : a 0 = true
      · simp [expand, compress, ha, ih (tail a) (tail w) j hj, tail]
      · have hf : a 0 = false := not_true_false _ ha
        simp [expand, compress, ha, ih (tail a) (tail w) j hj, tail]

theorem expand_off {n} (a : Vec n) (u : Vec (cnt a)) (i : Fin n)
    (h : a i = false) : expand a u i = false := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ ?_ i h
    · intro hi
      simp [expand, hi]
    · intro j hj
      by_cases ha : a 0 = true
      · simp [expand, ha, ih (tail a) _ j hj]
      · simp [expand, ha, ih (tail a) _ j hj]
theorem expand_congr_active {n} (a : Vec n) (u v : Vec (cnt a))
    (h : ∀ i, a i = true → expand a u i = expand a v i) : u = v := by
  induction n with
  | zero =>
    funext j
    exact Fin.elim0 (Fin.cast (by simp [cnt]) j)
  | succ n ih =>
    by_cases ha : a 0 = true
    · have hz : u (Fin.cast (cnt_true a ha).symm 0) = v (Fin.cast (cnt_true a ha).symm 0) := by
        simpa [expand, ha] using h 0 ha
      have ht : (fun (j : Fin (cnt (tail a))) => u (Fin.cast (cnt_true a ha).symm j.succ)) =
          (fun (j : Fin (cnt (tail a))) => v (Fin.cast (cnt_true a ha).symm j.succ)) := by
        apply ih (tail a)
        intro j hj
        simpa [expand, ha] using h j.succ hj
      funext j
      have hj : Fin.cast (cnt_true a ha).symm (Fin.cast (cnt_true a ha) j) = j := by simp
      rw [← hj]
      generalize Fin.cast (cnt_true a ha) j = k
      refine Fin.cases ?_ ?_ k
      · exact hz
      · intro k
        exact congrFun ht k
    · have hf : a 0 = false := not_true_false _ ha
      have ht : (fun j => u (Fin.cast (cnt_false a hf).symm j)) =
          (fun j => v (Fin.cast (cnt_false a hf).symm j)) := by
        apply ih (tail a)
        intro j hj
        simpa [expand, ha] using h j.succ hj
      funext j
      have hj : Fin.cast (cnt_false a hf).symm (Fin.cast (cnt_false a hf) j) = j := by simp
      rw [← hj]
      exact congrFun ht _
end Round4

namespace Round4

private theorem foldl_xor_init (l : List Bool) (a : Bool) :
    l.foldl Bool.xor a = Bool.xor a (l.foldl Bool.xor false) := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [ih (Bool.xor a b), ih b, Bool.xor_assoc]

theorem xorSum_zero (f : Fin 0 → Bool) : xorSum f = false := by
  simp [xorSum]

theorem xorSum_succ {n : Nat} (f : Fin (n + 1) → Bool) :
    xorSum f = Bool.xor (f 0) (xorSum (fun i => f i.succ)) := by
  simp only [xorSum, List.ofFn_succ, List.foldl_cons, Bool.false_xor]
  exact foldl_xor_init _ _

theorem xorSum_false (n : Nat) : xorSum (fun _ : Fin n => false) = false := by
  induction n with
  | zero => exact xorSum_zero _
  | succ n ih => rw [xorSum_succ, Bool.false_xor, ih]

theorem xorSum_and_left {n : Nat} (a : Bool) (f : Fin n → Bool) :
    xorSum (fun i => a && f i) = (a && xorSum f) := by
  induction n with
  | zero => simp [xorSum_zero]
  | succ n ih =>
    simp only [xorSum_succ, ih, Bool.and_xor_distrib_left]

theorem xorSum_and_right {n : Nat} (f : Fin n → Bool) (a : Bool) :
    xorSum (fun i => f i && a) = (xorSum f && a) := by
  simpa only [Bool.and_comm] using xorSum_and_left a f

theorem xorSum_xor {n : Nat} (f g : Fin n → Bool) :
    xorSum (fun i => Bool.xor (f i) (g i)) = Bool.xor (xorSum f) (xorSum g) := by
  induction n with
  | zero => simp [xorSum_zero]
  | succ n ih =>
    simp only [xorSum_succ, ih, Bool.xor_assoc, Bool.xor_left_comm]

theorem xorSum_comm {m n : Nat} (f : Fin m → Fin n → Bool) :
    xorSum (fun i => xorSum (fun j => f i j)) =
      xorSum (fun j => xorSum (fun i => f i j)) := by
  induction m with
  | zero => simp [xorSum_zero, xorSum_false]
  | succ m ih =>
    simp only [xorSum_succ (n := m), xorSum_xor, ih]

/-- A Boolean linear combination of the given vectors. -/
def combination {n p} (g : Fin n → Vec p) (w : Vec n) : Vec p :=
  fun k => xorSum (fun j => w j && g j k)

/-- Each row lies in the span of the input forms active at `x`. -/
theorem slice_row {b d t m} (F : Frame b d t m) (Q : Wiring m t)
    (x : Vec 2) (r : Fin (2*d)) :
    ∃ w : Vec t, (∀ j, onX F.xi x j = false → w j = false) ∧
      ∀ k, slice F Q x r k = combination F.eta w k := by
  refine ⟨fun j => xorSum (fun i => F.c i r && onX F.lam x i && Q i j && onX F.xi x j), ?_, ?_⟩
  · intro j hj
    simp only [hj, Bool.and_false, xorSum_false]
  · intro k
    unfold slice combination onX
    rw [xorSum_comm]
    simp only [xorSum_and_right]

/-- Each column lies in the span of the output vectors active at `x`. -/
theorem slice_col {b d t m} (F : Frame b d t m) (Q : Wiring m t)
    (x : Vec 2) (k : Fin (2*b)) :
    ∃ w : Vec m, (∀ i, onX F.lam x i = false → w i = false) ∧
      ∀ r, slice F Q x r k = combination F.c w r := by
  refine ⟨fun i => xorSum (fun j => onX F.lam x i && Q i j && onX F.xi x j && F.eta j k), ?_, ?_⟩
  · intro i hi
    simp only [hi, Bool.false_and, xorSum_false]
  · intro r
    unfold slice combination onX
    apply congrArg xorSum
    funext i
    rw [← xorSum_and_right]
    apply congrArg xorSum
    funext j
    ac_rfl

/-- Product layer: `p_j(x,y) = ξ_j(x) η_j(y)`. -/
def circuitProduct {b d t m} (F : Frame b d t m)
    (x : Vec 2) (y : Vec (2*b)) (j : Fin t) : Bool :=
  onX F.xi x j && dot (F.eta j) y

/-- Gate layer: `h_i(x,y) = λ_i(x) Σ_j Q_ij p_j(x,y)`. -/
def circuitGate {b d t m} (F : Frame b d t m) (Q : Wiring m t)
    (x : Vec 2) (y : Vec (2*b)) (i : Fin m) : Bool :=
  onX F.lam x i && xorSum (fun j => Q i j && circuitProduct F x y j)

/-- Original circuit evaluation: `out(x,y) = Σ_i c_i h_i(x,y)`. -/
def circuitOut {b d t m} (F : Frame b d t m) (Q : Wiring m t)
    (x : Vec 2) (y : Vec (2*b)) : Vec (2*d) :=
  fun r => xorSum (fun i => F.c i r && circuitGate F Q x y i)

/-- Evaluating the original circuit is exactly multiplication by its x-slice. -/
theorem circuitOut_eq_slice_mul {b d t m} (F : Frame b d t m) (Q : Wiring m t)
    (x : Vec 2) (y : Vec (2*b)) :
    circuitOut F Q x y = fun r => dot (slice F Q x r) y := by
  funext r
  let a (i : Fin m) := onX F.lam x i
  let u (j : Fin t) := onX F.xi x j
  let term (i : Fin m) (j : Fin t) (k : Fin (2*b)) :=
    F.c i r && a i && Q i j && u j && F.eta j k && y k
  calc
    circuitOut F Q x y r = xorSum (fun i => xorSum (fun j => xorSum (term i j))) := by
      change xorSum (fun i => F.c i r && (a i && xorSum (fun j =>
        Q i j && (u j && xorSum (fun k => F.eta j k && y k))))) = _
      simp only [← xorSum_and_left, term, Bool.and_assoc]
    _ = xorSum (fun k => xorSum (fun i => xorSum (fun j => term i j k))) := by
      rw [xorSum_comm (fun k i => xorSum (fun j => term i j k))]
      apply congrArg xorSum
      funext i
      exact xorSum_comm (term i)
    _ = dot (slice F Q x r) y := by
      change _ = xorSum (fun k => xorSum (fun i => xorSum (fun j =>
        F.c i r && a i && Q i j && u j && F.eta j k)) && y k)
      simp only [← xorSum_and_right, term]

private theorem dot_unit {n : Nat} (f : Vec n) (k : Fin n) :
    dot f (fun l => decide (l = k)) = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    refine Fin.cases ?_ (fun k' => ?_) k
    · simp [dot, xorSum_succ, xorSum_false, Fin.succ_ne_zero]
    · have hzero : (0 : Fin (n + 1)) ≠ k'.succ := Ne.symm (Fin.succ_ne_zero _)
      simpa [dot, xorSum_succ, hzero] using
        (ih (fun l => f l.succ) k')

/-- The same wiring realizes target matrices on every x iff it realizes their
matrix-vector evaluations on every input pair. -/
theorem circuit_realizes_iff_slice {b d t m} (F : Frame b d t m) (Q : Wiring m t)
    (M : Vec 2 → Matrix (2*d) (2*b)) :
    (∀ x y, circuitOut F Q x y = fun r => dot (M x r) y) ↔
      ∀ x, slice F Q x = M x := by
  constructor
  · intro h x
    funext r k
    have h' := congrFun (h x (fun l => decide (l = k))) r
    rw [circuitOut_eq_slice_mul] at h'
    simpa only [dot_unit] using h'
  · intro h x y
    rw [circuitOut_eq_slice_mul, h x]

end Round4

namespace Round4

private def Onto {α β : Type} (f : α → β) := ∀ y, ∃ x, f x = y

/-- Every nonzero slice of a universal frame realizes all matrices. -/
theorem slice_onto {b d t m} (F : Frame b d t m) (h : Universal F) (x : Vec 2)
    (hx : x 0 = true ∨ x 1 = true) : Onto (fun Q => slice F Q x) := by
  intro A
  rcases hx with hx | hx
  · obtain ⟨Q,hQ⟩ := h A (fun _ _ => false)
    refine ⟨Q, (hQ x).trans ?_⟩
    funext r k; simp [targetSlice, hx]
  · obtain ⟨Q,hQ⟩ := h (fun _ _ => false) A
    refine ⟨Q, (hQ x).trans ?_⟩
    funext r k; simp [targetSlice, hx]

private theorem supported_eq {n} (a w : Vec n) (h : ∀ i, a i = false → w i = false) :
    expand a (compress a w) = w := by
  funext i
  cases he : a i
  · exact (expand_off a _ i he).trans (h i he).symm
  · exact expand_compress a w i he

/-- Each row and column ranges over its full Boolean vector space; count the available coefficients. -/
theorem active_bounds {b d t m} (F : Frame b d t m) (hb : 0 < b) (hd : 0 < d)
    (x : Vec 2) (H : Onto (fun Q => slice F Q x)) :
    2*b ≤ cnt (onX F.xi x) ∧ 2*d ≤ cnt (onX F.lam x) := by
  constructor
  · apply surj_dim (fun u => combination F.eta (expand (onX F.xi x) u))
    intro y
    obtain ⟨Q,hQ⟩ := H (fun _ => y)
    let r : Fin (2*d) := ⟨0, by omega⟩
    obtain ⟨w,hw,he⟩ := slice_row F Q x r
    refine ⟨compress _ w, ?_⟩
    rw [supported_eq _ _ hw]
    funext k; exact (he k).symm.trans (congrFun (congrFun hQ r) k)
  · apply surj_dim (fun u => combination F.c (expand (onX F.lam x) u))
    intro y
    obtain ⟨Q,hQ⟩ := H (fun r _ => y r)
    let k : Fin (2*b) := ⟨0, by omega⟩
    obtain ⟨w,hw,he⟩ := slice_col F Q x k
    refine ⟨compress _ w, ?_⟩
    rw [supported_eq _ _ hw]
    funext r; exact (he r).symm.trans (congrFun (congrFun hQ r) k)

/-- Only the active rectangle of a wiring is visible on this slice. -/
private theorem slice_local {b d t m} (F : Frame b d t m) (x : Vec 2) (Q R : Wiring m t)
    (h : ∀ i j, onX F.lam x i = true → onX F.xi x j = true → Q i j = R i j) :
    slice F Q x = slice F R x := by
  funext r k
  unfold slice
  apply congrArg xorSum; funext i
  apply congrArg xorSum; funext j
  cases hi : dot (F.lam i) x <;> cases hj : dot (F.xi j) x <;> simp only [Bool.and_false, Bool.false_and, Bool.and_true]
  rw [h i j hi hj]

private def packRect {m t} (a : Vec m) (b : Vec t) (Q : Wiring m t) : Matrix (cnt a) (cnt b) :=
  fun i => compress b (fun j => compress a (fun s => Q s j) i)
private def unpackRect {m t} (a : Vec m) (b : Vec t) (P : Matrix (cnt a) (cnt b)) : Wiring m t :=
  fun i j => expand a (fun s => expand b (P s) j) i
private theorem recover_bit {m t} (a : Vec m) (b : Vec t) (Q : Wiring m t) (i : Fin m) (j : Fin t)
    (ha : a i = true) (hb : b j = true) : unpackRect a b (packRect a b Q) i j = Q i j := by
  unfold unpackRect packRect
  simp only [expand_compress _ _ _ hb, expand_compress _ _ _ ha]

private theorem rect_inj {p q r s} (hp : p = r) (hq : q = s) (f : Matrix p q → Matrix r s)
    (h : Onto f) {u v} (e : f u = f v) : u = v := by
  subst r; subst s; exact square_rect_inj f h e

/-- At the tight counts, a surjection between equally large rectangles is injective. -/
theorem wire_unique {b d t m} (F : Frame b d t m) (x : Vec 2)
    (H : Onto (fun Q => slice F Q x)) (ht : cnt (onX F.xi x) = 2*b) (hm : cnt (onX F.lam x) = 2*d)
    (Q R : Wiring m t) (he : slice F Q x = slice F R x) (i : Fin m) (j : Fin t)
    (hi : onX F.lam x i = true) (hj : onX F.xi x j = true) : Q i j = R i j := by
  let a := onX F.lam x
  let z := onX F.xi x
  let f := fun (P : Matrix (cnt a) (cnt z)) => slice F (unpackRect a z P) x
  have hfac (T : Wiring m t) : f (packRect a z T) = slice F T x :=
    slice_local F x _ T (recover_bit a z T)
  have ho : Onto f := by
    intro y; obtain ⟨T,hT⟩ := H y; exact ⟨packRect a z T,(hfac T).trans hT⟩
  have eqp := rect_inj hm ht f ho ((hfac Q).trans (he.trans (hfac R).symm))
  exact (recover_bit a z Q i j hi hj).symm.trans ((congrArg (fun P => unpackRect a z P i j) eqp).trans (recover_bit a z R i j hi hj))

/-- Theorem 2, including both separate lower bounds and strictness. -/
theorem theorem2 {b d t m : Nat} (hb : 0 < b) (hd : 0 < d) (F : Frame b d t m) (h : Universal F) :
    3*b ≤ t ∧ 3*d ≤ m ∧ (3*b < t ∨ 3*d < m) := by
  have h0 := slice_onto F h e0 (Or.inl rfl)
  have h1 := slice_onto F h e1 (Or.inr rfl)
  have h2 := slice_onto F h both (Or.inl rfl)
  obtain ⟨t0,m0⟩ := active_bounds F hb hd _ h0
  obtain ⟨t1,m1⟩ := active_bounds F hb hd _ h1
  obtain ⟨t2,m2⟩ := active_bounds F hb hd _ h2
  have ht := budget_counts F.xi t0 t1 t2
  have hm := budget_counts F.lam m0 m1 m2
  refine ⟨ht,hm,?_⟩
  by_cases st : 3*b < t
  · exact Or.inl st
  by_cases sm : 3*d < m
  · exact Or.inr sm
  obtain ⟨et0,et1,j,hj0,hj1⟩ := tight_counts F.xi t0 t1 t2 (by omega) hb
  obtain ⟨em0,em1,i,hi0,hi1⟩ := tight_counts F.lam m0 m1 m2 (by omega) hd
  let C : Wiring m t := fun _ _ => false
  let D : Wiring m t := fun i' j' => decide (i' = i ∧ j' = j)
  let U := slice F C e0
  let V := slice F D e1
  obtain ⟨Q,hQ⟩ := h U V
  have hU : slice F Q e0 = U := by
    refine (hQ e0).trans ?_
    funext r k; change (U r k ^^ false) = U r k; simp
  have hV : slice F Q e1 = V := by
    refine (hQ e1).trans ?_
    funext r k; change (false ^^ (true && V r k)) = V r k; simp
  have off := wire_unique F e0 h0 et0 em0 Q C hU i j hi0 hj0
  have onv := wire_unique F e1 h1 et1 em1 Q D hV i j hi1 hj1
  simp [C,D] at off onv
  simp [off] at onv

theorem round4_proved : Round4Statement := by
  intro b d t m hb hd ht hm F h
  have hh := (theorem2 hb hd F h).2.2
  omega
#print axioms theorem2
#print axioms round4_proved
end Round4

namespace Round4
/-- Universality stated directly with the displayed two-layer circuit on every input. -/
def CircuitUniversal {b d t m} (F : Frame b d t m) : Prop :=
  ∀ U V : Matrix (2*d) (2*b), ∃ Q : Wiring m t, ∀ x y,
    circuitOut F Q x y = fun r => dot (targetSlice U V x r) y

theorem universal_iff_circuit {b d t m} (F : Frame b d t m) : Universal F ↔ CircuitUniversal F := by
  constructor <;> intro H U V <;> obtain ⟨Q,hQ⟩ := H U V
  · exact ⟨Q,(circuit_realizes_iff_slice F Q (targetSlice U V)).2 hQ⟩
  · exact ⟨Q,(circuit_realizes_iff_slice F Q (targetSlice U V)).1 hQ⟩

theorem theorem2_circuit {b d t m : Nat} (hb : 0 < b) (hd : 0 < d)
    (F : Frame b d t m) (h : CircuitUniversal F) :
    3*b ≤ t ∧ 3*d ≤ m ∧ (3*b < t ∨ 3*d < m) :=
  theorem2 hb hd F ((universal_iff_circuit F).2 h)
#print axioms universal_iff_circuit
#print axioms theorem2_circuit
end Round4
