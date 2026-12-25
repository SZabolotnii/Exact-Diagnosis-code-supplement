import ExactDiagnosis.Attach

/-!
# Theorem A.1: a linear lower bound for every number of lost results

`M(n, d, f) ≥ min((5f + 6)n / 6, (f + 1)n - f)`. The statement to read is `size_ge_linear`.
Sums `E` run over ordered pairs, so they are twice the numbers of results.
-/

set_option linter.unusedSectionVars false

open Finset

namespace ExactDiagnosis

variable {V : Type*} [DecidableEq V] {m l : V → V → ℕ} {S : Finset V} {f : ℕ}

/-- Ones received by `v` when `l` is lost. -/
def onesF (m l : V → V → ℕ) (S : Finset V) (x : V → Bool) (v : V) : ℕ :=
  ∑ w ∈ S, if x v = x w then m v w - l v w else 0

/-- Zeros seen by `v` when `l` is lost. -/
def zerosF (m l : V → V → ℕ) (S : Finset V) (x : V → Bool) (v : V) : ℕ :=
  ∑ w ∈ S, if x v = x w then l v w else m v w

/-- Exactness on the agents `S` for two labels and at most `f` lost results. -/
def ExF (m : V → V → ℕ) (f : ℕ) (S : Finset V) : Prop :=
  ∀ x : V → Bool, (∃ i ∈ S, ∃ j ∈ S, x i ≠ x j) → ∀ l : V → V → ℕ, (∀ v w, l v w = l w v) →
    (∀ v w, l v w ≤ m v w) → E l S S ≤ 2 * f →
      ∃ v ∈ S, 1 ≤ onesF m l S x v ∧ f + 1 ≤ zerosF m l S x v

lemma Exact.exF {n d : ℕ} (hd : 2 ≤ d) {G : Comparisons n} (h : Exact d f G) :
    ExF G.count f univ := by
  rintro x ⟨i, -, j, -, hij⟩ l hs hl hE
  let t : Bool → Fin d := fun c => if c then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have ht : ∀ c c', t c = t c' ↔ c = c' := by
    intro c c'; cases c <;> cases c' <;> simp [t]
  let A : Loss G f :=
    { lost := ⟨l, hs, fun i => by have := hl i i; rw [G.diag] at this; omega⟩
      le := hl
      size_le := by
        have := two_mul_size (⟨l, hs, fun i => by
          have := hl i i; rw [G.diag] at this; omega⟩ : Comparisons n)
        simp only at this
        omega }
  obtain ⟨v, h1, h2⟩ := h (fun i => t (x i)) ⟨i, j, by simpa [ht] using hij⟩ A
  refine ⟨v, mem_univ _, ?_, ?_⟩
  · simpa only [onesAt, ht] using h1
  · simpa only [zerosAt, ht] using h2

/-! ### Groups -/

/-- `C` has a colouring whose equal results are only those beyond `F (|C| - 1)`. -/
def ColF (m : V → V → ℕ) (F : ℕ) (C : Finset V) : Prop :=
  ∃ c : V → Bool, eqIn m c C C + 2 * F * C.card ≤ E m C C + 2 * F

lemma ColF.union {F : ℕ} (hs : ∀ v w, m v w = m w v) {A B : Finset V} (hdj : Disjoint A B)
    (hA : ColF m F A) (hB : ColF m F B) {a b : V} (ha : a ∈ A) (hb : b ∈ B) (h2 : F ≤ m a b) :
    ColF m F (A ∪ B) := by
  obtain ⟨c, hc⟩ := hA
  obtain ⟨d, hd⟩ := hB
  obtain ⟨d, hd, hab⟩ : ∃ d : V → Bool,
      eqIn m d B B + 2 * F * B.card ≤ E m B B + 2 * F ∧ c a ≠ d b := by
    by_cases h : c a = d b
    · refine ⟨fun v => !d v, ?_, by simp [h]⟩
      rw [eqIn_congr (c' := d) (by simp)]; exact hd
    · exact ⟨d, hd, h⟩
  have hBA : ∀ {v}, v ∈ B → v ∉ A := fun h => Finset.disjoint_right.1 hdj h
  refine ⟨fun v => if v ∈ A then c v else d v, ?_⟩
  set e : V → Bool := fun v => if v ∈ A then c v else d v with he
  have h1 : eqIn m e A A = eqIn m c A A :=
    eqIn_congr fun v hv w hw => by simp [he, hv, hw]
  have h3 : eqIn m e B B = eqIn m d B B :=
    eqIn_congr fun v hv w hw => by simp [he, hBA hv, hBA hw]
  have h4 : eqIn m e (A ∪ B) (A ∪ B) = eqIn m e A A + eqIn m e B B + 2 * eqIn m e A B := by
    have h := E_comm (m := fun v w => if e v = e w then m v w else 0)
      (fun v w => by simp only [hs v w, eq_comm]) B A
    have h' : ∀ X Y : Finset V, eqIn m e X Y = E (fun v w => if e v = e w then m v w else 0) X Y :=
      fun _ _ => rfl
    simp only [h']
    rw [E_union_left hdj, E_union_right hdj, E_union_right hdj]
    omega
  have h5 : eqIn m e A B + F ≤ E m A B := by
    have hx : ∀ v ∈ A, ∑ w ∈ B, (if e v = e w then m v w else 0) ≤ ∑ w ∈ B, m v w :=
      fun v _ => Finset.sum_le_sum fun w _ => by split_ifs <;> omega
    have hy : ∑ w ∈ B, (if e a = e w then m a w else 0) + F ≤ ∑ w ∈ B, m a w := by
      rw [← Finset.add_sum_erase B _ hb, ← Finset.add_sum_erase B (fun w => m a w) hb]
      have : ∑ w ∈ B.erase b, (if e a = e w then m a w else 0) ≤ ∑ w ∈ B.erase b, m a w :=
        Finset.sum_le_sum fun w _ => by split_ifs <;> omega
      have hne : ¬ e a = e b := by simpa [he, ha, hBA hb] using hab
      rw [if_neg hne]
      omega
    unfold eqIn E
    rw [← Finset.add_sum_erase A _ ha, ← Finset.add_sum_erase A (fun v => ∑ w ∈ B, m v w) ha]
    have : ∑ v ∈ A.erase a, ∑ w ∈ B, (if e v = e w then m v w else 0)
        ≤ ∑ v ∈ A.erase a, ∑ w ∈ B, m v w :=
      Finset.sum_le_sum fun v hv => hx v (Finset.mem_of_mem_erase hv)
    omega
  have h6 : E m (A ∪ B) (A ∪ B) = E m A A + E m B B + 2 * E m A B := by
    rw [E_union_left hdj, E_union_right hdj, E_union_right hdj, E_comm hs B A]; omega
  rw [h4, h6, h1, h3, Finset.card_union_of_disjoint hdj, Nat.mul_add]
  omega

/-- No pair with `F` results leaves `A`. -/
def ClosedF (m : V → V → ℕ) (F : ℕ) (S A : Finset V) : Prop :=
  ∀ v ∈ A, ∀ w ∈ S, F ≤ m v w → w ∈ A

lemma exists_groupsF (hs : ∀ v w, m v w = m w v) (hd : ∀ v, m v v = 0) (F : ℕ)
    (S : Finset V) : ∃ P, IsPart S P ∧ ∀ A ∈ P, ClosedF m F S A ∧ ColF m F A := by
  have key : ∀ n (P : Finset (Finset V)), P.card = n → IsPart S P → (∀ A ∈ P, ColF m F A) →
      ∃ P, IsPart S P ∧ ∀ A ∈ P, ClosedF m F S A ∧ ColF m F A := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro P hn hP hQ
      by_cases hc : ∀ A ∈ P, ClosedF m F S A
      · exact ⟨P, hP, fun A hA => ⟨hc A hA, hQ A hA⟩⟩
      · unfold ClosedF at hc
        push_neg at hc
        obtain ⟨A, hA, a, ha, b, hbS, h2, hbA⟩ := hc
        obtain ⟨B, hB, hb⟩ := hP.cover b hbS
        have hne : A ≠ B := by rintro rfl; exact hbA hb
        refine ih _ (hn ▸ card_merge hA hB hne) (merge P A B) rfl (hP.merge hA hB) fun C hC => ?_
        rcases mem_merge hC with rfl | h
        · exact (hQ A hA).union hs (hP.disj A hA B hB hne) (hQ B hB) ha hb h2
        · exact hQ C h.1
  refine key _ (S.image fun v => {v}) rfl ⟨?_, ?_, ?_, ?_⟩ ?_
  · intro A hA
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hA
    simpa using hv
  · intro A hA
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hA
    simp
  · intro A hA B hB hne
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hA
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hB
    rw [Finset.disjoint_singleton]
    rintro rfl
    exact hne rfl
  · exact fun v hv => ⟨{v}, Finset.mem_image_of_mem _ hv, by simp⟩
  · intro A hA
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hA
    exact ⟨fun _ => true, by simp [eqIn, E, hd]⟩

/-! ### What exactness gives for one group -/

/-- Every agent has a pair with `f + 1` results. -/
lemma supportF (hs : ∀ v w, m v w = m w v) (hd : ∀ v, m v v = 0) (hex : ExF m f S) (h2 : 2 ≤ S.card) {v : V} (hv : v ∈ S) :
    ∃ w ∈ S, w ≠ v ∧ f + 1 ≤ m v w := by
  obtain ⟨u, hu, huv⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) v
  obtain ⟨w, hw, ho, hz⟩ := hex (fun i => decide (i = v)) ⟨v, hv, u, hu, by simp [huv]⟩
    (fun _ _ => 0) (fun _ _ => rfl) (fun _ _ => Nat.zero_le _) (by simp [E])
  have hwv : w ≠ v := by
    rintro rfl
    have : onesF m (fun _ _ => 0) S (fun i => decide (i = w)) w = 0 :=
      Finset.sum_eq_zero fun j _ => by
        by_cases hj : j = w
        · subst hj; simp [hd]
        · simp [hj]
    omega
  refine ⟨w, hw, hwv, hz.trans (le_of_eq ?_)⟩
  rw [hs v w]
  unfold zerosF
  rw [Finset.sum_eq_single_of_mem v hv]
  · simp [hwv]
  · intro j _ hj; simp [hwv, hj]

lemma E_zero (A B : Finset V) : E (fun _ _ : V => 0) A B = 0 := by simp [E]

/-- At least `f + 1` results leave a proper set of agents. -/
lemma outF (hs : ∀ v w, m v w = m w v) (hex : ExF m f S) {C : Finset V} (hC : C ⊆ S)
    (h0 : C.Nonempty) (h1 : (S \ C).Nonempty) : f + 1 ≤ E m C (S \ C) := by
  obtain ⟨i, hi⟩ := h0
  obtain ⟨j, hj⟩ := h1
  have hj' := mem_sdiff.1 hj
  obtain ⟨v, hv, -, hz⟩ := hex (fun v => decide (v ∈ C)) ⟨i, hC hi, j, hj'.1, by simp [hi, hj'.2]⟩
    (fun _ _ => 0) (fun _ _ => rfl) (fun _ _ => Nat.zero_le _) (by rw [E_zero]; omega)
  refine hz.trans ?_
  unfold zerosF
  rw [← Finset.sum_sdiff hC]
  by_cases hvC : v ∈ C
  · have h2 : ∑ w ∈ C, (if decide (v ∈ C) = decide (w ∈ C) then 0 else m v w) = 0 :=
      Finset.sum_eq_zero fun w hw => by simp [hvC, hw]
    rw [h2, add_zero]
    exact (Finset.sum_le_sum fun w _ => by dsimp only; split_ifs <;> omega).trans (row_le_E hvC)
  · have h2 : ∑ w ∈ S \ C, (if decide (v ∈ C) = decide (w ∈ C) then 0 else m v w) = 0 :=
      Finset.sum_eq_zero fun w hw => by simp [hvC, (mem_sdiff.1 hw).2]
    rw [h2, zero_add, E_comm hs]
    exact (Finset.sum_le_sum fun w _ => by dsimp only; split_ifs <;> omega).trans
      (row_le_E (mem_sdiff.2 ⟨hv, hvC⟩))

/-- Step 1: a group with `s ≤ 2f + 1` sends at least `f + 1` results to one outside agent. -/
lemma targetF (hs : ∀ v w, m v w = m w v) (hd : ∀ v, m v v = 0) (hex : ExF m f S) {C : Finset V}
    (hC : C ⊆ S) (h0 : C.Nonempty) (h1 : (S \ C).Nonempty) (hcol : ColF m (f + 1) C)
    (hlt : E m C C + 2 * (f + 1) + E m C (S \ C) ≤ 2 * (f + 1) * C.card + (2 * f + 1)) :
    ∃ u ∈ S \ C, f + 1 ≤ ∑ w ∈ C, m u w := by
  have hout := outF hs hex hC h0 h1
  -- the colour `false` sends at most half of the results out
  obtain ⟨c, hc, hhalf⟩ : ∃ c : V → Bool, eqIn m c C C + 2 * (f + 1) * C.card
      ≤ E m C C + 2 * (f + 1) ∧
      2 * E m (C.filter fun v => c v = false) (S \ C) ≤ E m C (S \ C) := by
    obtain ⟨c, hc⟩ := hcol
    have hsplit : E m (C.filter fun v => c v = false) (S \ C)
        + E m (C.filter fun v => ¬ c v = false) (S \ C) = E m C (S \ C) := by
      unfold E; exact Finset.sum_filter_add_sum_filter_not _ _ _
    by_cases h : 2 * E m (C.filter fun v => c v = false) (S \ C) ≤ E m C (S \ C)
    · exact ⟨c, hc, h⟩
    · refine ⟨fun v => !c v, by rw [eqIn_congr (c' := c) (by simp)]; exact hc, ?_⟩
      have : (C.filter fun v => (!c v) = false) = C.filter fun v => ¬ c v = false := by
        ext v; simp
      rw [this]; omega
  let x : V → Bool := fun v => if v ∈ C then c v else false
  let l : V → V → ℕ := fun v w => if x v = x w ∧ (v ∈ C ∨ w ∈ C) then m v w else 0
  have lsym : ∀ v w, l v w = l w v := fun v w => by
    simp only [l, hs v w, eq_comm, or_comm]
  have hEl : E l S S = eqIn m c C C + 2 * E m (C.filter fun v => c v = false) (S \ C) := by
    have e1 : E l S S = E l C C + 2 * E l C (S \ C) + E l (S \ C) (S \ C) := by
      conv_lhs => rw [← Finset.union_sdiff_of_subset hC]
      rw [E_union_left disjoint_sdiff, E_union_right disjoint_sdiff, E_union_right disjoint_sdiff,
        E_comm lsym (S \ C) C]
      omega
    have e2 : E l C C = eqIn m c C C :=
      Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun w hw => by simp [l, x, hv, hw]
    have e3 : E l (S \ C) (S \ C) = 0 :=
      Finset.sum_eq_zero fun v hv => Finset.sum_eq_zero fun w hw => by
        simp [l, (mem_sdiff.1 hv).2, (mem_sdiff.1 hw).2]
    have e4 : E l C (S \ C) = E m (C.filter fun v => c v = false) (S \ C) := by
      unfold E
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v hv => ?_
      split_ifs with h
      · exact Finset.sum_congr rfl fun w hw => by simp [l, x, hv, (mem_sdiff.1 hw).2, h]
      · exact Finset.sum_eq_zero fun w hw => by simp [l, x, hv, (mem_sdiff.1 hw).2, h]
    rw [e1, e2, e3, e4]; omega
  have hEven : Even (E l S S) := E_even lsym (fun v => by simp [l, hd]) S
  obtain ⟨j, hj⟩ := h1
  have hj' := mem_sdiff.1 hj
  obtain ⟨i, hi, hci⟩ : ∃ i ∈ C, c i = true := by
    by_contra h
    push_neg at h
    have : (C.filter fun v => c v = false) = C :=
      Finset.filter_true_of_mem fun v hv => by simpa using h v hv
    rw [this] at hhalf
    omega
  obtain ⟨u, hu, ho, hz⟩ := hex x ⟨i, hC hi, j, hj'.1, by simp [x, hi, hci, hj'.2]⟩ l lsym
    (fun v w => by simp only [l]; split_ifs <;> omega)
    (by obtain ⟨k, hk⟩ := hEven; omega)
  have huC : u ∉ C := by
    intro huC
    have : onesF m l S x u = 0 := Finset.sum_eq_zero fun w _ => by
      split_ifs with h
      · simp [l, h, huC]
      · rfl
    omega
  refine ⟨u, mem_sdiff.2 ⟨hu, huC⟩, hz.trans ?_⟩
  unfold zerosF
  rw [← Finset.sum_sdiff hC]
  have h2 : ∑ w ∈ S \ C, (if x u = x w then l u w else m u w) = 0 :=
    Finset.sum_eq_zero fun w hw => by simp [x, l, huC, (mem_sdiff.1 hw).2]
  rw [h2, zero_add]
  exact Finset.sum_le_sum fun w _ => by
    simp only [l]; split_ifs <;> omega

/-- One group: at least `(f + 1) n` results. -/
lemma one_group (hs : ∀ v w, m v w = m w v) (hd : ∀ v, m v v = 0) (hex : ExF m f S)
    (h2 : 2 ≤ S.card) (hcol : ColF m (f + 1) S) : 2 * (f + 1) * S.card ≤ E m S S := by
  obtain ⟨c, hc⟩ := hcol
  by_contra hlt
  let l : V → V → ℕ := fun v w => if c v = c w then m v w else 0
  have lsym : ∀ v w, l v w = l w v := fun v w => by simp only [l, hs v w, eq_comm]
  have hEl : E l S S = eqIn m c S S := rfl
  obtain ⟨k, hk⟩ := E_even lsym (fun v => by simp [l, hd]) S
  have hnc : ∃ i ∈ S, ∃ j ∈ S, c i ≠ c j := by
    by_contra hall
    push_neg at hall
    have : eqIn m c S S = E m S S :=
      Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun w hw => by simp [hall v hv w hw]
    have := Nat.mul_le_mul_left (2 * (f + 1)) h2
    omega
  obtain ⟨v, -, ho, -⟩ := hex c hnc l lsym (fun v w => by simp only [l]; split_ifs <;> omega)
    (by omega)
  have : onesF m l S c v = 0 := Finset.sum_eq_zero fun w _ => by
    split_ifs with h
    · simp [l, h]
    · rfl
  omega

/-- Step 2: a group all of whose results go to one agent `y` can be removed. -/
lemma removalF (hd : ∀ v, m v v = 0) (hs : ∀ v w, m v w = m w v) (hex : ExF m f S)
    {C : Finset V} (hC : C ⊆ S) (h0 : C.Nonempty) (hcl : ClosedF m (f + 1) S C) {y : V}
    (hy : y ∈ S \ C) (hz : ∀ v ∈ C, ∀ w ∈ S \ C, w ≠ y → m v w = 0) :
    ExF m f (S \ C) ∧ 2 ≤ (S \ C).card := by
  have hyS := (mem_sdiff.1 hy).1
  have hyC := (mem_sdiff.1 hy).2
  have hin : ∀ {v}, v ∈ S \ C → v ∉ C := fun h => (mem_sdiff.1 h).2
  have ext : ∀ x : V → Bool, ∀ l : V → V → ℕ, (∀ v w, l v w = l w v) →
      (∀ v w, l v w ≤ m v w) → E l (S \ C) (S \ C) ≤ 2 * f →
      ((∃ i ∈ S \ C, ∃ j ∈ S \ C, x i ≠ x j) ∨ onesF m l (S \ C) x y = 0) →
      ∃ v ∈ S \ C, 1 ≤ onesF m l (S \ C) x v ∧ f + 1 ≤ zerosF m l (S \ C) x v := by
    intro x l lsym lle hEl hx
    by_contra hno
    push_neg at hno
    obtain ⟨t, ht, htx⟩ : ∃ t : Bool, (onesF m l (S \ C) x y ≠ 0 ∧ t = x y ∨
        onesF m l (S \ C) x y = 0 ∧ t = !x y) ∧
        ((∃ i ∈ S \ C, ∃ j ∈ S \ C, x i ≠ x j) ∨ t ≠ x y) := by
      by_cases h : onesF m l (S \ C) x y = 0
      · exact ⟨!x y, Or.inr ⟨h, rfl⟩, Or.inr (by simp)⟩
      · exact ⟨x y, Or.inl ⟨h, rfl⟩, Or.inl (hx.resolve_right h)⟩
    obtain ⟨c0, hc0⟩ := h0
    let x' : V → Bool := fun v => if v ∈ C then t else x v
    let l' : V → V → ℕ := fun v w => if v ∈ C ∨ w ∈ C then 0 else l v w
    have l'sym : ∀ v w, l' v w = l' w v := fun v w => by simp only [l', lsym v w, or_comm]
    have hEl' : E l' S S = E l (S \ C) (S \ C) := by
      have e1 : ∀ B, E l' C B = 0 := fun B =>
        Finset.sum_eq_zero fun v hv => Finset.sum_eq_zero fun w _ => by simp [l', hv]
      conv_lhs => rw [← Finset.union_sdiff_of_subset hC]
      rw [E_union_left disjoint_sdiff, E_union_right disjoint_sdiff, E_union_right disjoint_sdiff,
        E_comm l'sym (S \ C) C, e1, e1]
      simp only [zero_add]
      exact Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun w hw => by
        simp [l', hin hv, hin hw]
    obtain ⟨v, hv, ho, hze⟩ := hex x' (by
        rcases htx with ⟨i, hi, j, hj, hij⟩ | h
        · exact ⟨i, (mem_sdiff.1 hi).1, j, (mem_sdiff.1 hj).1,
            by simpa [x', hin hi, hin hj] using hij⟩
        · exact ⟨c0, hC hc0, y, hyS, by simpa [x', hc0, hyC] using h⟩)
      l' l'sym (fun v w => by
        have := lle v w
        simp only [l']; split_ifs <;> omega) (by rw [hEl']; exact hEl)
    by_cases hvC : v ∈ C
    · -- agents of `C` see zeros only from `y`
      have h1 : zerosF m l' S x' v ≤ m v y := by
        unfold zerosF
        rw [Finset.sum_eq_single_of_mem y hyS]
        · simp only [l', hvC, true_or, if_true]; split_ifs <;> omega
        · intro w hw hwy
          by_cases hwC : w ∈ C
          · simp [x', l', hvC, hwC]
          · simp [l', hvC, hz v hvC w (mem_sdiff.2 ⟨hw, hwC⟩) hwy]
      have h2 : m v y ≤ f := by
        by_contra h
        exact hyC (hcl v hvC y hyS (by omega))
      omega
    · have hvR : v ∈ S \ C := mem_sdiff.2 ⟨hv, hvC⟩
      have hones : onesF m l' S x' v
          = onesF m l (S \ C) x v + if x v = t then ∑ w ∈ C, m v w else 0 := by
        unfold onesF
        rw [← Finset.sum_sdiff hC]
        congr 1
        · exact Finset.sum_congr rfl fun w hw => by simp [x', l', hvC, hin hw]
        · split_ifs with h
          · exact Finset.sum_congr rfl fun w hw => by simp [x', l', hvC, hw, h]
          · exact Finset.sum_eq_zero fun w hw => by simp [x', hvC, hw, h]
      have hzeros : zerosF m l' S x' v
          = zerosF m l (S \ C) x v + if x v = t then 0 else ∑ w ∈ C, m v w := by
        unfold zerosF
        rw [← Finset.sum_sdiff hC]
        congr 1
        · exact Finset.sum_congr rfl fun w hw => by simp [x', l', hvC, hin hw]
        · split_ifs with h
          · exact Finset.sum_eq_zero fun w hw => by simp [x', l', hvC, hw, h]
          · exact Finset.sum_congr rfl fun w hw => by simp [x', hvC, hw, h]
      rw [hones] at ho
      rw [hzeros] at hze
      have hnv := hno v hvR
      by_cases hvy : v = y
      · subst hvy
        rcases ht with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
        · simp only [if_true, add_zero] at hze
          have := hnv (by omega)
          omega
        · simp [h1] at ho
      · have h1 : ∑ w ∈ C, m v w = 0 :=
          Finset.sum_eq_zero fun w hw => by rw [hs]; exact hz w hw v hvR hvy
        simp only [h1, ite_self, add_zero] at ho hze
        have := hnv ho
        omega
  refine ⟨fun x hx l h1 h2 h3 => ext x l h1 h2 h3 (Or.inl hx), ?_⟩
  by_contra hcard
  have h1 : S \ C = {y} := by
    refine (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.2 hy) ?_).symm
    simp; omega
  have h2 : ∀ v ∈ S \ C, onesF m (fun _ _ => 0) (S \ C) (fun _ => true) v = 0 := by
    intro v hv
    rw [h1] at hv ⊢
    obtain rfl := Finset.mem_singleton.1 hv
    simp [onesF, hd]
  obtain ⟨v, hv, ho, -⟩ := ext (fun _ => true) (fun _ _ => 0) (fun _ _ => rfl)
    (fun _ _ => Nat.zero_le _) (by rw [E_zero]; omega) (Or.inr (h2 y hy))
  rw [h2 v hv] at ho
  omega

/-! ### Counting -/

/-- Step 4: light groups are paid for by the groups that receive their results. -/
lemma discharge {ι : Type*} [DecidableEq ι] (P : Finset ι) (s : ι → ℕ) (τ : ι → ι)
    (hlow : ∀ C ∈ P, f + 2 ≤ s C) (hτ : ∀ C ∈ P, s C ≤ 2 * f + 1 → τ C ∈ P)
    (hpair : ∀ C ∈ P, s C ≤ 2 * f + 1 → s (τ C) ≤ 2 * f + 1 →
      τ (τ C) = C ∧ 3 * f + 5 ≤ s C + s (τ C))
    (hheavy : ∀ D ∈ P, 2 * f + 1 < s D →
      (f + 1) * (P.filter fun C => s C ≤ 2 * f + 1 ∧ τ C = D).card ≤ s D) :
    (4 * f + 6) * P.card ≤ 3 * ∑ C ∈ P, s C := by
  let A := P.filter fun C => s C ≤ 2 * f + 1 ∧ s (τ C) ≤ 2 * f + 1
  let B := P.filter fun C => s C ≤ 2 * f + 1 ∧ ¬ s (τ C) ≤ 2 * f + 1
  let H := P.filter fun C => ¬ s C ≤ 2 * f + 1
  have split : ∀ g : ι → ℕ, ∑ C ∈ P, g C = ∑ C ∈ A, g C + ∑ C ∈ B, g C + ∑ C ∈ H, g C := by
    intro g
    rw [← Finset.sum_filter_add_sum_filter_not P (fun C => s C ≤ 2 * f + 1) g,
      ← Finset.sum_filter_add_sum_filter_not (P.filter fun C => s C ≤ 2 * f + 1)
        (fun C => s (τ C) ≤ 2 * f + 1) g, Finset.filter_filter, Finset.filter_filter]
  have hA : (3 * f + 5) * A.card ≤ 2 * ∑ C ∈ A, s C := by
    have h1 : ∑ C ∈ A, s (τ C) = ∑ C ∈ A, s C := by
      refine Finset.sum_nbij' τ τ ?_ ?_ ?_ ?_ (fun _ _ => rfl)
      · intro C hC
        obtain ⟨hC, h1, h2⟩ := mem_filter.1 hC
        exact mem_filter.2 ⟨hτ C hC h1, h2, by rw [(hpair C hC h1 h2).1]; exact h1⟩
      · intro C hC
        obtain ⟨hC, h1, h2⟩ := mem_filter.1 hC
        exact mem_filter.2 ⟨hτ C hC h1, h2, by rw [(hpair C hC h1 h2).1]; exact h1⟩
      · intro C hC
        obtain ⟨hC, h1, h2⟩ := mem_filter.1 hC
        exact (hpair C hC h1 h2).1
      · intro C hC
        obtain ⟨hC, h1, h2⟩ := mem_filter.1 hC
        exact (hpair C hC h1 h2).1
    have h2 : ∑ _C ∈ A, (3 * f + 5) ≤ ∑ C ∈ A, (s C + s (τ C)) := by
      refine Finset.sum_le_sum fun C hC => ?_
      obtain ⟨hC, h1, h2⟩ := mem_filter.1 hC
      exact (hpair C hC h1 h2).2
    rw [Finset.sum_add_distrib (f := s), h1, Finset.sum_const, smul_eq_mul] at h2
    linarith
  have hB : (f + 2) * B.card ≤ ∑ C ∈ B, s C := by
    have : ∑ _C ∈ B, (f + 2) ≤ ∑ C ∈ B, s C :=
      Finset.sum_le_sum fun C hC => hlow C (mem_filter.1 hC).1
    rw [Finset.sum_const, smul_eq_mul] at this
    linarith
  have hBH : B.card = ∑ D ∈ H, (B.filter fun C => τ C = D).card :=
    Finset.card_eq_sum_card_fiberwise fun C hC => by
      obtain ⟨hC, h1, h2⟩ := mem_filter.1 hC
      exact mem_filter.2 ⟨hτ C hC h1, h2⟩
  have hH : (4 * f + 6) * H.card + f * B.card ≤ 3 * ∑ D ∈ H, s D := by
    rw [hBH, Finset.mul_sum, Finset.mul_sum, mul_comm, ← smul_eq_mul, ← Finset.sum_const,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun D hD => ?_
    obtain ⟨hD, h1⟩ := mem_filter.1 hD
    have h2 := hheavy D hD (by omega)
    have h3 : (B.filter fun C => τ C = D).card
        ≤ (P.filter fun C => s C ≤ 2 * f + 1 ∧ τ C = D).card :=
      card_le_card fun C hC => by
        simp only [B, mem_filter] at hC ⊢; tauto
    have h4 := (Nat.mul_le_mul_left (f + 1) h3).trans h2
    generalize (B.filter fun C => τ C = D).card = j at h4 ⊢
    by_cases hj : j ≤ 2
    · have := Nat.mul_le_mul_left f hj
      omega
    · have : 3 * (2 * f + 3) ≤ j * (2 * f + 3) := Nat.mul_le_mul_right _ (by omega)
      nlinarith
  have hc := split fun _ => 1
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hc
  rw [split s, hc]
  nlinarith

lemma IsPart.union_eq {P : Finset (Finset V)} (hP : IsPart S P) {Q : Finset (Finset V)}
    (hQ : Q ⊆ P) {D : Finset V} (hD : D ∈ P) (hDQ : D ∉ Q) (g : V → ℕ) :
    ∑ C ∈ Q, ∑ w ∈ C, g w ≤ ∑ w ∈ S \ D, g w := by
  have h1 : ∑ C ∈ Q, ∑ w ∈ C, g w = ∑ w ∈ Q.biUnion id, g w :=
    (Finset.sum_biUnion fun A hA B hB h => hP.disj A (hQ hA) B (hQ hB) h).symm
  rw [h1]
  refine Finset.sum_le_sum_of_subset fun w hw => ?_
  obtain ⟨C, hC, hwC⟩ := mem_biUnion.1 hw
  refine mem_sdiff.2 ⟨hP.sub C (hQ hC) hwC, fun hwD => ?_⟩
  have hne : C ≠ D := by rintro rfl; exact hDQ hC
  exact Finset.disjoint_left.1 (hP.disj C (hQ hC) D hD hne) hwC hwD

/-- Theorem A.1 on a finite set of agents, for sums over ordered pairs. -/
theorem linear_bound (hs : ∀ v w, m v w = m w v) (hd : ∀ v, m v v = 0) :
    ∀ n (S : Finset V), S.card = n → 2 ≤ n → ExF m f S →
      (5 * f + 6) * S.card ≤ 3 * E m S S ∨ 2 * (f + 1) * S.card ≤ E m S S + 2 * f := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hn h2 hex
    obtain ⟨P, hP, hQ⟩ := exists_groupsF hs hd (f + 1) S
    by_cases hone : S ∈ P
    · have := one_group hs hd hex (by omega) (hQ S hone).2
      right; omega
    have hproper : ∀ A ∈ P, (S \ A).Nonempty := fun A hA => sdiff_nonempty.2 fun h =>
      hone (Finset.Subset.antisymm h (hP.sub A hA) ▸ hA)
    have hout : ∀ A ∈ P, f + 1 ≤ E m A (S \ A) := fun A hA =>
      outF hs hex (hP.sub A hA) (hP.ne A hA) (hproper A hA)
    have htree : ∀ A ∈ P, 2 * (f + 1) * A.card ≤ E m A A + 2 * (f + 1) := fun A hA => by
      obtain ⟨c, hc⟩ := (hQ A hA).2; omega
    have hpos : ∀ A ∈ P, 1 ≤ A.card := fun A hA => card_pos.2 (hP.ne A hA)
    -- `s` is the number of results leaving `A` plus twice the number beyond a tree
    let s : Finset V → ℕ := fun A => E m A A + 2 * (f + 1) - 2 * (f + 1) * A.card + E m A (S \ A)
    have hsdef : ∀ A ∈ P, s A + 2 * (f + 1) * A.card = E m A A + 2 * (f + 1) + E m A (S \ A) :=
      fun A hA => by have := htree A hA; simp only [s]; omega
    have hsout : ∀ A, E m A (S \ A) ≤ s A := fun A => Nat.le_add_left _ _
    have htarget : ∀ A ∈ P, s A ≤ 2 * f + 1 → ∃ u ∈ S \ A, f + 1 ≤ ∑ w ∈ A, m u w :=
      fun A hA h => targetF hs hd hex (hP.sub A hA) (hP.ne A hA) (hproper A hA) (hQ A hA).2
        (by have := hsdef A hA; omega)
    by_cases hrem : ∃ C ∈ P, s C ≤ f + 1
    · -- step 2
      obtain ⟨C, hC, hsC⟩ := hrem
      have hCS := hP.sub C hC
      obtain ⟨y, hy, hy2⟩ := htarget C hC (by omega)
      have ho := hout C hC
      have h1 := hsout C
      have h3 := hsdef C hC
      have h4 := htree C hC
      have hz : ∀ v ∈ C, ∀ w ∈ S \ C, w ≠ y → m v w = 0 := by
        intro v hv w hw hne
        rw [hs]
        refine eq_zero_of_row hy ?_ hw hne hv
        rw [E_comm hs]; omega
      obtain ⟨hex', hcard⟩ := removalF hd hs hex hCS (hP.ne C hC) (hQ C hC).1 hy hz
      have hsum := card_sdiff_add_card_eq_card hCS
      have hp := hpos C hC
      have hrec := ih (S \ C).card (by omega) (S \ C) rfl hcard hex'
      have e1 := E_split (m := m) (A := S) hCS
      have e2 : E m S C = E m C S := E_comm hs S C
      have e3 := E_split (m := m) (A := C) hCS
      have e4 : E m S (S \ C) = E m (S \ C) (S \ C) + E m C (S \ C) := by
        conv_lhs => rw [← sdiff_union_of_subset hCS]
        rw [E_union_left sdiff_disjoint, union_sdiff_right,
          sdiff_eq_self_of_disjoint sdiff_disjoint]
      have e5 : E m S S = E m (S \ C) (S \ C) + 2 * (f + 1) * C.card := by omega
      rw [e5, ← hsum]
      rcases hrec with h | h
      · left; nlinarith [Nat.zero_le (f * C.card)]
      · right; nlinarith
    push_neg at hrem
    -- the group that receives the results of a light group
    have hrecv : ∀ A ∈ P, s A ≤ 2 * f + 1 →
        ∃ D ∈ P, D ≠ A ∧ ∃ u ∈ D, f + 1 ≤ ∑ w ∈ A, m u w := by
      intro A hA h
      obtain ⟨u, hu, hu2⟩ := htarget A hA h
      obtain ⟨D, hD, huD⟩ := hP.cover u (mem_sdiff.1 hu).1
      exact ⟨D, hD, by rintro rfl; exact (mem_sdiff.1 hu).2 huD, u, huD, hu2⟩
    choose! τ hτ using hrecv
    -- step 3
    have hpair : ∀ C ∈ P, s C ≤ 2 * f + 1 → s (τ C) ≤ 2 * f + 1 →
        τ (τ C) = C ∧ f + 2 ≤ E m (τ C) C := by
      intro C hC h1 h2
      obtain ⟨hD, hDC, y, hyD, hy⟩ := hτ C hC h1
      obtain ⟨hG, hGD, z, hzG, hz⟩ := hτ (τ C) hD h2
      set D := τ C with hDdef
      have hzD : z ∉ D := Finset.disjoint_left.1 (hP.disj _ hG D hD hGD) hzG
      have hzS : z ∈ S := hP.sub _ hG hzG
      have hz' : f + 1 ≤ ∑ v ∈ D, m v z := by simpa only [hs z] using hz
      have hDCd : Disjoint D C := hP.disj D hD C hC hDC
      have hzC : z ∈ C := by
        by_contra hzC
        have h3 : ∑ v ∈ D, (m v z + ∑ w ∈ C, m v w) ≤ E m D (S \ D) := by
          refine Finset.sum_le_sum fun v _ => ?_
          rw [← Finset.sum_insert hzC]
          refine Finset.sum_le_sum_of_subset fun w hw => ?_
          rcases mem_insert.1 hw with rfl | hw
          · exact mem_sdiff.2 ⟨hzS, hzD⟩
          · exact mem_sdiff.2 ⟨hP.sub C hC hw, Finset.disjoint_right.1 hDCd hw⟩
        rw [Finset.sum_add_distrib] at h3
        have h4 := row_le_E (m := m) (B := C) hyD
        unfold E at h4
        have h5 := hsout D
        omega
      refine ⟨?_, ?_⟩
      · by_contra hne
        exact Finset.disjoint_left.1 (hP.disj _ hG C hC hne) hzG hzC
      · have hyz : m y z ≤ f := by
          by_contra h
          exact hzD ((hQ D hD).1 y hyD z hzS (by omega))
        have h3 : E m D C = ∑ w ∈ C, m y w + ∑ v ∈ D.erase y, ∑ w ∈ C, m v w :=
          (Finset.add_sum_erase D (fun v => ∑ w ∈ C, m v w) hyD).symm
        have h4 : ∑ v ∈ D, m v z = m y z + ∑ v ∈ D.erase y, m v z :=
          (Finset.add_sum_erase D (fun v => m v z) hyD).symm
        have h5 : ∑ v ∈ D.erase y, m v z ≤ ∑ v ∈ D.erase y, ∑ w ∈ C, m v w :=
          Finset.sum_le_sum fun v _ => Finset.single_le_sum (f := fun w => m v w)
            (fun _ _ => Nat.zero_le _) hzC
        omega
    by_cases hall : ∃ C ∈ P, s C ≤ 2 * f + 1 ∧ s (τ C) ≤ 2 * f + 1 ∧ S = C ∪ τ C
    · -- two light groups are everything
      obtain ⟨C, hC, h1, h3, hS⟩ := hall
      obtain ⟨-, h4⟩ := hpair C hC h1 h3
      obtain ⟨hD, hDC, -⟩ := hτ C hC h1
      have hdj := hP.disj C hC _ hD hDC.symm
      have t1 := htree C hC
      have t2 := htree _ hD
      have e1 : E m S S = E m C C + E m (τ C) (τ C) + 2 * E m (τ C) C := by
        conv_lhs => rw [hS]
        rw [E_union_left hdj, E_union_right hdj, E_union_right hdj, E_comm hs C (τ C)]
        omega
      have e2 : S.card = C.card + (τ C).card := by
        conv_lhs => rw [hS]
        exact card_union_of_disjoint hdj
      right
      rw [e1, e2, Nat.mul_add]
      omega
    push_neg at hall
    left
    have hdis := discharge (f := f) P s τ (fun C hC => hrem C hC) (fun C hC h => (hτ C hC h).1)
      (by
        intro C hC h1 h3
        obtain ⟨h4, h5⟩ := hpair C hC h1 h3
        refine ⟨h4, ?_⟩
        obtain ⟨hD, hDC, -⟩ := hτ C hC h1
        have hdj := hP.disj C hC _ hD hDC.symm
        have hsub : C ∪ τ C ⊆ S := union_subset (hP.sub C hC) (hP.sub _ hD)
        have h6 := outF hs hex hsub ((hP.ne C hC).mono subset_union_left)
          (sdiff_nonempty.2 fun h => hall C hC h1 h3 (Finset.Subset.antisymm h hsub))
        rw [E_union_left hdj] at h6
        have e1 : E m C (S \ C) = E m C (τ C) + E m C (S \ (C ∪ τ C)) := by
          rw [E_split (S := S \ C) (W := τ C) fun w hw => mem_sdiff.2
            ⟨hP.sub _ hD hw, Finset.disjoint_right.1 hdj hw⟩, sdiff_sdiff_left]
          rfl
        have e2 : E m (τ C) (S \ τ C) = E m (τ C) C + E m (τ C) (S \ (C ∪ τ C)) := by
          rw [E_split (S := S \ τ C) (W := C) fun w hw => mem_sdiff.2
            ⟨hP.sub C hC hw, Finset.disjoint_left.1 hdj hw⟩, sdiff_sdiff_left, union_comm C]
          rfl
        have e3 := E_comm hs C (τ C)
        have := hsout C
        have := hsout (τ C)
        omega)
      (by
        intro D hD _
        refine le_trans ?_ (hsout D)
        have h1 : E m D (S \ D) = ∑ w ∈ S \ D, ∑ v ∈ D, m v w := Finset.sum_comm
        rw [h1, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
        refine le_trans (Finset.sum_le_sum fun C hC => ?_)
          (hP.union_eq (Q := P.filter fun C => s C ≤ 2 * f + 1 ∧ τ C = D)
            (filter_subset _ _) hD (fun h => ?_) _)
        · obtain ⟨hCP, h2, h3⟩ := mem_filter.1 hC
          obtain ⟨-, -, u, hu, hu2⟩ := hτ C hCP h2
          rw [h3] at hu
          rw [Finset.sum_comm]
          exact hu2.trans (Finset.single_le_sum (f := fun v => ∑ w ∈ C, m v w)
            (fun _ _ => Nat.zero_le _) hu)
        · obtain ⟨_, h2, h3⟩ := mem_filter.1 h
          exact (hτ D hD h2).2.1 h3)
    have hcard2 : 2 * P.card ≤ S.card := by
      have h1 : S.card = ∑ A ∈ P, A.card := by simpa using hP.sum fun _ => 1
      rw [h1, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun A hA => ?_
      obtain ⟨v, hv⟩ := hP.ne A hA
      obtain ⟨w, hw, hwv, h⟩ := supportF hs hd hex (by omega) (hP.sub A hA hv)
      exact Finset.one_lt_card.2 ⟨v, hv, w, (hQ A hA).1 v hv w hw h, hwv.symm⟩
    have hsums : ∑ A ∈ P, s A + 2 * (f + 1) * S.card = E m S S + 2 * (f + 1) * P.card := by
      have h1 : S.card = ∑ A ∈ P, A.card := by simpa using hP.sum fun _ => 1
      have h3 : E m S S = ∑ A ∈ P, E m A S := hP.sum fun v => ∑ w ∈ S, m v w
      have h4 : 2 * (f + 1) * P.card = ∑ _A ∈ P, 2 * (f + 1) := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
      rw [h1, h3, h4, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun A hA => ?_
      have := hsdef A hA
      rw [E_split (hP.sub A hA)]
      omega
    have h7 := Nat.mul_le_mul_left f hcard2
    nlinarith

/-- **Theorem A.1.** Exact diagnosis with `d ≥ 2` labels and at most `f` silent losses needs at
least `min((5f + 6)n / 6, (f + 1)n - f)` results. -/
theorem size_ge_linear {n d : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) {G : Comparisons n}
    (h : Exact d f G) : (5 * f + 6) * n ≤ 6 * G.size ∨ (f + 1) * n ≤ G.size + f := by
  have := linear_bound G.symm G.diag n univ (by simp) hn (h.exF hd)
  rw [two_mul_size, card_univ, Fintype.card_fin] at this
  rcases this with h | h
  · left; omega
  · right; nlinarith

end ExactDiagnosis
