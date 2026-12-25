import ExactDiagnosis.Lower

/-!
# Groups, removal of a group with two results leaving, and the induction
-/

set_option linter.unusedSectionVars false

open Finset

namespace ExactDiagnosis

variable {V : Type*} [DecidableEq V] {m : V → V → ℕ} {S : Finset V}

/-- Two light parts, one of which receives two results of the other at one agent, are everything. -/
lemma two_light (hs : ∀ v w, m v w = m w v) (hex : Ex m S) {W U : Finset V} (hW : W ⊆ S)
    (hU : U ⊆ S) (hdj : Disjoint W U) (hWl : Light m S W) (hUl : Light m S U) {u : V}
    (hWc : Closed m S W) (hu : u ∈ W) (h2 : 2 ≤ ∑ w ∈ U, m u w) : 4 * S.card ≤ E m S S + 2 := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := merge_counts hs hW hU hdj
  have t1 := hWl.out
  have t2 := hUl.out
  have t3 := hWl.tree
  have t4 := hUl.tree
  obtain ⟨z, hz, hz2⟩ := hWl.quiet.target hex hW (by omega)
  have hz2' : 2 ≤ ∑ v ∈ W, m v z := by simpa only [hs z] using hz2
  have hzU : z ∈ U := by
    by_contra hzU
    have hzO : z ∈ S \ (W ∪ U) := by
      simp only [Finset.mem_sdiff, Finset.mem_union] at hz ⊢; tauto
    have h1 := row_le_E (m := m) (B := U) hu
    have h3 : ∑ v ∈ W, m v z ≤ E m W (S \ (W ∪ U)) :=
      Finset.sum_le_sum fun v _ => Finset.single_le_sum (f := fun w => m v w)
        (fun _ _ => Nat.zero_le _) hzO
    omega
  have huz := hWc.le_one hu hz
  have hc3 : 3 ≤ E m W U := by
    have h1 : E m W U = ∑ w ∈ U, m u w + ∑ v ∈ W.erase u, ∑ w ∈ U, m v w :=
      (Finset.add_sum_erase W (fun v => ∑ w ∈ U, m v w) hu).symm
    have h3 : ∑ v ∈ W, m v z = m u z + ∑ v ∈ W.erase u, m v z :=
      (Finset.add_sum_erase W (fun v => m v z) hu).symm
    have h4 : ∑ v ∈ W.erase u, m v z ≤ ∑ v ∈ W.erase u, ∑ w ∈ U, m v w :=
      Finset.sum_le_sum fun v _ => Finset.single_le_sum (f := fun w => m v w)
        (fun _ _ => Nat.zero_le _) hzU
    omega
  have hWU : W ∪ U ⊆ S := Finset.union_subset hW hU
  have hall : S = W ∪ U := by
    by_contra hne
    have hne' : (S \ (W ∪ U)).Nonempty :=
      Finset.sdiff_nonempty.2 fun h => hne (Finset.Subset.antisymm h hWU)
    have := two_le_out hs hex hWU ⟨u, Finset.mem_union_left _ hu⟩ hne'
    omega
  have h0 : E m W (S \ (W ∪ U)) = 0 := by
    have : S \ (W ∪ U) = ∅ := by rw [← hall]; simp
    rw [this]; simp [E]
  have : E m S S = E m (W ∪ U) (W ∪ U) := by rw [← hall]
  have : S.card = (W ∪ U).card := by rw [← hall]
  omega

/-- Merging light parts into heavy ones ends with the bound. -/
lemma bound_of_partition (hs : ∀ v w, m v w = m w v) (hd : ∀ v, m v v = 0) (hex : Ex m S) :
    ∀ n (P : Finset (Finset V)), P.card = n → IsPart S P →
      (∀ A ∈ P, Closed m S A ∧ (Light m S A ∨ Heavy m S A)) → 4 * S.card ≤ E m S S + 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro P hn hP hQ
    by_cases hl : ∃ U ∈ P, Light m S U
    · obtain ⟨U, hU, hUl⟩ := hl
      have hUS := hP.sub U hU
      obtain ⟨u, huS, hu2⟩ := hUl.quiet.target hex hUS (by have := hUl.out; omega)
      obtain ⟨D, hD, huD⟩ := hP.cover u (Finset.mem_sdiff.1 huS).1
      have hne : D ≠ U := by rintro rfl; exact (Finset.mem_sdiff.1 huS).2 huD
      have hdj := hP.disj D hD U hU hne
      have hDS := hP.sub D hD
      rcases (hQ D hD).2 with hDl | hDh
      · exact two_light hs hex hDS hUS hdj hDl hUl (hQ D hD).1 huD hu2
      · have hrec : (Light m S (D ∪ U) ∨ Heavy m S (D ∪ U)) → 4 * S.card ≤ E m S S + 2 := by
          intro hkind
          refine ih _ (hn ▸ card_merge hD hU hne) (merge P D U) rfl (hP.merge hD hU) fun C hC => ?_
          rcases mem_merge hC with rfl | h
          · exact ⟨(hQ D hD).1.union (hQ U hU).1, hkind⟩
          · exact hQ C h.1
        by_cases h5 : 4 * D.card < E m D D + E m D (S \ D)
        · exact hrec (Or.inr (heavy_merge hs hDS hUS hdj hDh hUl
            (hu2.trans (row_le_E huD)) h5))
        · have h4 : E m D D + E m D (S \ D) = 4 * D.card := by have := hDh.slack; omega
          by_cases hO : (S \ (D ∪ U)).Nonempty
          · exact hrec (Or.inl (light_merge hs hd hex hDS hUS hdj (hQ D hD).1 hDh hUl huD hu2
              h4 hO))
          · have hall : S = D ∪ U := Finset.Subset.antisymm
              (by simpa [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset]
                using hO) (Finset.union_subset hDS hUS)
            obtain ⟨c1, c2, c3, c4, c5⟩ := merge_counts hs hDS hUS hdj
            have : E m S S = E m (D ∪ U) (D ∪ U) := by rw [← hall]
            have : S.card = (D ∪ U).card := by rw [← hall]
            have h0 : S \ (D ∪ U) = ∅ := Finset.not_nonempty_iff_eq_empty.1 hO
            have h1 : E m D (S \ (D ∪ U)) = 0 := by rw [h0]; simp [E]
            have h2 : E m U (S \ (D ∪ U)) = 0 := by rw [h0]; simp [E]
            have := hUl.out
            have := hUl.tree
            omega
    · push_neg at hl
      have h1 : E m S S = ∑ A ∈ P, E m A S := hP.sum fun v => ∑ w ∈ S, m v w
      have h2 : S.card = ∑ A ∈ P, A.card := by
        have := hP.sum fun _ => 1
        simpa using this
      have h3 : ∑ A ∈ P, 4 * A.card ≤ ∑ A ∈ P, E m A S := Finset.sum_le_sum fun A hA => by
        have := ((hQ A hA).2.resolve_left (hl A hA)).slack
        rw [E_split (hP.sub A hA)]
        exact this
      rw [← Finset.mul_sum] at h3
      omega

/-! ### Groups -/

/-- Equal results inside `C` under `c`, over ordered pairs. -/
def eqIn (m : V → V → ℕ) (c : V → Bool) (A B : Finset V) : ℕ :=
  ∑ v ∈ A, ∑ w ∈ B, if c v = c w then m v w else 0

/-- `C` has a colouring whose equal results are only those beyond `2(|C| - 1)`. -/
def Col (m : V → V → ℕ) (C : Finset V) : Prop :=
  ∃ c : V → Bool, eqIn m c C C + 4 * C.card ≤ E m C C + 4

lemma eqIn_congr {c c' : V → Bool} {A : Finset V}
    (h : ∀ v ∈ A, ∀ w ∈ A, (c v = c w ↔ c' v = c' w)) : eqIn m c A A = eqIn m c' A A :=
  Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun w hw => by simp only [h v hv w hw]

lemma Col.union (hs : ∀ v w, m v w = m w v) {A B : Finset V} (hdj : Disjoint A B)
    (hA : Col m A) (hB : Col m B) {a b : V} (ha : a ∈ A) (hb : b ∈ B) (h2 : 2 ≤ m a b) :
    Col m (A ∪ B) := by
  obtain ⟨c, hc⟩ := hA
  obtain ⟨d, hd⟩ := hB
  -- flip `d` so that the pair `a, b` is unequal
  obtain ⟨d, hd, hab⟩ : ∃ d : V → Bool, eqIn m d B B + 4 * B.card ≤ E m B B + 4 ∧ c a ≠ d b := by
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
  have h5 : eqIn m e A B + 2 ≤ E m A B := by
    have hx : ∀ v ∈ A, ∑ w ∈ B, (if e v = e w then m v w else 0) ≤ ∑ w ∈ B, m v w :=
      fun v _ => Finset.sum_le_sum fun w _ => by split_ifs <;> omega
    have hy : ∑ w ∈ B, (if e a = e w then m a w else 0) + 2 ≤ ∑ w ∈ B, m a w := by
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
  rw [h4, h6, h1, h3, Finset.card_union_of_disjoint hdj]
  omega

lemma exists_groups (hs : ∀ v w, m v w = m w v) (hd : ∀ v, m v v = 0) (S : Finset V) :
    ∃ P, IsPart S P ∧ ∀ A ∈ P, Closed m S A ∧ Col m A := by
  have key : ∀ n (P : Finset (Finset V)), P.card = n → IsPart S P → (∀ A ∈ P, Col m A) →
      ∃ P, IsPart S P ∧ ∀ A ∈ P, Closed m S A ∧ Col m A := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro P hn hP hQ
      by_cases hc : ∀ A ∈ P, Closed m S A
      · exact ⟨P, hP, fun A hA => ⟨hc A hA, hQ A hA⟩⟩
      · unfold Closed at hc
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

lemma Col.proper {C : Finset V} (h : Col m C) (h0 : E m C C + 4 = 4 * C.card) :
    ∃ c, Proper m C c := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, fun v hv w hw hvw => ?_⟩
  have h1 : eqIn m c C C = 0 := by omega
  have h2 := Finset.sum_eq_zero_iff.1 (Finset.sum_eq_zero_iff.1 h1 v hv) w hw
  simpa [hvw] using h2

/-! ### Removal -/

/-- Removing a group whose two results go to one agent `y` keeps the graph exact, and leaves at
least two agents. -/
lemma removal (hs : ∀ v w, m v w = m w v) (hd : ∀ v, m v v = 0) (hex : Ex m S) {C : Finset V} (hC : C ⊆ S)
    (h0 : C.Nonempty) (hcl : Closed m S C) (hout : E m C (S \ C) = 2) {y : V} (hy : y ∈ S \ C)
    (hy2 : 2 ≤ ∑ w ∈ C, m y w) : Ex m (S \ C) ∧ 2 ≤ (S \ C).card := by
  have hyS := (Finset.mem_sdiff.1 hy).1
  have hyC := (Finset.mem_sdiff.1 hy).2
  have hz : ∀ v ∈ C, ∀ w ∈ S \ C, w ≠ y → m v w = 0 := by
    intro v hv w hw hne
    rw [hs]
    refine eq_zero_of_row hy ?_ hw hne hv
    rw [E_comm hs]; omega
  -- a labeling of the rest without witness extends to `C`
  have ext : ∀ x : V → Bool, ∀ a ∈ S \ C, ∀ b ∈ S \ C,
      ((∃ i ∈ S \ C, ∃ j ∈ S \ C, x i ≠ x j) ∨ ones m (S \ C) x a b y = 0) →
      ∃ v ∈ S \ C, Wit m (S \ C) x a b v := by
    intro x a ha b hb hx
    by_contra hno
    push_neg at hno
    -- the common label of `C`
    obtain ⟨t, ht, htx⟩ : ∃ t : Bool, (ones m (S \ C) x a b y ≠ 0 ∧ t = x y ∨ ones m (S \ C) x a b y = 0 ∧ t = !x y) ∧
        ((∃ i ∈ S \ C, ∃ j ∈ S \ C, x i ≠ x j) ∨ t ≠ x y) := by
      by_cases h : ones m (S \ C) x a b y = 0
      · exact ⟨!x y, Or.inr ⟨h, rfl⟩, Or.inr (by simp)⟩
      · exact ⟨x y, Or.inl ⟨h, rfl⟩, Or.inl (hx.resolve_right h)⟩
    have hin : ∀ {v}, v ∈ S \ C → v ∉ C := fun h => (Finset.mem_sdiff.1 h).2
    have hla : ∀ v, ∀ w ∈ C, loss a b v w = 0 := by
      intro v w hw
      have h1 : w ≠ a := by rintro rfl; exact hin ha hw
      have h2 : w ≠ b := by rintro rfl; exact hin hb hw
      simp [loss, h1, h2]
    obtain ⟨c0, hc0⟩ := h0
    obtain ⟨v, hv, hw⟩ := hex (fun v => if v ∈ C then t else x v) (by
        rcases htx with ⟨i, hi, j, hj, hij⟩ | h
        · exact ⟨i, (Finset.mem_sdiff.1 hi).1, j, (Finset.mem_sdiff.1 hj).1,
            by simpa [hin hi, hin hj] using hij⟩
        · exact ⟨c0, hC hc0, y, hyS, by simpa [hc0, hyC] using h⟩)
      a (Finset.mem_sdiff.1 ha).1 b (Finset.mem_sdiff.1 hb).1
    by_cases hvC : v ∈ C
    · have := zeros_of_wit hw (A := {y}) (Finset.singleton_subset_iff.2 hyS) (by
        intro w hw'
        have hwy : w ≠ y := by simpa using (Finset.mem_sdiff.1 hw').2
        by_cases hwC : w ∈ C
        · exact Or.inr ⟨by simp [hvC, hwC], hla v w hwC⟩
        · exact Or.inl (hz v hvC w (Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 hw').1, hwC⟩) hwy))
      rw [Finset.sum_singleton] at this
      have := hcl.le_one hvC hy
      omega
    · have hvR : v ∈ S \ C := Finset.mem_sdiff.2 ⟨hv, hvC⟩
      have hones : ones m S (fun v => if v ∈ C then t else x v) a b v
          = ones m (S \ C) x a b v + if x v = t then ∑ w ∈ C, m v w else 0 := by
        unfold ones
        rw [← Finset.sum_sdiff hC]
        congr 1
        · refine Finset.sum_congr rfl fun w hw' => ?_
          simp [hvC, hin hw']
        · split_ifs with h
          · refine Finset.sum_congr rfl fun w hw' => ?_
            simp [hvC, hw', h, hla v w hw']
          · refine Finset.sum_eq_zero fun w hw' => ?_
            simp [hvC, hw', h]
      have hdeg : ∑ w ∈ S \ C, m v w + ∑ w ∈ C, m v w = ∑ w ∈ S, m v w := Finset.sum_sdiff hC
      have hnv := hno v hvR
      unfold Wit at hnv hw
      rw [hones] at hw
      by_cases hvy : v = y
      · subst hvy
        rcases ht with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
        · simp only [if_true] at hw
          exact hnv ⟨by omega, by omega⟩
        · simp [h1] at hw
      · have h1 : ∑ w ∈ C, m v w = 0 :=
          Finset.sum_eq_zero fun w hw' => by rw [hs]; exact hz w hw' v hvR hvy
        simp only [h1, ite_self, add_zero] at hw hdeg
        exact hnv ⟨hw.1, by omega⟩
  refine ⟨fun x hx a ha b hb => ext x a ha b hb (Or.inl hx), ?_⟩
  by_contra hcard
  have h1 : S \ C = {y} := by
    refine (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.2 hy) ?_).symm
    simp; omega
  obtain ⟨v, hv, hw⟩ := ext (fun _ => true) y hy y hy (Or.inr (by simp [ones, h1, hd]))
  rw [h1] at hw hv
  obtain rfl := Finset.mem_singleton.1 hv
  have := hw.2
  simp [hd] at this

/-! ### The bound -/

theorem four_card_le (hs : ∀ v w, m v w = m w v) (hd : ∀ v, m v v = 0) :
    ∀ n (S : Finset V), S.card = n → 2 ≤ n → Ex m S → 4 * S.card ≤ E m S S + 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hn h2 hex
    obtain ⟨P, hP, hQ⟩ := exists_groups hs hd S
    -- one group
    by_cases hone : S ∈ P
    · by_contra hlt
      have hcol := (hQ S hone).2
      obtain ⟨e, he⟩ := E_even hs hd S
      have h0 : E m S S + 4 = 4 * S.card := by
        obtain ⟨c, hc⟩ := hcol; omega
      obtain ⟨c, hc⟩ := hcol.proper h0
      obtain ⟨i, hi⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
      have hnc : ∃ i ∈ S, ∃ j ∈ S, c i ≠ c j := by
        by_contra hall
        push_neg at hall
        have : E m S S = 0 := Finset.sum_eq_zero fun v hv => Finset.sum_eq_zero fun w hw =>
          hc v hv w hw (hall v hv w hw)
        omega
      obtain ⟨v, hv, hw⟩ := hex c hnc i hi i hi
      exact not_wit_of_blind (fun w hw' hx => by simp [hc v hv w hw' hx]) hw
    have hproper : ∀ A ∈ P, (S \ A).Nonempty := fun A hA => Finset.sdiff_nonempty.2 fun h =>
      hone (Finset.Subset.antisymm h (hP.sub A hA) ▸ hA)
    by_cases hrem : ∃ C ∈ P, E m C (S \ C) = 2 ∧ E m C C + 4 = 4 * C.card
    · obtain ⟨C, hC, hout, htree⟩ := hrem
      have hCS := hP.sub C hC
      obtain ⟨c, hc⟩ := (hQ C hC).2.proper htree
      obtain ⟨y, hy, hy2⟩ := (quiet_of_proper hCS (hP.ne C hC) hc (by omega)).target hex hCS
        (by omega)
      obtain ⟨hex', hcard⟩ := removal hs hd hex hCS (hP.ne C hC) (hQ C hC).1 hout hy hy2
      have hpos := Finset.card_pos.2 (hP.ne C hC)
      have hsum := Finset.card_sdiff_add_card_eq_card hCS
      have := ih (S \ C).card (by omega) (S \ C) rfl hcard hex'
      have h1 := E_split (m := m) (A := S) hCS
      have h2 : E m S C = E m C S := E_comm hs S C
      have h3 := E_split (m := m) (A := C) hCS
      have h4 : E m S (S \ C) = E m (S \ C) (S \ C) + E m C (S \ C) := by
        conv_lhs => rw [← Finset.sdiff_union_of_subset hCS]
        rw [E_union_left Finset.sdiff_disjoint, Finset.union_sdiff_right,
          Finset.sdiff_eq_self_of_disjoint Finset.sdiff_disjoint]
      omega
    · push_neg at hrem
      refine bound_of_partition hs hd hex _ P rfl hP fun A hA => ⟨(hQ A hA).1, ?_⟩
      have hAS := hP.sub A hA
      have hcol := (hQ A hA).2
      have h1 := two_le_out hs hex hAS (hP.ne A hA) (hproper A hA)
      have h3 : 4 * A.card ≤ E m A A + 4 := by obtain ⟨c, hc⟩ := hcol; omega
      obtain ⟨e, he⟩ := E_even hs hd A
      by_cases htree : E m A A + 4 = 4 * A.card
      · obtain ⟨c, hc⟩ := hcol.proper htree
        have := hrem A hA
        by_cases h4 : E m A (S \ A) = 3
        · exact Or.inl ⟨h4, htree, quiet_of_proper hAS (hP.ne A hA) hc (by omega)⟩
        · exact Or.inr ⟨h3, by omega, Or.inr (Or.inr (Or.inl ⟨c, hc⟩))⟩
      · exact Or.inr ⟨h3, by omega, Or.inr (Or.inl (by omega))⟩

end ExactDiagnosis
