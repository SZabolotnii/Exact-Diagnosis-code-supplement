import ExactDiagnosis.Core

set_option linter.unusedSectionVars false

/-!
# The lower bound `2 * size + 2 ≥ 4 * |S|` for exact graphs on `S`

Parts of a partition of `S` are merged one pair at a time. For a part `W` write
`x(W) = e(W) - 2(|W| - 1)` and `s(W) = h(W) + 2 x(W)`; in the code `E m W W = 2 e(W)` and
`E m W (S \ W) = h(W)`. A light part has `s = 3`, a heavy part has `s ≥ 4`.
-/

open Finset

namespace ExactDiagnosis

variable {V : Type*} [DecidableEq V] {m : V → V → ℕ} {S : Finset V}

/-! ### Partitions and merging -/

structure IsPart (S : Finset V) (P : Finset (Finset V)) : Prop where
  sub : ∀ A ∈ P, A ⊆ S
  ne : ∀ A ∈ P, A.Nonempty
  disj : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B
  cover : ∀ v ∈ S, ∃ A ∈ P, v ∈ A

def merge (P : Finset (Finset V)) (A B : Finset V) : Finset (Finset V) :=
  insert (A ∪ B) ((P.erase A).erase B)

lemma mem_merge {P : Finset (Finset V)} {A B C : Finset V} (h : C ∈ merge P A B) :
    C = A ∪ B ∨ (C ∈ P ∧ C ≠ A ∧ C ≠ B) := by
  simp only [merge, Finset.mem_insert, Finset.mem_erase] at h
  tauto

lemma card_merge {P : Finset (Finset V)} {A B : Finset V} (hA : A ∈ P) (hB : B ∈ P) (h : A ≠ B) :
    (merge P A B).card < P.card := by
  have h1 := Finset.card_insert_le (A ∪ B) ((P.erase A).erase B)
  have h2 := Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨h.symm, hB⟩)
  have h3 := Finset.card_erase_of_mem hA
  have h4 : 0 < (P.erase A).card := Finset.card_pos.2 ⟨B, Finset.mem_erase.2 ⟨h.symm, hB⟩⟩
  unfold merge
  omega

lemma IsPart.merge {P : Finset (Finset V)} (hP : IsPart S P) {A B : Finset V} (hA : A ∈ P)
    (hB : B ∈ P) : IsPart S (merge P A B) := by
  refine ⟨fun C hC => ?_, fun C hC => ?_, fun C hC D hD hne => ?_, fun v hv => ?_⟩
  · rcases mem_merge hC with rfl | h
    · exact Finset.union_subset (hP.sub A hA) (hP.sub B hB)
    · exact hP.sub C h.1
  · rcases mem_merge hC with rfl | h
    · exact (hP.ne A hA).mono Finset.subset_union_left
    · exact hP.ne C h.1
  · rcases mem_merge hC with rfl | h <;> rcases mem_merge hD with rfl | h'
    · exact absurd rfl hne
    · exact Finset.disjoint_union_left.2 ⟨hP.disj A hA D h'.1 h'.2.1.symm,
        hP.disj B hB D h'.1 h'.2.2.symm⟩
    · exact Finset.disjoint_union_right.2 ⟨hP.disj C h.1 A hA h.2.1, hP.disj C h.1 B hB h.2.2⟩
    · exact hP.disj C h.1 D h'.1 hne
  · obtain ⟨C, hC, hvC⟩ := hP.cover v hv
    by_cases h1 : C = A
    · exact ⟨A ∪ B, by simp [ExactDiagnosis.merge], by simp [← h1, hvC]⟩
    by_cases h2 : C = B
    · exact ⟨A ∪ B, by simp [ExactDiagnosis.merge], by simp [← h2, hvC]⟩
    · exact ⟨C, by simp [ExactDiagnosis.merge, h1, h2, hC], hvC⟩

lemma IsPart.sum {P : Finset (Finset V)} (hP : IsPart S P) (g : V → ℕ) :
    ∑ v ∈ S, g v = ∑ A ∈ P, ∑ v ∈ A, g v := by
  have : S = P.biUnion id := by
    ext v
    simp only [Finset.mem_biUnion, id]
    exact ⟨fun h => hP.cover v h, fun ⟨A, hA, h⟩ => hP.sub A hA h⟩
  conv_lhs => rw [this]
  exact Finset.sum_biUnion fun A hA B hB h => hP.disj A hA B hB h

/-! ### Kinds of parts -/

/-- No pair with two results leaves `A`. -/
def Closed (m : V → V → ℕ) (S A : Finset V) : Prop := ∀ v ∈ A, ∀ w ∈ S, 2 ≤ m v w → w ∈ A

lemma Closed.union {A B : Finset V} (hA : Closed m S A) (hB : Closed m S B) :
    Closed m S (A ∪ B) := by
  intro v hv w hw h
  rcases Finset.mem_union.1 hv with h' | h'
  · exact Finset.mem_union_left _ (hA v h' w hw h)
  · exact Finset.mem_union_right _ (hB v h' w hw h)

lemma Closed.le_one {A : Finset V} (hA : Closed m S A) {v w : V} (hv : v ∈ A) (hw : w ∈ S \ A) :
    m v w ≤ 1 := by
  by_contra h
  exact (Finset.mem_sdiff.1 hw).2 (hA v hv w (Finset.mem_sdiff.1 hw).1 (by omega))

structure Light (m : V → V → ℕ) (S W : Finset V) : Prop where
  out : E m W (S \ W) = 3
  tree : E m W W + 4 = 4 * W.card
  quiet : Quiet m S W

structure Heavy (m : V → V → ℕ) (S W : Finset V) : Prop where
  tree : 4 * W.card ≤ E m W W + 4
  slack : 4 * W.card ≤ E m W W + E m W (S \ W)
  shape : 4 * W.card < E m W W + E m W (S \ W) ∨ 4 * W.card < E m W W + 4 ∨
    (∃ c, Proper m W c) ∨ ∃ a ∈ W, ∑ w ∈ S \ W, m a w = 1

/-- Counting results after a merge. -/
lemma merge_counts (hs : ∀ v w, m v w = m w v) {D U : Finset V} (hD : D ⊆ S) (hU : U ⊆ S)
    (hdj : Disjoint D U) :
    E m (D ∪ U) (D ∪ U) = E m D D + E m U U + 2 * E m D U ∧
    E m D (S \ D) = E m D U + E m D (S \ (D ∪ U)) ∧
    E m U (S \ U) = E m D U + E m U (S \ (D ∪ U)) ∧
    E m (D ∪ U) (S \ (D ∪ U)) = E m D (S \ (D ∪ U)) + E m U (S \ (D ∪ U)) ∧
    (D ∪ U).card = D.card + U.card := by
  have hW : D ∪ U ⊆ S := Finset.union_subset hD hU
  have a1 := E_split (m := m) (A := D) hW
  have a2 := E_split (m := m) (A := D) hD
  have a3 := E_split (m := m) (A := U) hW
  have a4 := E_split (m := m) (A := U) hU
  rw [E_union_right hdj] at a1 a3
  have a5 := E_comm hs U D
  refine ⟨?_, by omega, by omega, E_union_left hdj, Finset.card_union_of_disjoint hdj⟩
  rw [E_union_left hdj, E_union_right hdj, E_union_right hdj]
  omega

/-- A light part joins a heavy part with slack above four: the result is heavy. -/
lemma heavy_merge (hs : ∀ v w, m v w = m w v) {D U : Finset V} (hD : D ⊆ S) (hU : U ⊆ S)
    (hdj : Disjoint D U) (hDh : Heavy m S D) (hUl : Light m S U) (h2 : 2 ≤ E m D U)
    (h5 : 4 * D.card < E m D D + E m D (S \ D)) : Heavy m S (D ∪ U) := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := merge_counts hs hD hU hdj
  have := hUl.out
  have := hUl.tree
  have := hDh.tree
  refine ⟨by omega, by omega, ?_⟩
  by_cases h6 : 4 * (D ∪ U).card < E m (D ∪ U) (D ∪ U) + E m (D ∪ U) (S \ (D ∪ U))
  · exact Or.inl h6
  by_cases h7 : 4 * (D ∪ U).card < E m (D ∪ U) (D ∪ U) + 4
  · exact Or.inr (Or.inl h7)
  refine Or.inr (Or.inr (Or.inr ?_))
  have h1 : E m U (S \ (D ∪ U)) = 1 := by omega
  obtain ⟨a, ha, hne⟩ : ∃ a ∈ U, ∑ w ∈ S \ (D ∪ U), m a w ≠ 0 := by
    by_contra h
    push_neg at h
    have : E m U (S \ (D ∪ U)) = 0 := Finset.sum_eq_zero h
    omega
  have := row_le_E (m := m) (B := S \ (D ∪ U)) ha
  exact ⟨a, Finset.mem_union_right _ ha, by omega⟩

/-- If one row holds all results between `A` and `B`, the other rows are empty. -/
lemma eq_zero_of_row {A B : Finset V} {p : V} (hp : p ∈ A) (h : E m A B ≤ ∑ w ∈ B, m p w)
    {v w : V} (hv : v ∈ A) (hne : v ≠ p) (hw : w ∈ B) : m v w = 0 := by
  have h1 : ∑ w ∈ B, m v w + ∑ w ∈ B, m p w ≤ E m A B :=
    Finset.add_le_sum (f := fun v => ∑ w ∈ B, m v w) (fun _ _ => Nat.zero_le _) hv hp hne
  have h2 : m v w ≤ ∑ w ∈ B, m v w := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hw
  omega

/-- A light part joins a heavy part with slack four: the result is light, unless it is everything. -/
lemma light_merge (hs : ∀ v w, m v w = m w v) (hd : ∀ v, m v v = 0) (hex : Ex m S)
    {D U : Finset V} (hD : D ⊆ S) (hU : U ⊆ S) (hdj : Disjoint D U) (hDc : Closed m S D)
    (hDh : Heavy m S D) (hUl : Light m S U) {u : V} (hu : u ∈ D) (h2 : 2 ≤ ∑ w ∈ U, m u w)
    (h4 : E m D D + E m D (S \ D) = 4 * D.card) (hne : (S \ (D ∪ U)).Nonempty) :
    Light m S (D ∪ U) := by
  have hW : D ∪ U ⊆ S := Finset.union_subset hD hU
  have hWne : (D ∪ U).Nonempty := ⟨u, Finset.mem_union_left _ hu⟩
  obtain ⟨c1, c2, c3, c4, c5⟩ := merge_counts hs hD hU hdj
  have huE := row_le_E (m := m) (B := U) hu
  have t1 := hUl.out
  have t2 := hUl.tree
  have t3 := hDh.tree
  have t4 := two_le_out hs hex hW hWne hne
  obtain ⟨e, he⟩ := E_even hs hd (D ∪ U)
  have hDU : E m D U = 2 := by omega
  have hDtree : E m D D + 4 = 4 * D.card := by omega
  have hDout : E m D (S \ (D ∪ U)) = 2 := by omega
  have hUout : E m U (S \ (D ∪ U)) = 1 := by omega
  refine ⟨by omega, by omega, ?_⟩
  obtain ⟨j, hj⟩ := hne
  by_cases hrow : ∀ v ∈ D ∪ U, ∑ w ∈ S \ (D ∪ U), m v w ≤ 1
  · -- label the whole part by `true`
    refine ⟨fun v => decide (v ∈ D ∪ U), u, Finset.mem_union_left _ hu, u, hD hu,
      fun v hv => by simpa using hv, fun v hv hw => ?_, fun v hv w _ hx => ?_⟩
    · have := zeros_of_wit hw (A := S \ (D ∪ U)) Finset.sdiff_subset (by
        intro w hw'
        have : w ∈ D ∪ U := by
          by_contra hc
          rw [Finset.mem_sdiff] at hw'
          exact hw'.2 (Finset.mem_sdiff.2 ⟨hw'.1, hc⟩)
        exact Or.inr ⟨by simp only [hv, this], loss_self _ _ _⟩)
      have := hrow v hv
      omega
    · simp only [hv, decide_true] at hx
      exact absurd hx (by simp)
  · -- one agent `p` of `D` sends both remaining results of `D`
    push_neg at hrow
    obtain ⟨p, hpW, hp2⟩ := hrow
    have hpD : p ∈ D := by
      rcases Finset.mem_union.1 hpW with h | h
      · exact h
      · have := row_le_E (m := m) (B := S \ (D ∪ U)) h
        omega
    have zU : ∀ v ∈ D, v ≠ u → ∀ w ∈ U, m v w = 0 := fun v hv hvu w hw =>
      eq_zero_of_row hu (by omega) hv hvu hw
    have zO : ∀ v ∈ D, v ≠ p → ∀ w ∈ S \ (D ∪ U), m v w = 0 := fun v hv hvp w hw =>
      eq_zero_of_row hpD (by omega) hv hvp hw
    have hsplit : S \ D = U ∪ (S \ (D ∪ U)) := by
      ext v
      have h1 : v ∈ U → v ∈ S := fun h => hU h
      have h2 : v ∈ U → v ∉ D := fun h => Finset.disjoint_right.1 hdj h
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto
    have hdj' : Disjoint U (S \ (D ∪ U)) :=
      Finset.disjoint_sdiff.mono_left Finset.subset_union_right
    obtain ⟨c, hc⟩ : ∃ c, Proper m D c := by
      rcases hDh.shape with h | h | h | ⟨a, ha, h1⟩
      · omega
      · omega
      · exact h
      · exfalso
        rw [hsplit, Finset.sum_union hdj'] at h1
        by_cases hau : a = u
        · subst hau; omega
        by_cases hap : a = p
        · subst hap; omega
        rw [Finset.sum_eq_zero (zU a ha hau), Finset.sum_eq_zero (zO a ha hap)] at h1
        omega
    have hUD : ∀ {v}, v ∈ U → v ∉ D := fun h => Finset.disjoint_right.1 hdj h
    have hOD : ∀ {v}, v ∈ S \ (D ∪ U) → v ∉ D ∧ v ∉ U := fun h => by
      have := (Finset.mem_sdiff.1 h).2
      simpa [not_or] using this
    have hS : ∀ v ∈ S, v ∈ D ∨ v ∈ U ∨ v ∈ S \ (D ∪ U) := fun v hv => by
      simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
    by_cases hcu : c p = c u
    · -- same colour: a labeling of all agents without a witness
      exfalso
      obtain ⟨v, hv, hw⟩ := hex (fun v => decide (v ∈ D ∧ c v = c p))
        ⟨p, hD hpD, j, (Finset.mem_sdiff.1 hj).1, by simp [hpD, (hOD hj).1]⟩ u (hD hu) u (hD hu)
      by_cases hvD : v ∈ D
      · refine not_wit_of_blind (fun w hwS hx => ?_) hw
        rcases hS w hwS with hwD | hwU | hwO
        · have : c v = c w := by
            simp only [hvD, hwD, true_and] at hx
            exact bool_cancel hx
          simp [hc v hvD w hwD this]
        · have : c v ≠ c p := by simpa [hvD, hUD hwU] using hx
          rw [zU v hvD (by rintro rfl; exact this hcu.symm) w hwU]; omega
        · have : c v ≠ c p := by simpa [hvD, (hOD hwO).1] using hx
          rw [zO v hvD (by rintro rfl; exact this rfl) w hwO]; omega
      · -- outside `D` the zeros come from `p` or from `u`, one each at most
        have hvD' : v ∈ S \ D := Finset.mem_sdiff.2 ⟨hv, hvD⟩
        have h1 : ∀ q ∈ D, (∀ w ∈ D, w ≠ q → m v w = 0) → False := by
          intro q hq hz
          have := zeros_of_wit hw (A := {q}) (Finset.singleton_subset_iff.2 (hD hq)) (by
            intro w hw'
            by_cases hwD : w ∈ D
            · exact Or.inl (hz w hwD (by simpa using (Finset.mem_sdiff.1 hw').2))
            · exact Or.inr ⟨by simp [hvD, hwD], loss_self _ _ _⟩)
          rw [Finset.sum_singleton, hs] at this
          have := hDc.le_one hq hvD'
          omega
        rcases hS v hv with h | h | h
        · exact hvD h
        · exact h1 u hu fun w hw' hne => by rw [hs]; exact zU w hw' hne v h
        · exact h1 p hpD fun w hw' hne => by rw [hs]; exact zO w hw' hne v h
    · -- different colours: combine the colouring of `D` with the quiet labeling of `U`
      obtain ⟨x, a, ha, b, hb, hout, hnw, hl⟩ := hUl.quiet
      have hx' : ∀ v, v ∉ D → (if v ∈ D then decide (c v = c p) else x v) = x v :=
        fun v hv => by simp [hv]
      have hupd : u ∈ D ∧ ¬ c u = c p := ⟨hu, fun h => hcu h.symm⟩
      have hUS : ∀ {w}, w ∈ D → w ∈ S \ U := fun h =>
        Finset.mem_sdiff.2 ⟨hD h, fun h' => hUD h' h⟩
      have hOS : ∀ {w}, w ∈ S \ (D ∪ U) → w ∈ S \ U := fun h =>
        Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 h).1, (hOD h).2⟩
      refine ⟨fun v => if v ∈ D then decide (c v = c p) else x v, a, Finset.mem_union_right _ ha,
        b, hb, fun v hv => ?_, fun v hv => ?_, fun v hv w hw hx => ?_⟩
      · rw [Finset.mem_union, not_or] at hv
        simp [hv.1, hout v hv.2]
      · rcases Finset.mem_union.1 hv with hvD | hvU
        · refine not_wit_of_blind fun w hwS hx => ?_
          rcases hS w hwS with hwD | hwU | hwO
          · have : c v = c w := by
              simp only [hvD, hwD, if_true] at hx
              exact bool_cancel hx
            simp [hc v hvD w hwD this]
          · by_cases hvu : v = u
            · subst hvu
              simp only [hu, hUD hwU, if_true, if_false, hupd.2, decide_false] at hx
              have := hl w hwU v (hUS hu) hx.symm
              rw [hs]
              refine this.trans (le_of_eq ?_)
              unfold loss; congr 1; simp only [eq_iff_iff]; tauto
            · rw [zU v hvD hvu w hwU]; omega
          · by_cases hvp : v = p
            · subst hvp
              simp [hvD, (hOD hwO).1, hout w (hOD hwO).2] at hx
            · rw [zO v hvD hvp w hwO]; omega
        · -- an agent of `U` sees the same as in the quiet labeling of `U`
          have : ones m S (fun v => if v ∈ D then decide (c v = c p) else x v) a b v
              = ones m S x a b v := by
            refine Finset.sum_congr rfl fun w hwS => ?_
            by_cases hwD : w ∈ D
            · by_cases hwu : w = u
              · subst hwu
                simp [hUD hvU, hu, hupd.2, hout w (fun h => hUD h hu)]
              · have : m v w = 0 := by rw [hs]; exact zU w hwD hwu v hvU
                simp [this]
            · simp [hUD hvU, hwD]
          unfold Wit
          rw [this]
          exact hnw v hvU
      · rcases Finset.mem_union.1 hv with hvD | hvU
        · by_cases hvp : v = p
          · subst hvp; simp [hvD] at hx
          · rw [zO v hvD hvp w hw]; omega
        · exact hl v hvU w (hOS hw) (by simpa [hUD hvU] using hx)

end ExactDiagnosis
