import Mathlib

set_option linter.unusedSectionVars false

/-!
# Lower bound for two labels and one silent loss, on a finite set of agents

`m v w` is the number of comparison results of the pair `{v, w}`; agents are the elements of a
finite set `S`. The public statements are in `ExactDiagnosis.OneLoss`; this file holds the tools.
-/

open Finset

namespace ExactDiagnosis

variable {V : Type*} [DecidableEq V]

/-- Results between `A` and `B`, summed over ordered pairs. -/
def E (m : V → V → ℕ) (A B : Finset V) : ℕ := ∑ v ∈ A, ∑ w ∈ B, m v w

/-- One lost result of the pair `{a, b}`; `a = b` means that nothing is lost. -/
def loss (a b v w : V) : ℕ := if a ≠ b ∧ ((v = a ∧ w = b) ∨ (v = b ∧ w = a)) then 1 else 0

/-- Ones received by `v`. -/
def ones (m : V → V → ℕ) (S : Finset V) (x : V → Bool) (a b v : V) : ℕ :=
  ∑ w ∈ S, if x v = x w then m v w - loss a b v w else 0

/-- `v` received a one and sees at least two zeros, a lost result counted as a zero. -/
def Wit (m : V → V → ℕ) (S : Finset V) (x : V → Bool) (a b v : V) : Prop :=
  1 ≤ ones m S x a b v ∧ ones m S x a b v + 2 ≤ ∑ w ∈ S, m v w

/-- Exactness on the agents `S` for two labels and at most one lost result. -/
def Ex (m : V → V → ℕ) (S : Finset V) : Prop :=
  ∀ x : V → Bool, (∃ i ∈ S, ∃ j ∈ S, x i ≠ x j) → ∀ a ∈ S, ∀ b ∈ S, ∃ v ∈ S, Wit m S x a b v

@[simp] lemma loss_self (a v w : V) : loss a a v w = 0 := by simp [loss]

lemma loss_of_not_mem {a b v w : V} (ha : v ≠ a) (hb : v ≠ b) : loss a b v w = 0 := by
  simp [loss, ha, hb]

lemma loss_of_ne_left {a b v w : V} (h1 : v ≠ a) (h2 : w ≠ a) : loss a b v w = 0 := by
  simp [loss, h1, h2]

variable {m : V → V → ℕ} {S : Finset V}

lemma not_wit_of_blind {x : V → Bool} {a b v : V}
    (h : ∀ w ∈ S, x v = x w → m v w ≤ loss a b v w) : ¬ Wit m S x a b v := by
  rintro ⟨h1, -⟩
  have : ones m S x a b v = 0 := by
    refine Finset.sum_eq_zero fun w hw => ?_
    split_ifs with hx
    · have := h w hw hx; omega
    · rfl
  omega

lemma bool_cancel : ∀ {a b c : Bool}, decide (a = c) = decide (b = c) → a = b := by decide

/-- The zeros of a witness come from any set outside which it sees only ones. -/
lemma zeros_of_wit {x : V → Bool} {a b v : V} (h : Wit m S x a b v) {A : Finset V} (hA : A ⊆ S)
    (hx : ∀ w ∈ S \ A, m v w = 0 ∨ (x v = x w ∧ loss a b v w = 0)) : 2 ≤ ∑ w ∈ A, m v w := by
  have h1 : ∑ w ∈ S \ A, m v w ≤ ones m S x a b v := by
    unfold ones
    rw [← Finset.sum_sdiff hA]
    refine le_trans (Finset.sum_le_sum fun w hw => ?_) (Nat.le_add_right _ _)
    rcases hx w hw with h0 | ⟨h1, h2⟩
    · simp [h0]
    · rw [if_pos h1, h2]; exact le_rfl
  have h2 : ∑ w ∈ S \ A, m v w + ∑ w ∈ A, m v w = ∑ w ∈ S, m v w := Finset.sum_sdiff hA
  have := h.2
  omega

section E
lemma E_union_left {A B C : Finset V} (h : Disjoint A B) : E m (A ∪ B) C = E m A C + E m B C := by
  simp [E, Finset.sum_union h]

lemma E_union_right {A B C : Finset V} (h : Disjoint B C) : E m A (B ∪ C) = E m A B + E m A C := by
  simp [E, Finset.sum_union h, Finset.sum_add_distrib]

lemma E_comm (hs : ∀ v w, m v w = m w v) (A B : Finset V) : E m A B = E m B A := by
  unfold E
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => hs w v

lemma E_split {A W : Finset V} (h : W ⊆ S) : E m A S = E m A W + E m A (S \ W) := by
  rw [← E_union_right Finset.disjoint_sdiff, Finset.union_sdiff_of_subset h]

lemma E_mono {A A' B B' : Finset V} (h : A ⊆ A') (h' : B ⊆ B') : E m A B ≤ E m A' B' :=
  le_trans (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset h')
    (Finset.sum_le_sum_of_subset h)

lemma row_le_E {A B : Finset V} {v : V} (hv : v ∈ A) : ∑ w ∈ B, m v w ≤ E m A B := by
  have := E_mono (m := m) (Finset.singleton_subset_iff.2 hv) (Finset.Subset.refl B)
  simpa [E] using this

lemma le_E {A B : Finset V} {v w : V} (hv : v ∈ A) (hw : w ∈ B) : m v w ≤ E m A B := by
  have := E_mono (m := m) (Finset.singleton_subset_iff.2 hv) (Finset.singleton_subset_iff.2 hw)
  simpa [E] using this

lemma E_even (hs : ∀ v w, m v w = m w v) (hd : ∀ v, m v v = 0) (A : Finset V) :
    Even (E m A A) := by
  induction A using Finset.induction_on with
  | empty => simp [E]
  | insert a A ha ih =>
    have hdj : Disjoint {a} A := by simpa using ha
    rw [Finset.insert_eq, E_union_left hdj, E_union_right hdj, E_union_right hdj,
      E_comm hs A {a}]
    have : E m {a} {a} = 0 := by simp [E, hd]
    rw [this, Nat.even_iff]; rw [Nat.even_iff] at ih; omega
end E

/-- A labeling equal to `false` outside `W` that produces no witness in `W`, while every result
leaving `W` is unequal or lost. -/
def Quiet (m : V → V → ℕ) (S W : Finset V) : Prop :=
  ∃ x : V → Bool, ∃ a ∈ W, ∃ b ∈ S, (∀ v, v ∉ W → x v = false) ∧ (∀ v ∈ W, ¬ Wit m S x a b v) ∧
    ∀ v ∈ W, ∀ w ∈ S \ W, x v = false → m v w ≤ loss a b v w

/-- A proper set of agents has at least two results leaving it. -/
lemma two_le_out (hs : ∀ v w, m v w = m w v) (hex : Ex m S) {W : Finset V} (hW : W ⊆ S)
    (h0 : W.Nonempty) (h1 : (S \ W).Nonempty) : 2 ≤ E m W (S \ W) := by
  obtain ⟨i, hi⟩ := h0
  obtain ⟨j, hj⟩ := h1
  have hj' := Finset.mem_sdiff.1 hj
  obtain ⟨v, hv, hw⟩ := hex (fun v => decide (v ∈ W)) ⟨i, hW hi, j, hj'.1, by simp [hi, hj'.2]⟩
    i (hW hi) i (hW hi)
  by_cases hvW : v ∈ W
  · refine (zeros_of_wit hw (A := S \ W) Finset.sdiff_subset ?_).trans (row_le_E hvW)
    intro w hw'
    have : w ∈ W := by
      by_contra hc
      simp only [Finset.mem_sdiff] at hw'
      exact hw'.2 ⟨hw'.1, hc⟩
    simp [hvW, this]
  · rw [E_comm hs]
    refine (zeros_of_wit hw (A := W) hW ?_).trans (row_le_E (Finset.mem_sdiff.2 ⟨hv, hvW⟩))
    intro w hw'
    simp [hvW, (Finset.mem_sdiff.1 hw').2]

lemma sum_loss_le (a b : V) (W : Finset V) (T : Finset V) (hWT : Disjoint W T) :
    ∑ v ∈ W, ∑ w ∈ T, loss a b v w ≤ 1 := by
  rw [← Finset.sum_product']
  have key : ∀ p ∈ W ×ˢ T, ∀ q ∈ W ×ˢ T, loss a b p.1 p.2 ≠ 0 → loss a b q.1 q.2 ≠ 0 → p = q := by
    rintro ⟨v, w⟩ hp ⟨v', w'⟩ hq h1 h2
    simp only [Finset.mem_product] at hp hq
    have d := @(Finset.disjoint_left.1 hWT)
    simp only [loss, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h1 h2
    obtain ⟨-, h1⟩ := h1
    obtain ⟨-, h2⟩ := h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd hq.2 (d hp.1)
    · exact absurd hq.2 (d hp.1)
    · rfl
  by_cases h : ∃ p ∈ W ×ˢ T, loss a b p.1 p.2 ≠ 0
  · obtain ⟨p, hp, hp0⟩ := h
    rw [Finset.sum_eq_single_of_mem p hp]
    · unfold loss; split_ifs <;> omega
    · intro q hq hne
      by_contra h0
      exact hne (key q hq p hp h0 hp0)
  · push_neg at h
    rw [Finset.sum_eq_zero h]; omega

/-- A quiet set sends at least two results to one outside agent. -/
lemma Quiet.target (hex : Ex m S) {W : Finset V} (hW : W ⊆ S) (hq : Quiet m S W)
    (h2 : 2 ≤ E m W (S \ W)) : ∃ u ∈ S \ W, 2 ≤ ∑ w ∈ W, m u w := by
  obtain ⟨x, a, ha, b, hb, hout, hnw, hl⟩ := hq
  obtain ⟨j, hj⟩ : (S \ W).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h, E] at h2
  obtain ⟨i, hi, hxi⟩ : ∃ i ∈ W, x i = true := by
    by_contra h
    push_neg at h
    have h' : ∀ i ∈ W, x i = false := fun i hi => by simpa using h i hi
    have : E m W (S \ W) ≤ ∑ v ∈ W, ∑ w ∈ S \ W, loss a b v w :=
      Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun w hw => hl v hv w hw (h' v hv)
    have := sum_loss_le a b W (S \ W) Finset.disjoint_sdiff
    omega
  have hj' := Finset.mem_sdiff.1 hj
  obtain ⟨u, hu, hw⟩ := hex x ⟨i, hW hi, j, hj'.1, by simp [hxi, hout j hj'.2]⟩ a (hW ha) b hb
  have huW : u ∉ W := fun h => hnw u h hw
  refine ⟨u, Finset.mem_sdiff.2 ⟨hu, huW⟩, zeros_of_wit hw hW fun w hw' => Or.inr ?_⟩
  have hw'' := (Finset.mem_sdiff.1 hw').2
  refine ⟨by rw [hout u huW, hout w hw''], loss_of_ne_left ?_ ?_⟩
  · rintro rfl; exact huW ha
  · rintro rfl; exact hw'' ha

/-- `c` separates every compared pair inside `C`. -/
def Proper (m : V → V → ℕ) (C : Finset V) (c : V → Bool) : Prop :=
  ∀ v ∈ C, ∀ w ∈ C, c v = c w → m v w = 0

/-- A properly coloured set with at most three results leaving it is quiet. -/
lemma quiet_of_proper {C : Finset V} (hC : C ⊆ S) (h0 : C.Nonempty) {c : V → Bool}
    (hc : Proper m C c) (h3 : E m C (S \ C) ≤ 3) : Quiet m S C := by
  -- choose the colour with at most one result leaving
  obtain ⟨c, hc, h1⟩ : ∃ c : V → Bool, Proper m C c ∧
      E m (C.filter fun v => c v = false) (S \ C) ≤ 1 := by
    have hsplit : E m (C.filter fun v => c v = false) (S \ C)
        + E m (C.filter fun v => ¬ c v = false) (S \ C) = E m C (S \ C) := by
      unfold E; exact Finset.sum_filter_add_sum_filter_not _ _ _
    by_cases h : E m (C.filter fun v => c v = false) (S \ C) ≤ 1
    · exact ⟨c, hc, h⟩
    · refine ⟨fun v => !c v, fun v hv w hw h => hc v hv w hw (by simpa using h), ?_⟩
      have : (C.filter fun v => (!c v) = false) = C.filter fun v => ¬ c v = false := by
        ext v; simp
      rw [this]; omega
  obtain ⟨a, ha, b, hb, hab⟩ : ∃ a ∈ C, ∃ b ∈ S, ∀ v ∈ C, ∀ w ∈ S \ C, c v = false →
      m v w ≤ loss a b v w := by
    by_cases h : ∃ a ∈ C, ∃ b ∈ S \ C, c a = false ∧ m a b ≠ 0
    · obtain ⟨a, ha, b, hb, hca, hm⟩ := h
      have hab : a ≠ b := by rintro rfl; exact (Finset.mem_sdiff.1 hb).2 ha
      refine ⟨a, ha, b, (Finset.mem_sdiff.1 hb).1, fun v hv w hw hcv => ?_⟩
      have hle : ∀ p ∈ (C.filter fun v => c v = false) ×ˢ (S \ C), p ≠ (a, b) →
          m p.1 p.2 + m a b ≤ 1 := by
        intro p hp hne
        refine le_trans ?_ h1
        unfold E
        rw [← Finset.sum_product']
        exact Finset.add_le_sum (f := fun p : V × V => m p.1 p.2) (fun _ _ => Nat.zero_le _) hp
          (Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨ha, hca⟩, hb⟩) hne
      by_cases hp : (v, w) = (a, b)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
        have := le_E (m := m) (Finset.mem_filter.2 ⟨hv, hcv⟩ :
          v ∈ C.filter fun v => c v = false) hw
        simp only [loss, ne_eq, hab, not_false_eq_true, and_self, true_or, if_true]
        omega
      · have := hle (v, w) (Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hv, hcv⟩, hw⟩) hp
        simp only at this
        omega
    · push_neg at h
      obtain ⟨a, ha⟩ := h0
      exact ⟨a, ha, a, hC ha, fun v hv w hw hcv => by simp [h v hv w hw hcv]⟩
  refine ⟨fun v => if v ∈ C then c v else false, a, ha, b, hb, fun v hv => by simp [hv],
    fun v hv => not_wit_of_blind fun w hw hx => ?_, fun v hv w hw hx => ?_⟩
  · by_cases hwC : w ∈ C
    · simp only [hv, hwC, if_true] at hx
      simp [hc v hv w hwC hx]
    · simp only [hv, hwC, if_true, if_false] at hx
      exact hab v hv w (Finset.mem_sdiff.2 ⟨hw, hwC⟩) hx
  · simp only [hv, if_true] at hx
    exact hab v hv w hw hx

end ExactDiagnosis
