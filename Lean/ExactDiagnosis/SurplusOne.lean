import ExactDiagnosis.GeneralBounds

/-!
# Theorem 6.1: `M(d + 1, d, f) = (f + 1) d (d + 1) / 2`

With one agent more than labels every pair needs `f + 1` results, and that is enough. The
statements to read are `Exact.pair`, `isLeast_boundary`, `M_boundary`, `boundary_unique` and
`isLeast_boundary_protocol`; the definitions they use are in `OneLoss.lean` and `LocalCriterion.lean`.
-/

open Finset

namespace ExactDiagnosis

/-- A symmetric sum over ordered pairs of distinct agents, all at least `r`. -/
lemma size_ge_of_pairs {n r : ℕ} {G : Comparisons n} (W : Finset (Fin n))
    (h : ∀ i ∈ W, ∀ j ∈ W, i ≠ j → r ≤ G.count i j) :
    r * (W.card * (W.card - 1)) ≤ 2 * G.size := by
  rw [← two_mul_size]
  unfold E
  calc r * (W.card * (W.card - 1)) = ∑ i ∈ W, ∑ _j ∈ W.erase i, r := by
        rw [Finset.sum_congr rfl fun i hi => by
          rw [Finset.sum_const, card_erase_of_mem hi, smul_eq_mul], Finset.sum_const, smul_eq_mul]
        ring
    _ ≤ ∑ i ∈ W, ∑ j ∈ W.erase i, G.count i j :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
          h i hi j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm
    _ ≤ ∑ i ∈ W, ∑ j, G.count i j :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ ≤ ∑ i, ∑ j, G.count i j := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- **Necessity.** For `n = d + 1` every pair has at least `f + 1` results. -/
theorem Exact.pair {d f : ℕ} (hd : 2 ≤ d) {G : Comparisons (d + 1)} (h : Exact d f G)
    {a b : Fin (d + 1)} (hab : a ≠ b) : f + 1 ≤ G.count a b := by
  obtain ⟨u, hu⟩ : ∃ u, u ∉ ({a, b} : Finset (Fin (d + 1))) := by
    by_contra hcon
    push_neg at hcon
    have h2 := card_le_card (show (univ : Finset (Fin (d + 1))) ⊆ {a, b} from fun i _ => hcon i)
    have h3 := card_le_two (a := a) (b := b)
    simp at h2; omega
  simp only [mem_insert, mem_singleton, not_or] at hu
  have hc : (univ.image fun i => if i = b then a else i).card ≤ d := by
    have h1 : (univ.image fun i => if i = b then a else i) ⊆ univ.erase b := by
      intro i hi
      obtain ⟨j, -, rfl⟩ := mem_image.1 hi
      split_ifs <;> simp_all
    refine (card_le_card h1).trans ?_
    rw [card_erase_of_mem (mem_univ _)]; simp
  have h1 := h.equal_results hc ⟨a, u, by simp [hab, hu.2, Ne.symm hu.1]⟩
    (pairs [(G.count a b, a, b)]) (by
      intro i j hij
      have s1 := G.symm a b
      have s3 := G.diag i
      simp only [pairs, loss, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      by_cases hi : i = j
      · subst hi; omega
      · split_ifs at hij <;> simp_all)
  have := pairs_size [(G.count a b, a, b)]
  simp at this
  omega

/-- The graph of Theorem 6.1 has the required number of results. -/
lemma boundary_size (d f : ℕ) : (hub d (f + 1) (f + 1)).size = (f + 1) * (d * (d + 1) / 2) := by
  have h := hub_size d (f + 1) (f + 1)
  obtain ⟨k, hk⟩ := Nat.even_mul_succ_self d
  have hk : d * (d + 1) = 2 * k := by omega
  rw [hk, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  cases d with
  | zero =>
    have : k = 0 := by omega
    subst this; simp at h ⊢; omega
  | succ m =>
    rw [Nat.add_sub_cancel] at h
    nlinarith

lemma boundary_lower {d f : ℕ} (hd : 2 ≤ d) {G : Comparisons (d + 1)} (h : Exact d f G) :
    (f + 1) * (d * (d + 1) / 2) ≤ G.size := by
  have h1 := size_ge_of_pairs (univ : Finset (Fin (d + 1))) fun i _ j _ hij => h.pair hd hij
  obtain ⟨k, hk⟩ := Nat.even_mul_succ_self d
  have hk : d * (d + 1) = 2 * k := by omega
  rw [hk, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  rw [card_univ, Fintype.card_fin, Nat.add_sub_cancel, mul_comm (d + 1) d, hk] at h1
  nlinarith

/-- **Theorem 6.1.** For `n = d + 1` the least number of results is `(f + 1) d (d + 1) / 2`. -/
theorem isLeast_boundary {d f : ℕ} (hd : 2 ≤ d) :
    IsLeast {k | ∃ G : Comparisons (d + 1), Exact d f G ∧ G.size = k}
      ((f + 1) * (d * (d + 1) / 2)) := by
  refine ⟨⟨_, hub_exact hd le_rfl le_rfl ?_, boundary_size d f⟩, ?_⟩
  · rw [show d + 1 - d = 1 by omega, mul_one]
  · rintro _ ⟨G, hG, rfl⟩
    exact boundary_lower hd hG

theorem M_boundary {d f : ℕ} (hd : 2 ≤ d) : M (d + 1) d f = (f + 1) * (d * (d + 1) / 2) :=
  (isLeast_boundary hd).csInf_eq

/-- The optimum is unique: `f + 1` results for every pair. -/
theorem boundary_unique {d f : ℕ} (hd : 2 ≤ d) {G : Comparisons (d + 1)} (h : Exact d f G)
    (hs : G.size = (f + 1) * (d * (d + 1) / 2)) {i j : Fin (d + 1)} (hij : i ≠ j) :
    G.count i j = f + 1 := by
  have le : ∀ p ∈ (univ : Finset (Fin (d + 1) × Fin (d + 1))),
      (if p.1 < p.2 then f + 1 else 0) ≤ if p.1 < p.2 then G.count p.1 p.2 else 0 := by
    intro p _
    split_ifs with hp
    · exact h.pair hd hp.ne
    · exact le_rfl
  have e1 := size_eq_sum G
  have e2 := size_eq_sum (hub d (f + 1) (f + 1))
  rw [boundary_size, ← hs, e1] at e2
  have e3 : ∑ p : Fin (d + 1) × Fin (d + 1),
      (if p.1 < p.2 then (hub d (f + 1) (f + 1)).count p.1 p.2 else 0)
      = ∑ p : Fin (d + 1) × Fin (d + 1), if p.1 < p.2 then f + 1 else 0 := by
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with hp
    · simp [hub, hp.ne]
    · rfl
  rw [e3] at e2
  have key := (Finset.sum_eq_sum_iff_of_le le).1 e2.symm
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · have := key (i, j) (mem_univ _)
    simp only [hlt, if_true] at this
    exact this.symm
  · have := key (j, i) (mem_univ _)
    simp only [hlt, if_true] at this
    rw [G.symm]; exact this.symm

/-- **Theorem 6.1 for decision rules.** -/
theorem isLeast_boundary_protocol {d f : ℕ} (hd : 2 ≤ d) :
    IsLeast {k | ∃ G : Comparisons (d + 1), (equality d (by omega) G).Solvable f ∧
      Fintype.card G.Test = k} ((f + 1) * (d * (d + 1) / 2)) := by
  have := isLeast_boundary (f := f) hd
  simpa only [solvable_iff_exact hd (by omega : 2 ≤ d + 1), Comparisons.card_test] using this

end ExactDiagnosis
