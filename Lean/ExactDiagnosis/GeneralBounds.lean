import ExactDiagnosis.LinearBound

/-!
# Further bounds on the least number of results

Upper bound: agent `0` is compared `f + 1` times with everybody, `d` other agents are compared
`f + 1` times with each other, or `d + f` other agents once. Lower bounds: `3(f + 1)n / 4`, a
consequence of Theorem A.1, and `d(d + 1)/2 + (f + 1)(n - d - 1)/2` for `d ≥ f + 1`.
-/

open Finset

namespace ExactDiagnosis

/-! ### Upper bound -/

/-- `a` results of agent `0` with each of `N` agents and `b` results for each other pair. -/
def hub (N a b : ℕ) : Comparisons (N + 1) where
  count i j := if i = j then 0 else if i = 0 ∨ j = 0 then a else b
  symm i j := by simp only [eq_comm (a := i), or_comm]
  diag i := by simp

lemma hub_size (N a b : ℕ) : 2 * (hub N a b).size = 2 * a * N + b * (N * (N - 1)) := by
  have h := two_mul_size (hub N a b)
  unfold E at h
  have key : ∀ i j : Fin (N + 1), (hub N a b).count i j + b * (if i = 0 then 1 else 0)
      + b * (if j = 0 then 1 else 0) + b * (if i = j then 1 else 0)
      + 2 * a * (if i = 0 then if j = 0 then 1 else 0 else 0)
      = b + a * (if i = 0 then 1 else 0) + a * (if j = 0 then 1 else 0)
        + 2 * b * (if i = 0 then if j = 0 then 1 else 0 else 0) := by
    intro i j
    by_cases hi : i = 0
    · subst hi
      by_cases hj : j = 0
      · subst hj; simp [hub]; ring
      · simp [hub, hj, Ne.symm hj]; ring
    · by_cases hj : j = 0
      · subst hj; simp [hub, hi]; ring
      · by_cases hij : i = j
        · subst hij; simp [hub, hi]
        · simp [hub, hi, hj, hij]
  have hs := Finset.sum_congr (rfl : (univ : Finset (Fin (N + 1))) = univ) fun i _ =>
    Finset.sum_congr (rfl : (univ : Finset (Fin (N + 1))) = univ) fun j _ => key i j
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h] at hs
  simp at hs
  cases N with
  | zero => simp at hs ⊢; nlinarith
  | succ k =>
    simp only [Nat.add_sub_cancel]
    nlinarith

lemma hub_exact {N d f a b : ℕ} (hd : 2 ≤ d) (ha : f + 1 ≤ a) (hdN : d ≤ N)
    (hb : f + 1 ≤ b * (N + 1 - d)) : Exact d f (hub N a b) := by
  intro x hx L
  have hL := L.size_le
  have lost : ∀ i j, L.lost.count i j ≤ f := fun i j => (count_le_size _ i j).trans hL
  have ones : ∀ {i j}, x i = x j → L.lost.count i j < (hub N a b).count i j →
      1 ≤ onesAt (hub N a b) x L i := by
    intro i j hij hlt
    have := Finset.single_le_sum (f := fun j => if x i = x j then
      (hub N a b).count i j - L.lost.count i j else 0) (fun _ _ => Nat.zero_le _) (mem_univ j)
    simp only [hij, if_true] at this
    unfold onesAt
    simp only [hij]
    omega
  have zeros : ∀ {i j}, x i ≠ x j → (hub N a b).count i j ≤ zerosAt (hub N a b) x L i := by
    intro i j hij
    have := Finset.single_le_sum (f := fun j => if x i = x j then L.lost.count i j
      else (hub N a b).count i j) (fun _ _ => Nat.zero_le _) (mem_univ j)
    simpa only [hij, if_false] using this
  have c0 : ∀ v : Fin (N + 1), v ≠ 0 → (hub N a b).count 0 v = a := fun v hv => by
    simp [hub, Ne.symm hv]
  have c1 : ∀ v : Fin (N + 1), v ≠ 0 → (hub N a b).count v 0 = a := fun v hv => by
    rw [(hub N a b).symm]; exact c0 v hv
  by_cases h : ∃ u, u ≠ 0 ∧ x u = x 0
  · -- agent `0` is the witness
    obtain ⟨u, hu, hxu⟩ := h
    obtain ⟨z, hz⟩ : ∃ z, x 0 ≠ x z := by
      by_contra hc
      push_neg at hc
      obtain ⟨i, j, hij⟩ := hx
      exact hij ((hc i).symm.trans (hc j))
    have hz0 : z ≠ 0 := by rintro rfl; exact hz rfl
    refine ⟨0, ones hxu.symm ?_, ?_⟩
    · have := lost 0 u; rw [c0 u hu]; omega
    · have := zeros hz; rw [c0 z hz0] at this; omega
  push_neg at h
  -- some equal result between other agents survives
  obtain ⟨v, w, hv, hxvw, hlt⟩ : ∃ v w, v ≠ 0 ∧ x v = x w ∧
      L.lost.count v w < (hub N a b).count v w := by
    by_contra hc
    push_neg at hc
    let R : Finset (Fin (N + 1)) := univ.filter fun j => j ≠ 0 ∧ ∃ i, i ≠ 0 ∧ i < j ∧ x i = x j
    let T : Finset (Fin (N + 1)) :=
      univ.filter fun j => j ≠ 0 ∧ ¬ ∃ i, i ≠ 0 ∧ i < j ∧ x i = x j
    have hRT : R.card + T.card = N := by
      have h1 := Finset.filter_card_add_filter_neg_card_eq_card
        (s := (univ : Finset (Fin (N + 1))).erase 0)
        (fun j => ∃ i, i ≠ 0 ∧ i < j ∧ x i = x j)
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.add_sub_cancel] at h1
      refine Eq.trans ?_ h1
      congr 2 <;> · ext j; simp [R, T]
    have hT : T.card ≤ d - 1 := by
      have h1 : (T.image x).card = T.card := by
        refine Finset.card_image_of_injOn fun i hi j hj hij => ?_
        simp only [T, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hi hj
        rcases lt_trichotomy i j with h' | h' | h'
        · exact absurd ⟨i, hi.1, h', hij⟩ hj.2
        · exact h'
        · exact absurd ⟨j, hj.1, h', hij.symm⟩ hi.2
      have h2 : T.image x ⊆ univ.erase (x 0) := by
        intro c hc'
        obtain ⟨j, hj, rfl⟩ := mem_image.1 hc'
        exact mem_erase.2 ⟨h j (mem_filter.1 hj).2.1, mem_univ _⟩
      have h3 := card_le_card h2
      rw [h1, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h3
      exact h3
    have hRL : b * R.card ≤ L.lost.size := by
      have h1 : L.lost.size = ∑ j, ∑ i, if i < j then L.lost.count i j else 0 := Finset.sum_comm
      rw [h1, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      refine le_trans (Finset.sum_le_sum fun j hj => ?_)
        (Finset.sum_le_sum_of_subset (Finset.subset_univ R))
      obtain ⟨-, hj0, i, hi0, hij, hxij⟩ := mem_filter.1 hj
      have h2 := hc i j hi0 hxij
      have h3 : (hub N a b).count i j = b := by simp [hub, hij.ne, hi0, hj0]
      rw [h3] at h2
      have h4 := Finset.single_le_sum (f := fun i => if i < j then L.lost.count i j else 0)
        (fun _ _ => Nat.zero_le _) (mem_univ i)
      simp only [hij, if_true] at h4
      exact h2.trans h4
    have := Nat.mul_le_mul_left b (show N + 1 - d ≤ R.card by omega)
    omega
  refine ⟨v, ones hxvw hlt, ?_⟩
  have := zeros (h v hv)
  rw [c1 v hv] at this
  omega

/-- **Upper bound.** -/
theorem M_le_hub {n d f : ℕ} (hd : 2 ≤ d) (hn : d + f + 1 ≤ n) :
    M n d f ≤ (f + 1) * (n - 1)
      + min ((f + 1) * (d * (d - 1) / 2)) ((d + f) * (d + f - 1) / 2) := by
  have half : ∀ N, ∃ k, N * (N - 1) = 2 * k := by
    intro N
    cases N with
    | zero => exact ⟨0, rfl⟩
    | succ k =>
      obtain ⟨j, hj⟩ := Nat.even_mul_succ_self k
      exact ⟨j, by rw [Nat.add_sub_cancel]; linarith⟩
  have build : ∀ N b, d ≤ N → N + 1 ≤ n → f + 1 ≤ b * (N + 1 - d) →
      M n d f ≤ (f + 1) * (n - 1) + b * (N * (N - 1) / 2) := by
    intro N b h1 h2 h3
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h2
    obtain ⟨G, hG, hs⟩ := exists_attach hd (by omega) (hub_exact hd le_rfl h1 h3) k
    refine (M_le hG).trans ?_
    obtain ⟨j, hj⟩ := half N
    have h4 := hub_size N (f + 1) b
    rw [hj] at h4
    rw [hs, hj, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2),
      show N + 1 + k - 1 = N + k by omega]
    nlinarith
  rw [← Nat.add_min_add_left]
  refine le_min ?_ ?_
  · exact build d (f + 1) le_rfl (by omega) (by
      rw [show d + 1 - d = 1 by omega]; omega)
  · have := build (d + f) 1 (by omega) hn (by omega)
    rwa [one_mul] at this

/-! ### Lower bounds -/

/-- **Linear lower bound**, for `n ≥ 4`. -/
theorem size_ge_three_quarters {n d f : ℕ} (hd : 2 ≤ d) (hn : 4 ≤ n) {G : Comparisons n}
    (h : Exact d f G) : 3 * (f + 1) * n ≤ 4 * G.size := by
  rcases size_ge_linear hd (by omega) h with h | h
  · nlinarith [Nat.zero_le (f * n)]
  · nlinarith [Nat.mul_le_mul_left f hn]

/-- `S` can be coloured with `d` colours so that compared agents differ. -/
def Colorable {n : ℕ} (G : Comparisons n) (d : ℕ) (S : Finset (Fin n)) : Prop :=
  ∃ x : Fin n → Fin d, ∀ i ∈ S, ∀ j ∈ S, x i = x j → G.count i j = 0

lemma Exact.not_colorable {n d f : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) {G : Comparisons n}
    (h : Exact d f G) : ¬ Colorable G d univ := by
  rintro ⟨x, hx⟩
  by_cases hc : ∃ i j, x i ≠ x j
  · let L : Loss G f :=
      { lost := ⟨fun _ _ => 0, fun _ _ => rfl, fun _ => rfl⟩
        le := fun _ _ => Nat.zero_le _
        size_le := by simp [Comparisons.size] }
    obtain ⟨v, h1, -⟩ := h x hc L
    have : onesAt G x L v = 0 := Finset.sum_eq_zero fun w _ => by
      split_ifs with hw
      · simp [hx v (mem_univ _) w (mem_univ _) hw]
      · rfl
    omega
  · push_neg at hc
    obtain ⟨w, -, hw⟩ := h.support hd hn ⟨0, by omega⟩
    rw [hx _ (mem_univ _) _ (mem_univ _) (hc _ _)] at hw
    omega

/-- **Quadratic lower bound:** `size ≥ d(d + 1)/2 + (f + 1)(n - d - 1)/2`. -/
theorem size_ge_quadratic {n d f : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) (hf : f + 1 ≤ d)
    {G : Comparisons n} (h : Exact d f G) :
    d + 1 ≤ n ∧ d * (d + 1) + (f + 1) * (n - d - 1) ≤ 2 * G.size := by
  classical
  -- a smallest set that cannot be coloured
  obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image
    ((univ : Finset (Fin n)).powerset.filter fun S => ¬ Colorable G d S) Finset.card
    ⟨univ, by simpa using h.not_colorable hd hn⟩
  have hS := (mem_filter.1 hS).2
  have hnb : ∀ v ∈ S, d ≤ ((S.erase v).filter fun w => G.count v w ≠ 0).card := by
    intro v hv
    have hcol : Colorable G d (S.erase v) := by
      by_contra hc
      have h1 := hmin (S.erase v) (by simpa using hc)
      have := card_erase_lt_of_mem hv
      omega
    obtain ⟨x, hx⟩ := hcol
    have hsurj : (univ : Finset (Fin d)) ⊆
        ((S.erase v).filter fun w => G.count v w ≠ 0).image x := by
      intro c _
      by_contra hc
      refine hS ⟨fun i => if i = v then c else x i, fun i hi j hj hij => ?_⟩
      have free : ∀ w ∈ S, w ≠ v → c = x w → G.count v w = 0 := by
        intro w hw hwv hcw
        by_contra h0
        exact hc (mem_image.2 ⟨w, mem_filter.2 ⟨mem_erase.2 ⟨hwv, hw⟩, h0⟩, hcw.symm⟩)
      by_cases hiv : i = v <;> by_cases hjv : j = v
      · subst hiv; subst hjv; exact G.diag _
      · subst hiv; exact free j hj hjv (by simpa [hjv] using hij)
      · subst hjv; rw [G.symm]; exact free i hi hiv (by simpa [hiv] using hij.symm)
      · exact hx i (mem_erase.2 ⟨hiv, hi⟩) j (mem_erase.2 ⟨hjv, hj⟩) (by
          simpa [hiv, hjv] using hij)
    have := (card_le_card hsurj).trans card_image_le
    simpa using this
  have hSne : S.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    exact hS ⟨fun _ => ⟨0, by omega⟩, by simp [hne]⟩
  have hcard : d + 1 ≤ S.card := by
    obtain ⟨v, hv⟩ := hSne
    have h1 := (hnb v hv).trans (card_filter_le _ _)
    rw [card_erase_of_mem hv] at h1
    have := card_pos.2 ⟨v, hv⟩
    omega
  have hSn : S.card ≤ n := by simpa using card_le_univ S
  have hdegS : ∀ v ∈ S, d ≤ ∑ w, G.count v w := by
    intro v hv
    refine (hnb v hv).trans ?_
    rw [Finset.card_eq_sum_ones]
    refine le_trans (Finset.sum_le_sum fun w hw => ?_)
      (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
    exact Nat.one_le_iff_ne_zero.2 (mem_filter.1 hw).2
  have hdeg : ∀ v, f + 1 ≤ ∑ w, G.count v w := by
    intro v
    obtain ⟨w, -, hw⟩ := h.support hd hn v
    exact hw.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ w))
  have hsum : d * S.card + (f + 1) * (n - S.card) ≤ 2 * G.size := by
    have h1 := two_mul_size G
    unfold E at h1
    rw [← h1, ← Finset.sum_add_sum_compl S]
    have h2 : S.card * d ≤ ∑ v ∈ S, ∑ w, G.count v w := by
      rw [← smul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hdegS
    have h3 : Sᶜ.card * (f + 1) ≤ ∑ v ∈ Sᶜ, ∑ w, G.count v w := by
      rw [← smul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum fun v _ => hdeg v
    rw [card_compl, Fintype.card_fin] at h3
    linarith
  refine ⟨by omega, le_trans ?_ hsum⟩
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hcard
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hSn
  have e1 : n - d - 1 = j + k := by omega
  have e2 : n - S.card = k := by omega
  rw [e1, e2, hj]
  nlinarith [Nat.mul_le_mul_right j hf]

end ExactDiagnosis
