import ExactDiagnosis.Gluing

/-!
# Corollary 6.4 and the limit of Theorem 4.3

* `size_ge_all_pairs`: average over matchings with `L ≥ k` pairs instead of exactly `k`.
* `relative_error_two`: for `f ≥ 1` the relative error of Corollary 6.4 is at most `2 (k - 1) / n`.
* `exists_slope`: for fixed `d`, `f` the ratio `M(n, d, f) / (n - 1)` converges to its infimum.
-/

open Finset

namespace ExactDiagnosis

variable {n d f k : ℕ}

/-- If any `k` members of a family sum to at least `t`, then `k + j` members sum to at least
`t + j r` for `r = ⌈t / k⌉`. -/
lemma sum_ge_of_subsets {ι : Type*} [DecidableEq ι] {t : ℕ} (hk : 1 ≤ k) (w : ι → ℕ) :
    ∀ (j : ℕ) (s : Finset ι), s.card = k + j → (∀ u ⊆ s, u.card = k → t ≤ ∑ i ∈ u, w i) →
      t + j * ceilDiv t k ≤ ∑ i ∈ s, w i := by
  intro j
  induction j with
  | zero => intro s hs h; simpa using h s subset_rfl hs
  | succ j ih =>
    intro s hs h
    have hspec : ceilDiv t k * k ≤ t + k - 1 := (ceilDiv_spec hk).2
    obtain ⟨i, hi, hw⟩ : ∃ i ∈ s, ceilDiv t k ≤ w i := by
      by_contra hc
      push_neg at hc
      obtain ⟨u, hu, huk⟩ := exists_subset_card_eq (show k ≤ s.card by omega)
      have h1 := h u hu huk
      have h2 : ∑ i ∈ u, (w i + 1) ≤ ∑ _i ∈ u, ceilDiv t k :=
        Finset.sum_le_sum fun i hi => hc i (hu hi)
      rw [Finset.sum_add_distrib] at h2
      simp only [sum_const, smul_eq_mul, mul_one, huk] at h2
      rw [mul_comm] at h2
      omega
    have h3 := ih (s.erase i) (by rw [card_erase_of_mem hi]; omega)
      fun u hu huk => h u (hu.trans (erase_subset _ _)) huk
    rw [← Finset.add_sum_erase _ _ hi]
    have : (j + 1) * ceilDiv t k = j * ceilDiv t k + ceilDiv t k := by ring
    omega

/-- `L ≥ k` disjoint pairs have at least `t + (L - k) ⌈t / k⌉` results together. -/
theorem Exact.long_matching {L : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k) (hn : n = d + k) (hL : k ≤ L)
    {G : Comparisons n} (h : Exact d f G) {a b : Fin L → Fin n} (ha : Function.Injective a)
    (hb : Function.Injective b) (hab : ∀ p q, a p ≠ b q) :
    f + 1 + (L - k) * ceilDiv (f + 1) k ≤ ∑ p, G.count (a p) (b p) := by
  classical
  refine sum_ge_of_subsets hk _ (L - k) univ (by simp; omega) fun u _ hu => ?_
  have h1 := h.matching hd hn (a := fun p => a (u.orderEmbOfFin hu p))
    (b := fun p => b (u.orderEmbOfFin hu p))
    (ha.comp (u.orderEmbOfFin hu).injective) (hb.comp (u.orderEmbOfFin hu).injective)
    fun p q => hab _ _
  refine h1.trans (le_of_eq ?_)
  have h2 : u = univ.map (u.orderEmbOfFin hu).toEmbedding := by
    ext x
    have := u.range_orderEmbOfFin hu
    rw [Set.ext_iff] at this
    simpa using (this x).symm
  conv_rhs => rw [h2, sum_map]
  rfl

/-- Averaging over all sets of `L` disjoint pairs, `k ≤ L ≤ n / 2`:
`(t + (L - k) r) n (n - 1) ≤ 2 L size`. -/
theorem size_ge_all_pairs {L : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k) (hn : n = d + k) (hL : k ≤ L)
    (hLn : 2 * L ≤ n) {G : Comparisons n} (h : Exact d f G) :
    (f + 1 + (L - k) * ceilDiv (f + 1) k) * (n * (n - 1)) ≤ 2 * L * G.size := by
  classical
  set T := f + 1 + (L - k) * ceilDiv (f + 1) k with hT
  let a : Fin L → Fin n := fun p => ⟨2 * p, by omega⟩
  let b : Fin L → Fin n := fun p => ⟨2 * p + 1, by omega⟩
  have ha : Function.Injective a := fun p q h => by
    simp only [a, Fin.mk.injEq] at h; exact Fin.ext (by omega)
  have hb : Function.Injective b := fun p q h => by
    simp only [b, Fin.mk.injEq] at h; exact Fin.ext (by omega)
  have hab : ∀ p q, a p ≠ b q := fun p q h => by
    simp only [a, b, Fin.mk.injEq] at h; omega
  let o : Fin n := ⟨0, by omega⟩
  let e : Fin n := ⟨1, by omega⟩
  have hoe : o ≠ e := by simp [o, e]
  set C := ∑ σ : Equiv.Perm (Fin n), G.count (σ o) (σ e) with hC
  set P := Fintype.card (Equiv.Perm (Fin n)) with hP
  have hP0 : 0 < P := Fintype.card_pos
  have h1 : P * T ≤ L * C := by
    have h2 : ∑ _σ : Equiv.Perm (Fin n), T
        ≤ ∑ σ : Equiv.Perm (Fin n), ∑ p, G.count (σ (a p)) (σ (b p)) :=
      Finset.sum_le_sum fun σ _ => h.long_matching hd hk hn hL (a := fun p => σ (a p))
        (b := fun p => σ (b p)) (σ.injective.comp ha) (σ.injective.comp hb)
        fun p q hc => hab p q (σ.injective hc)
    rw [Finset.sum_comm, Finset.sum_congr rfl fun p _ => sum_perm_pair G (hab p p) hoe] at h2
    simpa using h2
  have h2 : n * (n - 1) * C = P * (2 * G.size) := by
    have h3 : ∀ σ : Equiv.Perm (Fin n), ∑ i, ∑ j, G.count (σ i) (σ j) = 2 * G.size := by
      intro σ
      rw [← two_mul_size]
      unfold E
      rw [← Equiv.sum_comp σ (fun i => ∑ j, G.count i j)]
      exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ (fun j => G.count (σ i) j)
    have h4 : ∑ i, ∑ j, ∑ σ : Equiv.Perm (Fin n), G.count (σ i) (σ j) = P * (2 * G.size) := by
      rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm,
        Finset.sum_congr rfl fun σ _ => h3 σ]
      simp [hP]
    rw [← h4]
    have h5 : ∀ i : Fin n, ∑ j, ∑ σ : Equiv.Perm (Fin n), G.count (σ i) (σ j) = (n - 1) * C := by
      intro i
      rw [← Finset.add_sum_erase _ _ (mem_univ i)]
      rw [Finset.sum_congr rfl fun j hj => sum_perm_pair G (ne_of_mem_erase hj).symm hoe]
      simp [G.diag, hC]
    rw [Finset.sum_congr rfl fun i _ => h5 i]
    simp [mul_assoc]
  have h3 : P * (T * (n * (n - 1))) ≤ P * (2 * L * G.size) := by
    calc P * (T * (n * (n - 1))) = n * (n - 1) * (P * T) := by ring
      _ ≤ n * (n - 1) * (L * C) := Nat.mul_le_mul_left _ h1
      _ = L * (n * (n - 1) * C) := by ring
      _ = P * (2 * L * G.size) := by rw [h2]; ring
  exact Nat.le_of_mul_le_mul_left h3 hP0

/-- `r (n - 1) (n - 2 k + 2) ≤ 2 size` for `f ≥ 1`. This proof does not cover `f = 0`:
the last step for odd `n` uses `2 t ≥ 3 r`. -/
theorem size_ge_near (hd : 2 ≤ d) (hf : 1 ≤ f) (hk : 1 ≤ k) (hkd : k ≤ d) (hn : n = d + k)
    {G : Comparisons n} (h : Exact d f G) :
    ceilDiv (f + 1) k * ((n - 1) * (n + 2 - 2 * k)) ≤ 2 * G.size := by
  obtain ⟨u, hu⟩ : ∃ u, n / 2 = k + u := ⟨n / 2 - k, by omega⟩
  have h1 := size_ge_all_pairs hd hk hn (L := n / 2) (by omega) (by omega) h
  have hs := (ceilDiv_spec (t := f + 1) hk).2
  have hs1 := (ceilDiv_spec (t := f + 1) hk).1
  set r := ceilDiv (f + 1) k with hr
  rw [hu, show k + u - k = u by omega] at h1
  have hrt : r ≤ f + 1 := by
    by_contra hc
    have : (f + 2) * k ≤ r * k := Nat.mul_le_mul_right _ (by omega)
    have h2 : f + 1 ≤ (f + 1) * k := Nat.le_mul_of_pos_right _ hk
    have h3 : (f + 2) * k = (f + 1) * k + k := by ring
    omega
  rcases Nat.even_or_odd' n with ⟨m, hm | hm⟩
  · have hm' : m = k + u := by omega
    subst hm'
    have h2 : 2 * (k + u) * (r * (2 * (k + u) - 1) * (u + 1)) ≤ 2 * (k + u) * G.size := by
      refine le_trans ?_ h1
      rw [hm]
      calc 2 * (k + u) * (r * (2 * (k + u) - 1) * (u + 1))
          = (r + u * r) * (2 * (k + u) * (2 * (k + u) - 1)) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    have h3 := Nat.le_of_mul_le_mul_left h2 (by omega)
    calc r * ((n - 1) * (n + 2 - 2 * k)) = 2 * (r * (2 * (k + u) - 1) * (u + 1)) := by
          rw [hm, show 2 * (k + u) + 2 - 2 * k = 2 * (u + 1) by omega]; ring
      _ ≤ _ := Nat.mul_le_mul_left 2 h3
  · have hm' : m = k + u := by omega
    subst hm'
    have h2 : 2 * (k + u) * ((f + 1 + u * r) * (2 * (k + u) + 1)) ≤ 2 * (k + u) * G.size := by
      refine le_trans (le_of_eq ?_) h1
      rw [hm, Nat.add_sub_cancel]; ring
    have h3 := Nat.le_of_mul_le_mul_left h2 (by omega)
    have h4 : r * (2 * (k + u) + k) ≤ (f + 1) * (2 * (k + u) + 1) := by
      rcases Nat.eq_or_lt_of_le hk with h5 | h5
      · subst h5; exact Nat.mul_le_mul_right _ hrt
      · have h6 : 3 * r ≤ 2 * (f + 1) := by
          rcases Nat.lt_or_ge r 2 with h7 | h7
          · omega
          · obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le h7
            have : 2 * (q + 1) ≤ k * (q + 1) := Nat.mul_le_mul_right _ h5
            have h8 : r * k = k * (q + 1) + k := by rw [hq]; ring
            omega
        nlinarith [Nat.mul_le_mul_right (2 * (k + u) + 1) h6, Nat.zero_le (r * u)]
    calc r * ((n - 1) * (n + 2 - 2 * k)) = 2 * (r * (k + u) * (2 * u + 3)) := by
          rw [hm, Nat.add_sub_cancel, show 2 * (k + u) + 1 + 2 - 2 * k = 2 * u + 3 by omega]; ring
      _ ≤ 2 * ((f + 1 + u * r) * (2 * (k + u) + 1)) := by
          refine Nat.mul_le_mul_left 2 ?_
          nlinarith [h4]
      _ ≤ _ := Nat.mul_le_mul_left 2 h3

/-- A cheapest exact graph exists for `d < n`. -/
lemma exists_cheapest (hd : 2 ≤ d) (hn : d < n) : ∃ G : Comparisons n, Exact d f G ∧ G.size = M n d f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hn
  obtain ⟨G, hG, -⟩ := construction (n := d + k + 1) (k := k + 1) (f := f) (s := 1) (r := f + 1)
    hd le_rfl (by omega) (by ring) (by omega)
  exact Nat.sInf_mem (s := {j | ∃ G : Comparisons (d + k + 1), Exact d f G ∧ G.size = j}) ⟨_, G, hG, rfl⟩

/-- **Corollary 6.4.** For `f ≥ 1` and `1 ≤ k ≤ d` the ratio of `M` to
`⌈t / k⌉ n (n - 1) / 2` differs from 1 by at most `2 (k - 1) / n`. -/
theorem relative_error_two (hd : 2 ≤ d) (hf : 1 ≤ f) (hk : 1 ≤ k) (hkd : k ≤ d) (hn : n = d + k) :
    |(M n d f : ℝ) / (ceilDiv (f + 1) k * (n * (n - 1) / 2)) - 1| ≤ 2 * (k - 1) / n := by
  obtain ⟨G, hG, he⟩ := exists_cheapest (n := n) (f := f) hd (by omega)
  have h1 := size_ge_near hd hf hk hkd hn hG
  rw [he] at h1
  have h2 := (near_boundary (f := f) hd hk hkd hn).2
  have h3 := (ceilDiv_spec (t := f + 1) hk).1
  set r := ceilDiv (f + 1) k with hr
  have hr1 : 1 ≤ r := by
    by_contra hc
    have : r = 0 := by omega
    rw [this] at h3; omega
  have c1 : ((n - 1 : ℕ) : ℝ) = n - 1 := by push_cast [show 1 ≤ n by omega]; ring
  have c2 : ((n - 2 : ℕ) : ℝ) = n - 2 := by push_cast [show 2 ≤ n by omega]; ring
  have c3 : ((n + 2 - 2 * k : ℕ) : ℝ) = n + 2 - 2 * k := by
    push_cast [show 2 * k ≤ n + 2 by omega]; ring
  have h1' : (r : ℝ) * ((n - 1) * (n + 2 - 2 * k)) ≤ 2 * M n d f := by
    rw [← c1, ← c3]; exact_mod_cast h1
  have h2' : 2 * (M n d f : ℝ) ≤ 2 * (f + 1) * (n - 1) + r * ((n - 1) * (n - 2)) := by
    rw [← c1, ← c2]; exact_mod_cast h2
  have h3' : (f + 1 : ℝ) ≤ r * k := by exact_mod_cast h3
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (0 : ℝ) < n - 1 := by linarith
  have hD : (0 : ℝ) < r * (n * (n - 1) / 2) := by positivity
  generalize (M n d f : ℝ) = m at *
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hD]
    have e : (-(2 * ((k : ℝ) - 1) / n) + 1) * (r * (n * (n - 1) / 2))
        = r * ((n - 1) * (n + 2 - 2 * k)) / 2 := by field_simp; ring
    rw [e]; linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hD]
    have e : (2 * ((k : ℝ) - 1) / n + 1) * (r * (n * (n - 1) / 2))
        = r * ((n + 2 * (k - 1)) * (n - 1)) / 2 := by field_simp; ring
    rw [e]
    have h4 : (f + 1 : ℝ) * (n - 1) ≤ r * k * (n - 1) := mul_le_mul_of_nonneg_right h3' hn1.le
    nlinarith

/-! ### The coefficient of `n` -/

/-- `q` copies of a cheapest graph on `m + 1` agents and `s` attached agents. -/
lemma M_le_copies (hd : 2 ≤ d) {m : ℕ} (hm : d ≤ m) {q : ℕ} (hq : 1 ≤ q) (s : ℕ) :
    M (q * m + s + 1) d f ≤ q * M (m + 1) d f + (f + 1) * s := by
  induction s with
  | zero =>
    obtain ⟨G, hG, he⟩ := exists_cheapest (n := m + 1) (f := f) hd (by omega)
    simpa [he] using M_glue_iterate hq hG
  | succ s ih =>
    have h1 : d ≤ q * m := hm.trans (Nat.le_mul_of_pos_left m hq)
    obtain ⟨G, hG, he⟩ := exists_cheapest (n := q * m + s + 1) (f := f) hd (by omega)
    obtain ⟨U, hU, hs⟩ := exists_attach hd (by omega) hG 1
    have h2 := M_le hU
    rw [hs, he] at h2
    calc M (q * m + (s + 1) + 1) d f = M (q * m + s + 1 + 1) d f := by
          rw [show q * m + (s + 1) + 1 = q * m + s + 1 + 1 by ring]
      _ ≤ _ := h2
      _ ≤ _ := by linarith

/-- **Theorem 4.3, existence of the limit.** For fixed `d ≥ 2` and `f` the ratio `M(n, d, f) / (n - 1)`
converges, and its limit is the infimum over all `n > d`. -/
theorem exists_slope (hd : 2 ≤ d) (f : ℕ) : ∃ c : ℝ,
    Filter.Tendsto (fun n : ℕ => (M n d f : ℝ) / (n - 1)) Filter.atTop (nhds c) ∧
    IsGLB {x : ℝ | ∃ n : ℕ, d < n ∧ x = (M n d f : ℝ) / (n - 1)} c := by
  set S := {x : ℝ | ∃ n : ℕ, d < n ∧ x = (M n d f : ℝ) / (n - 1)} with hS
  have hne : S.Nonempty := ⟨_, d + 1, by omega, rfl⟩
  have hbd : BddBelow S := ⟨0, by
    rintro x ⟨n, hn, rfl⟩
    have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    exact div_nonneg (Nat.cast_nonneg _) (by linarith)⟩
  have hglb := isGLB_csInf hne hbd
  refine ⟨sInf S, ?_, hglb⟩
  rw [← Filter.tendsto_add_atTop_iff_nat 1, tendsto_order]
  constructor
  · intro b hb
    filter_upwards [Filter.eventually_ge_atTop d] with n hn
    exact hb.trans_le (hglb.1 ⟨n + 1, by omega, rfl⟩)
  · intro b hb
    obtain ⟨x, ⟨m', hm', rfl⟩, hx⟩ := (csInf_lt_iff hbd hne).1 hb
    obtain ⟨m, rfl⟩ : ∃ m, m' = m + 1 := ⟨m' - 1, by omega⟩
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    rw [show ((m + 1 : ℕ) : ℝ) - 1 = m by push_cast; ring] at hx
    have hlim : Filter.Tendsto (fun n : ℕ => (M (m + 1) d f : ℝ) / m + ((f + 1) * m : ℝ) / n)
        Filter.atTop (nhds ((M (m + 1) d f : ℝ) / m + 0)) :=
      tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)
    rw [add_zero] at hlim
    filter_upwards [hlim.eventually_lt_const hx, Filter.eventually_ge_atTop m] with n h1 hn
    refine lt_of_le_of_lt ?_ h1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hq : 1 ≤ n / m := (Nat.one_le_div_iff (by omega)).2 hn
    have h2 := M_le_copies (f := f) hd (m := m) (by omega) hq (n % m)
    rw [show n / m * m + n % m = n from Nat.div_add_mod' n m] at h2
    have h3 : (M (n + 1) d f : ℝ) ≤ (n / m : ℕ) * M (m + 1) d f + (f + 1) * (n % m : ℕ) := by
      exact_mod_cast h2
    have h4 : ((n / m : ℕ) : ℝ) * m ≤ n := by exact_mod_cast Nat.div_mul_le_self n m
    have h5 : ((n % m : ℕ) : ℝ) ≤ m := by exact_mod_cast (Nat.mod_lt n (by omega)).le
    rw [show ((n + 1 : ℕ) : ℝ) - 1 = n by push_cast; ring, div_add_div _ _ hm0.ne' hn0.ne',
      div_le_div_iff₀ hn0 (by positivity)]
    have h6 : (0 : ℝ) ≤ M (m + 1) d f := Nat.cast_nonneg _
    have h7 : (0 : ℝ) ≤ f + 1 := by positivity
    have h8 : (M (n + 1) d f : ℝ) * m ≤ M (m + 1) d f * n + (f + 1) * m * m := by
      nlinarith [mul_le_mul_of_nonneg_right h3 hm0.le, mul_le_mul_of_nonneg_left h4 h6,
        mul_le_mul_of_nonneg_left h5 (mul_nonneg h7 hm0.le)]
    nlinarith [mul_le_mul_of_nonneg_right h8 hn0.le]

end ExactDiagnosis
