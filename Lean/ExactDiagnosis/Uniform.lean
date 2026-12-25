import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.SpecificLimits.Basic
import ExactDiagnosis.SurplusOne

/-!
# Theorem 6.3 and Corollary 6.4: bounds for every `n > d`

`n = d + k` agents, `t = f + 1`. With `kB = k t n + k d² + t d²` the least number of results
satisfies `kB ≤ 6 k M` and `k M ≤ 3 kB` (`bounds_all`). For `k ≤ d` and `r = ⌈t / k⌉` it is
`r n (n - 1) / 2` up to the relative error `4 (k - 1) / n` (`relative_error`), whatever `f` is.
No division of natural numbers occurs in the lower bounds.
-/

open Finset

namespace ExactDiagnosis

variable {n d f k : ℕ}

/-! ### Three lower bounds -/

/-- Exactness for `f` losses implies exactness for fewer losses. -/
lemma Exact.mono {f' : ℕ} (hf : f' ≤ f) {G : Comparisons n} (h : Exact d f G) : Exact d f' G := by
  intro x hx L
  obtain ⟨i, h1, h2⟩ := h x hx ⟨L.lost, L.le, L.size_le.trans hf⟩
  exact ⟨i, h1, le_trans (by omega) h2⟩

/-- Degrees: `t n ≤ 2 size`. -/
lemma size_ge_degree (hd : 2 ≤ d) (hn : 2 ≤ n) {G : Comparisons n} (h : Exact d f G) :
    (f + 1) * n ≤ 2 * G.size := by
  rw [← two_mul_size]
  unfold E
  calc (f + 1) * n = ∑ _v : Fin n, (f + 1) := by simp [mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun v _ => by
      obtain ⟨w, -, hw⟩ := h.support hd hn v
      exact hw.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ w))

/-- Number of different pairs: `d (d + 1) ≤ 2 size`, without a condition on `f`. -/
lemma size_ge_colour (hd : 2 ≤ d) (hn : 2 ≤ n) {G : Comparisons n} (h : Exact d f G) :
    d * (d + 1) ≤ 2 * G.size := by
  have := (size_ge_quadratic hd hn (by omega) (h.mono (Nat.zero_le f))).2
  omega

/-- `k` disjoint pairs `a p, b p` have at least `f + 1` results together, if `n = d + k`. -/
theorem Exact.matching (hd : 2 ≤ d) (hn : n = d + k) {G : Comparisons n} (h : Exact d f G)
    {a b : Fin k → Fin n} (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : ∀ p q, a p ≠ b q) : f + 1 ≤ ∑ p, G.count (a p) (b p) := by
  classical
  let g : Fin n → Fin n := fun v => if h : ∃ p, b p = v then a h.choose else v
  have gb : ∀ p, g (b p) = a p := by
    intro p
    have he : ∃ q, b q = b p := ⟨p, rfl⟩
    simp only [g, dif_pos he]
    rw [hb he.choose_spec]
  have go : ∀ v, (¬ ∃ p, b p = v) → g v = v := fun v hv => by simp only [g, dif_neg hv]
  have hcard : (univ \ univ.image b).card = d := by
    rw [card_sdiff_of_subset (Finset.subset_univ _), card_image_of_injective _ hb]
    simp; omega
  have hc : (univ.image g).card ≤ d := by
    rw [← hcard]
    refine card_le_card fun v hv => ?_
    obtain ⟨w, -, rfl⟩ := mem_image.1 hv
    simp only [mem_sdiff, mem_univ, true_and, mem_image, not_exists]
    by_cases hw : ∃ p, b p = w
    · obtain ⟨p, rfl⟩ := hw
      rw [gb]; exact fun q hq => hab p q hq.symm
    · rw [go w hw]; exact fun q hq => hw ⟨q, hq⟩
  obtain ⟨u, hu, w, hw, huw⟩ := one_lt_card.1 (show 1 < (univ \ univ.image b).card by omega)
  have fixed : ∀ v ∈ univ \ univ.image b, g v = v := fun v hv => go v (by simpa using hv)
  have h1 := h.equal_results hc ⟨u, w, by rwa [fixed u hu, fixed w hw]⟩
    (pairs (List.ofFn fun p => (G.count (a p) (b p), a p, b p))) (by
      have one : ∀ p, G.count (a p) (b p)
          ≤ (pairs (List.ofFn fun p => (G.count (a p) (b p), a p, b p))).count (a p) (b p) := by
        intro p
        simp only [pairs, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ p))
        simp [loss, hab p p]
      intro i j hij
      by_cases hi : ∃ p, b p = i <;> by_cases hj : ∃ p, b p = j
      · obtain ⟨p, rfl⟩ := hi; obtain ⟨q, rfl⟩ := hj
        rw [gb, gb] at hij
        rw [ha hij, G.diag]; exact Nat.zero_le _
      · obtain ⟨p, rfl⟩ := hi
        rw [gb, go j hj] at hij
        subst hij
        rw [G.symm, Comparisons.symm (pairs _)]; exact one p
      · obtain ⟨p, rfl⟩ := hj
        rw [gb, go i hi] at hij
        subst hij
        exact one p
      · rw [go i hi, go j hj] at hij
        rw [hij, G.diag]; exact Nat.zero_le _)
  refine h1.trans ((pairs_size _).trans ?_)
  simp [List.map_ofFn, List.sum_ofFn]

/-- The sum over all permutations does not depend on the pair of positions. -/
lemma sum_perm_pair (G : Comparisons n) {a b a' b' : Fin n} (h : a ≠ b) (h' : a' ≠ b') :
    ∑ σ : Equiv.Perm (Fin n), G.count (σ a) (σ b)
      = ∑ σ : Equiv.Perm (Fin n), G.count (σ a') (σ b') := by
  obtain ⟨τ, h1, h2⟩ : ∃ τ : Equiv.Perm (Fin n), τ a' = a ∧ τ b' = b := by
    refine ⟨(Equiv.swap (Equiv.swap a' a b') b) * Equiv.swap a' a, ?_, ?_⟩
    · have h3 : Equiv.swap a' a b' ≠ a := by
        intro hc
        have := (Equiv.swap a' a).injective (hc.trans (Equiv.swap_apply_left a' a).symm)
        exact h' this.symm
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      exact Equiv.swap_apply_of_ne_of_ne h3.symm h
    · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  rw [← Equiv.sum_comp (Equiv.mulRight τ) fun σ => G.count (σ a') (σ b')]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp [Equiv.Perm.mul_apply, h1, h2]

/-- Averaging over all sets of `k` disjoint pairs: `t n (n - 1) ≤ 2 k size` for `k ≤ d`. -/
theorem size_ge_matching (hd : 2 ≤ d) (hkd : k ≤ d) (hn : n = d + k)
    {G : Comparisons n} (h : Exact d f G) : (f + 1) * (n * (n - 1)) ≤ 2 * k * G.size := by
  classical
  let a : Fin k → Fin n := fun p => ⟨2 * p, by omega⟩
  let b : Fin k → Fin n := fun p => ⟨2 * p + 1, by omega⟩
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
  -- every permutation moves the `k` pairs to `k` disjoint pairs
  have h1 : P * (f + 1) ≤ k * C := by
    have h2 : ∑ _σ : Equiv.Perm (Fin n), (f + 1)
        ≤ ∑ σ : Equiv.Perm (Fin n), ∑ p, G.count (σ (a p)) (σ (b p)) :=
      Finset.sum_le_sum fun σ _ => h.matching hd hn (a := fun p => σ (a p)) (b := fun p => σ (b p))
        (σ.injective.comp ha) (σ.injective.comp hb) fun p q hc => hab p q (σ.injective hc)
    rw [Finset.sum_comm, Finset.sum_congr rfl fun p _ => sum_perm_pair G (hab p p) hoe] at h2
    simpa using h2
  -- all ordered pairs together give every result twice for every permutation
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
  have h3 : P * ((f + 1) * (n * (n - 1))) ≤ P * (2 * k * G.size) := by
    calc P * ((f + 1) * (n * (n - 1))) = n * (n - 1) * (P * (f + 1)) := by ring
      _ ≤ n * (n - 1) * (k * C) := Nat.mul_le_mul_left _ h1
      _ = k * (n * (n - 1) * C) := by ring
      _ = P * (2 * k * G.size) := by rw [h2]; ring
  exact Nat.le_of_mul_le_mul_left h3 hP0

/-- **Theorem 6.3, lower bound:** `k B ≤ 6 k size`. -/
theorem lower_all (hd : 2 ≤ d) (hk : 1 ≤ k) (hn : n = d + k) {G : Comparisons n}
    (h : Exact d f G) :
    k * (f + 1) * n + k * d ^ 2 + (f + 1) * d ^ 2 ≤ 6 * k * G.size := by
  have h1 := Nat.mul_le_mul_left k (size_ge_degree hd (by omega) h)
  have h2 := Nat.mul_le_mul_left k (size_ge_colour hd (by omega) h)
  have h3 : (f + 1) * d ^ 2 ≤ 2 * k * G.size := by
    rcases le_total k d with hkd | hkd
    · refine le_trans (Nat.mul_le_mul_left _ ?_) (size_ge_matching hd hkd hn h)
      rw [pow_two]
      exact Nat.mul_le_mul (by omega) (by omega)
    · calc (f + 1) * d ^ 2 = (f + 1) * d * d := by ring
        _ ≤ (f + 1) * d * k := Nat.mul_le_mul_left _ hkd
        _ ≤ (f + 1) * n * k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
        _ = k * ((f + 1) * n) := by ring
        _ ≤ _ := by linarith
  nlinarith

/-! ### Upper bound -/

/-- A centre, a clique of `N ≥ d` other agents with `b` results per pair, and attached agents. -/
lemma M_le_clique {N b : ℕ} (hd : 2 ≤ d) (h1 : d ≤ N) (h2 : N + 1 ≤ n)
    (h3 : f + 1 ≤ b * (N + 1 - d)) :
    ∃ G : Comparisons n, Exact d f G ∧ G.size = (f + 1) * (n - 1) + b * (N * (N - 1) / 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h2
  obtain ⟨G, hG, hs⟩ := exists_attach hd (by omega) (hub_exact hd le_rfl h1 h3) m
  refine ⟨G, hG, ?_⟩
  obtain ⟨j, hj⟩ : ∃ j, N * (N - 1) = 2 * j := by
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    obtain ⟨j, hj⟩ := Nat.even_mul_succ_self N'
    exact ⟨j, by rw [Nat.add_sub_cancel]; linarith⟩
  have h4 := hub_size N (f + 1) b
  rw [hj] at h4
  rw [hs, hj, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2),
    show N + 1 + m - 1 = N + m by omega]
  nlinarith

/-- **Theorem 6.3, construction:** any `s ≤ k` and `r` with `t ≤ r s` give an exact graph. -/
theorem construction {s r : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s) (hsk : s ≤ k) (hn : n = d + k)
    (hrs : f + 1 ≤ r * s) : ∃ G : Comparisons n, Exact d f G ∧
      G.size = (f + 1) * (n - 1) + r * ((d + s - 1) * (d + s - 2) / 2) := by
  have := M_le_clique (n := n) (f := f) (N := d + s - 1) (b := r) hd (by omega) (by omega)
    (by rwa [show d + s - 1 + 1 - d = s by omega])
  rwa [show d + s - 1 - 1 = d + s - 2 by omega] at this

/-- `⌈t / s⌉`. -/
def ceilDiv (t s : ℕ) : ℕ := (t + s - 1) / s

lemma ceilDiv_spec {t s : ℕ} (hs : 1 ≤ s) : t ≤ ceilDiv t s * s ∧ ceilDiv t s * s ≤ t + s - 1 := by
  have h1 := Nat.div_add_mod (t + s - 1) s
  have h2 := Nat.mod_lt (t + s - 1) hs
  have h3 : s * ((t + s - 1) / s) = ceilDiv t s * s := mul_comm _ _
  omega

/-- **Theorem 6.3, upper bound**, with `s = min k t` and `r = ⌈t / s⌉`. -/
theorem M_le_all (hd : 2 ≤ d) (hk : 1 ≤ k) (hn : n = d + k) :
    M n d f ≤ (f + 1) * (n - 1) + ceilDiv (f + 1) (min k (f + 1)) *
      ((d + min k (f + 1) - 1) * (d + min k (f + 1) - 2) / 2) := by
  have hs : 1 ≤ min k (f + 1) := le_min hk (by omega)
  obtain ⟨G, hG, h⟩ := construction (f := f) hd hs (min_le_left _ _) hn (ceilDiv_spec hs).1
  exact h ▸ M_le hG

/-- **Theorem 6.3.** `B / 6 ≤ M ≤ 3 B`, multiplied by `k`. -/
theorem bounds_all (hd : 2 ≤ d) (hk : 1 ≤ k) (hn : n = d + k) :
    k * (f + 1) * n + k * d ^ 2 + (f + 1) * d ^ 2 ≤ 6 * k * M n d f ∧
    k * M n d f ≤ 3 * (k * (f + 1) * n + k * d ^ 2 + (f + 1) * d ^ 2) := by
  have hs : 1 ≤ min k (f + 1) := le_min hk (by omega)
  constructor
  · obtain ⟨G, hG, -⟩ := construction (f := f) hd hs (min_le_left _ _) hn (ceilDiv_spec hs).1
    obtain ⟨G₀, h₀, he⟩ := Nat.sInf_mem
      (s := {j | ∃ G : Comparisons n, Exact d f G ∧ G.size = j}) ⟨_, G, hG, rfl⟩
    have := lower_all hd hk hn h₀
    rw [he] at this
    exact this
  · refine (Nat.mul_le_mul_left k (M_le_all hd hk hn)).trans ?_
    set s := min k (f + 1) with hsdef
    set r := ceilDiv (f + 1) s with hr
    have h1 : r * s ≤ 2 * (f + 1) := by
      have : r * s ≤ f + 1 + s - 1 := (ceilDiv_spec hs).2
      have : s ≤ f + 1 := min_le_right _ _
      omega
    have hsn : s ≤ n := (min_le_left _ _).trans (by omega)
    set Q := (d + s - 1) * (d + s - 2) / 2 with hQ
    have h2 : Q ≤ d ^ 2 + s ^ 2 := by
      have h3 : 2 * Q ≤ (d + s - 1) * (d + s - 2) := Nat.mul_div_le _ 2
      have h4 : (d + s - 1) * (d + s - 2) ≤ (d + s) * (d + s) :=
        Nat.mul_le_mul (by omega) (by omega)
      nlinarith [sq_nonneg ((d : ℤ) - s), two_mul_le_add_sq d s]
    have h5 : k * r * d ^ 2 ≤ 2 * (f + 1) * d ^ 2 + k * d ^ 2 := by
      rcases le_total k (f + 1) with hkt | hkt
      · have : s = k := min_eq_left hkt
        have : k * r ≤ 2 * (f + 1) := by rw [mul_comm, ← this]; exact h1
        exact (Nat.mul_le_mul_right _ this).trans (Nat.le_add_right _ _)
      · have hst : s = f + 1 := min_eq_right hkt
        have : r = 1 := by
          rw [hr, hst, ceilDiv]
          exact Nat.div_eq_of_lt_le (by omega) (by omega)
        rw [this, mul_one]; exact Nat.le_add_left _ _
    have h6 : k * r * s ^ 2 ≤ 2 * (k * (f + 1) * n) := by
      calc k * r * s ^ 2 = k * s * (r * s) := by ring
        _ ≤ k * n * (2 * (f + 1)) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hsn) h1
        _ = _ := by ring
    have h7 : k * r * Q ≤ k * r * (d ^ 2 + s ^ 2) := Nat.mul_le_mul_left _ h2
    have h8 : k * ((f + 1) * (n - 1)) ≤ k * (f + 1) * n := by
      rw [← mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
    nlinarith

/-! ### Corollary 6.4 (first form, constant 4) -/

/-- `j` disjoint pairs with fewer than `r` results each. -/
def LightMatching (G : Comparisons n) (r j : ℕ) : Prop :=
  ∃ a b : Fin j → Fin n, Function.Injective a ∧ Function.Injective b ∧ (∀ p q, a p ≠ b q) ∧
    ∀ p, G.count (a p) (b p) < r

/-- At most `2 (k - 1)` agents meet every pair with fewer than `r` results. -/
lemma exists_cover {G : Comparisons n} {r : ℕ} (hk : 1 ≤ k) (h : ¬ LightMatching G r k) :
    ∃ W : Finset (Fin n), n ≤ W.card + 2 * (k - 1) ∧
      ∀ i ∈ W, ∀ j ∈ W, i ≠ j → r ≤ G.count i j := by
  classical
  have h0 : LightMatching G r 0 :=
    ⟨Fin.elim0, Fin.elim0, fun p => p.elim0, fun p => p.elim0, fun p => p.elim0, fun p => p.elim0⟩
  -- a largest matching of light pairs
  have hex : ∃ j, ¬ LightMatching G r (j + 1) := ⟨k - 1, by rwa [show k - 1 + 1 = k by omega]⟩
  set j := Nat.find hex with hj
  have hjk : j ≤ k - 1 := Nat.find_min' hex (by rwa [show k - 1 + 1 = k by omega])
  have hmax : ¬ LightMatching G r (j + 1) := Nat.find_spec hex
  have hm : LightMatching G r j := by
    rcases Nat.eq_zero_or_pos j with h1 | h1
    · rw [h1]; exact h0
    · have := Nat.find_min hex (show j - 1 < Nat.find hex by omega)
      rw [not_not, show j - 1 + 1 = j by omega] at this
      exact this
  obtain ⟨a, b, ha, hb, hab, hl⟩ := hm
  refine ⟨univ \ (univ.image a ∪ univ.image b), ?_, ?_⟩
  · have h1 : (univ.image a ∪ univ.image b).card ≤ 2 * j := by
      refine (card_union_le _ _).trans ?_
      have h2 := card_image_le (s := (univ : Finset (Fin j))) (f := a)
      have h3 := card_image_le (s := (univ : Finset (Fin j))) (f := b)
      simp at h2 h3; omega
    have h2 := card_sdiff_of_subset (Finset.subset_univ (univ.image a ∪ univ.image b))
    have h3 := card_le_univ (univ.image a ∪ univ.image b)
    rw [card_univ, Fintype.card_fin] at h2
    rw [Fintype.card_fin] at h3
    omega
  · intro u hu v hv huv
    by_contra hc
    simp only [mem_sdiff, mem_univ, true_and, mem_union, mem_image, not_or, not_exists] at hu hv
    refine hmax ⟨Fin.cons u a, Fin.cons v b, ?_, ?_, ?_, ?_⟩
    · exact Fin.cons_injective_iff.2 ⟨fun ⟨p, hp⟩ => hu.1 p hp, ha⟩
    · exact Fin.cons_injective_iff.2 ⟨fun ⟨p, hp⟩ => hv.2 p hp, hb⟩
    · intro p q
      refine Fin.cases ?_ (fun p => ?_) p <;> refine Fin.cases ?_ (fun q => ?_) q
      · simpa using huv
      · simpa using fun h => hu.2 q h.symm
      · simpa using hv.1 p
      · simpa using hab p q
    · intro p
      refine Fin.cases ?_ (fun p => ?_) p
      · simpa using hc
      · simpa using hl p

/-- **Corollary 6.4, lower bound:** `r C(n - 2k + 2, 2) ≤ size` for `r = ⌈t / k⌉`. -/
theorem size_ge_cover (hd : 2 ≤ d) (hk : 1 ≤ k) (hkd : k ≤ d) (hn : n = d + k)
    {G : Comparisons n} (h : Exact d f G) :
    ceilDiv (f + 1) k * ((n - 2 * k + 2) * (n - 2 * k + 1)) ≤ 2 * G.size := by
  set r := ceilDiv (f + 1) k with hr
  have hspec : r * k ≤ f + 1 + k - 1 := (ceilDiv_spec hk).2
  have hno : ¬ LightMatching G r k := by
    rintro ⟨a, b, ha, hb, hab, hl⟩
    have h1 := h.matching hd hn ha hb hab
    have h2 : ∑ p, (G.count (a p) (b p) + 1) ≤ ∑ _p : Fin k, r :=
      Finset.sum_le_sum fun p _ => hl p
    rw [Finset.sum_add_distrib] at h2
    simp at h2
    rw [mul_comm] at h2
    omega
  obtain ⟨W, hW, hh⟩ := exists_cover hk hno
  refine le_trans (Nat.mul_le_mul_left r ?_) (size_ge_of_pairs W hh)
  exact Nat.mul_le_mul (by omega) (by omega)

/-- **Corollary 6.4, finite form:** both bounds, for every `f`. -/
theorem near_boundary (hd : 2 ≤ d) (hk : 1 ≤ k) (hkd : k ≤ d) (hn : n = d + k) :
    ceilDiv (f + 1) k * ((n - 2 * k + 2) * (n - 2 * k + 1)) ≤ 2 * M n d f ∧
    2 * M n d f ≤ 2 * (f + 1) * (n - 1) + ceilDiv (f + 1) k * ((n - 1) * (n - 2)) := by
  obtain ⟨G, hG, hs⟩ := construction (f := f) hd hk le_rfl hn (ceilDiv_spec (t := f + 1) hk).1
  constructor
  · obtain ⟨G₀, h₀, he⟩ := Nat.sInf_mem
      (s := {j | ∃ G : Comparisons n, Exact d f G ∧ G.size = j}) ⟨_, G, hG, rfl⟩
    have := size_ge_cover hd hk hkd hn h₀
    rw [he] at this
    exact this
  · have h1 := M_le hG
    rw [hs, ← hn] at h1
    have h2 : 2 * ((n - 1) * (n - 2) / 2) ≤ (n - 1) * (n - 2) := Nat.mul_div_le _ 2
    have h3 := Nat.mul_le_mul_left (ceilDiv (f + 1) k) h2
    nlinarith

/-- **Corollary 6.4, relative error.** For `1 ≤ k ≤ d` the ratio of `M` to
`⌈t / k⌉ n (n - 1) / 2` differs from 1 by at most `4 (k - 1) / n`, uniformly in `f`. -/
theorem relative_error (hd : 2 ≤ d) (hk : 1 ≤ k) (hkd : k ≤ d) (hn : n = d + k) :
    |(M n d f : ℝ) / (ceilDiv (f + 1) k * (n * (n - 1) / 2)) - 1| ≤ 4 * (k - 1) / n := by
  obtain ⟨h1, h2⟩ := near_boundary (f := f) hd hk hkd hn
  have h3 := (ceilDiv_spec (t := f + 1) hk).1
  set r := ceilDiv (f + 1) k with hr
  have hr1 : 1 ≤ r := by
    by_contra hc
    have : r = 0 := by omega
    rw [this] at h3; omega
  obtain ⟨u, hu⟩ : ∃ u, n = 2 * k + u := ⟨n - 2 * k, by omega⟩
  have h1' : (r : ℝ) * ((u + 2) * (u + 1)) ≤ 2 * M n d f := by
    have : r * ((u + 2) * (u + 1)) ≤ 2 * M n d f := by
      rwa [show n - 2 * k = u by omega] at h1
    exact_mod_cast this
  have h2' : 2 * (M n d f : ℝ) ≤ 2 * (f + 1) * (n - 1) + r * ((n - 1) * (n - 2)) := by
    have h4 : ((n - 1 : ℕ) : ℝ) = n - 1 := by push_cast [show 1 ≤ n by omega]; ring
    have h5 : ((n - 2 : ℕ) : ℝ) = n - 2 := by push_cast [show 2 ≤ n by omega]; ring
    rw [← h4, ← h5]
    exact_mod_cast h2
  have h3' : (f + 1 : ℝ) ≤ r * k := by exact_mod_cast h3
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (n : ℝ) = 2 * k + u := by exact_mod_cast hu
  have hu' : (0 : ℝ) ≤ u := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (0 : ℝ) < n - 1 := by linarith
  have hD : (0 : ℝ) < r * (n * (n - 1) / 2) := by positivity
  generalize (M n d f : ℝ) = m at *
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hD]
    have e : (-(4 * ((k : ℝ) - 1) / n) + 1) * (r * (n * (n - 1) / 2))
        = r * ((n - 4 * (k - 1)) * (n - 1)) / 2 := by field_simp; ring
    rw [e]
    have h4 : ((n : ℝ) - 4 * (k - 1)) * (n - 1) ≤ (u + 2) * (u + 1) := by
      rw [hn']
      -- the difference is `m² - m` with `m = 2 (k - 1)`, and `m = 0` or `m ≥ 2`
      rcases Nat.eq_or_lt_of_le hk with h5 | h5
      · rw [← h5]; push_cast; nlinarith
      · have : (2 : ℝ) ≤ k := by exact_mod_cast h5
        nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h4 (by linarith : (0 : ℝ) ≤ r)]
  · rw [sub_le_iff_le_add, div_le_iff₀ hD]
    have e : (4 * ((k : ℝ) - 1) / n + 1) * (r * (n * (n - 1) / 2))
        = r * ((n + 4 * (k - 1)) * (n - 1)) / 2 := by field_simp; ring
    rw [e]
    have h4 : (f + 1 : ℝ) * (n - 1) ≤ r * k * (n - 1) := mul_le_mul_of_nonneg_right h3' hn1.le
    have h5 : (0 : ℝ) ≤ r * (n - 1) * (k - 1) := by
      have := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ r) hn1.le)
        (by linarith : (0 : ℝ) ≤ (k : ℝ) - 1)
      exact this
    nlinarith

/-- **Corollary 6.4, limit.** If `n = d + k`, `n → ∞` and `k / n → 0`, then `M` divided by
`⌈(f + 1) / k⌉ n (n - 1) / 2` tends to 1, for an arbitrary sequence of budgets `f`. -/
theorem tendsto_ratio {d k f : ℕ → ℕ} (hd : ∀ i, 2 ≤ d i) (hk : ∀ i, 1 ≤ k i)
    (h0 : Filter.Tendsto (fun i => (k i : ℝ) / (d i + k i : ℕ)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun i => (M (d i + k i) (d i) (f i) : ℝ) /
      (ceilDiv (f i + 1) (k i) * ((d i + k i : ℕ) * ((d i + k i : ℕ) - 1) / 2)))
      Filter.atTop (nhds 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h4 : Filter.Tendsto (fun i => 4 * ((k i : ℝ) / (d i + k i : ℕ))) Filter.atTop (nhds 0) := by
    simpa using h0.const_mul 4
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ h4
  have h5 : ∀ᶠ i in Filter.atTop, (k i : ℝ) / (d i + k i : ℕ) < 1 / 2 :=
    h0.eventually_lt_const (by norm_num)
  filter_upwards [h5] with i hi
  have hn0 : (0 : ℝ) < (d i + k i : ℕ) := by
    have := hd i
    exact_mod_cast (by omega : 0 < d i + k i)
  have hkd : k i ≤ d i := by
    rw [div_lt_iff₀ hn0] at hi
    have : (2 * k i : ℝ) < (d i + k i : ℕ) := by linarith
    have : 2 * k i < d i + k i := by exact_mod_cast this
    omega
  refine (relative_error (f := f i) (hd i) (hk i) hkd rfl).trans ?_
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact div_le_div_of_nonneg_right (by linarith) hn0.le

end ExactDiagnosis
