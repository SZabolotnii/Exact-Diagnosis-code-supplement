import ExactDiagnosis.LocalCriterion

/-!
# Theorem 6.2: the exact cost for `n = d + 2` agents and any number of lost results

`f + 1 = 2 * s + e` with `e ≤ 1`; `e = 0` for odd `f`. The least number of results is
`cost d f`. The statements to read are `cost`, `isLeast_cost`, `M_eq_cost` and
`isLeast_cost_protocol`; the definitions they use are in `OneLoss.lean` and `LocalCriterion.lean`.
-/

open Finset

namespace ExactDiagnosis

/-- The formula of Theorem 6.2: `N = (d + 2)(d + 1) / 2` pairs, `q = ⌈(d + 2) / 2⌉`. -/
def cost (d f : ℕ) : ℕ :=
  let N := (d + 2) * (d + 1) / 2
  let q := (d + 3) / 2
  if f % 2 = 1 then (f + 1) / 2 * (N + q) else (f / 2 + 1) * N + f / 2 * q - d

/-! ### Necessary conditions -/

/-- A labeling with at most `d` labels that has the same equal pairs as `h`. -/
lemma exists_labels {n d : ℕ} (h : Fin n → Fin n) (hc : (univ.image h).card ≤ d) :
    ∃ x : Fin n → Fin d, ∀ i j, x i = x j ↔ h i = h j := by
  let e := (univ.image h).equivFin
  refine ⟨fun i => Fin.castLE hc (e ⟨h i, mem_image_of_mem h (mem_univ i)⟩), fun i j => ?_⟩
  rw [(Fin.castLE_injective hc).eq_iff, e.injective.eq_iff, Subtype.mk.injEq]

lemma sum_loss_all {n : ℕ} (a b : Fin n) : ∑ i, ∑ j, loss a b i j ≤ 2 := by
  have : ∀ i j, loss a b i j ≤ (if i = a then if j = b then 1 else 0 else 0)
      + (if i = b then if j = a then 1 else 0 else 0) := by
    intro i j; unfold loss; split_ifs <;> simp_all
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => this i j).trans ?_
  simp [Finset.sum_add_distrib]

/-- The equal results of a non-constant labeling cannot all be lost. -/
lemma Exact.equal_results {n d f : ℕ} {G : Comparisons n} (h : Exact d f G)
    {g : Fin n → Fin n} (hc : (univ.image g).card ≤ d) (hg : ∃ i j, g i ≠ g j)
    (K : Comparisons n) (hK : ∀ i j, g i = g j → G.count i j ≤ K.count i j) :
    f + 1 ≤ K.size := by
  obtain ⟨x, hx⟩ := exists_labels g hc
  by_contra hlt
  let L : Loss G f :=
    { lost :=
        { count := fun i j => if g i = g j then G.count i j else 0
          symm := fun i j => by simp only [G.symm i j, eq_comm]
          diag := fun i => by simp [G.diag] }
      le := fun i j => by dsimp only; split_ifs <;> omega
      size_le := by
        refine le_trans ?_ (show K.size ≤ f by omega)
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        have := hK i j
        dsimp only
        split_ifs <;> simp_all }
  obtain ⟨i, j, hij⟩ := hg
  obtain ⟨v, h1, -⟩ := h x ⟨i, j, fun h => hij ((hx i j).1 h)⟩ L
  have : onesAt G x L v = 0 := by
    refine Finset.sum_eq_zero fun w _ => ?_
    split_ifs with hw
    · have hw := (hx v w).1 hw
      simp [L, hw]
    · rfl
  omega

/-- `k` results of each of the listed pairs. -/
def pairs {n : ℕ} (l : List (ℕ × Fin n × Fin n)) : Comparisons n where
  count i j := (l.map fun p => p.1 * loss p.2.1 p.2.2 i j).sum
  symm i j := by
    congr 1
    refine List.map_congr_left fun p _ => ?_
    congr 1; unfold loss; congr 1; simp only [eq_iff_iff]; tauto
  diag i := by
    refine List.sum_eq_zero fun k hk => ?_
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hk
    simp only [loss, mul_eq_zero, ite_eq_right_iff, one_ne_zero, imp_false]
    right; rintro ⟨h, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact h (h1.symm.trans h2)
    · exact h (h2.symm.trans h1)

lemma pairs_size {n : ℕ} (l : List (ℕ × Fin n × Fin n)) :
    (pairs l).size ≤ (l.map fun p => p.1).sum := by
  have h := two_mul_size (pairs l)
  have h1 : E (pairs l).count univ univ ≤ 2 * (l.map fun p => p.1).sum := by
    clear h
    induction l with
    | nil => simp [E, pairs]
    | cons p l ih =>
      have h2 : E (pairs (p :: l)).count univ univ
          = p.1 * (∑ i, ∑ j, loss p.2.1 p.2.2 i j) + E (pairs l).count univ univ := by
        simp [E, pairs, Finset.sum_add_distrib, Finset.mul_sum]
      have h3 := Nat.mul_le_mul_left p.1 (sum_loss_all p.2.1 p.2.2)
      rw [h2, List.map_cons, List.sum_cons]
      omega
  omega

section Necessary

variable {d f : ℕ} {G : Comparisons (d + 2)}

lemma image_card_le {g : Fin (d + 2) → Fin (d + 2)} {b e : Fin (d + 2)} (hbe : b ≠ e)
    (h : ∀ i, g i ≠ b ∧ g i ≠ e) : (univ.image g).card ≤ d := by
  have h1 : univ.image g ⊆ (univ.erase b).erase e := by
    intro i hi
    obtain ⟨j, -, rfl⟩ := mem_image.1 hi
    simp [h j]
  refine (card_le_card h1).trans ?_
  rw [card_erase_of_mem (by simp [hbe.symm]), card_erase_of_mem (mem_univ _)]
  simp

/-- Two disjoint pairs have at least `f + 1` results. -/
lemma Exact.disjoint_pairs (h : Exact d f G) {a b c e : Fin (d + 2)} (hab : a ≠ b)
    (hac : a ≠ c) (hae : a ≠ e) (hbc : b ≠ c) (hbe : b ≠ e) (hce : c ≠ e) :
    f + 1 ≤ G.count a b + G.count c e := by
  have h1 := h.equal_results (g := fun i => if i = b then a else if i = e then c else i)
    (image_card_le hbe fun i => by split_ifs <;> simp_all [eq_comm])
    ⟨a, c, by simp [hab, hae, hbc.symm, hce, hac]⟩
    (pairs [(G.count a b, a, b), (G.count c e, c, e)]) (by
      intro i j hij
      have s1 := G.symm a b
      have s2 := G.symm c e
      have s3 := G.diag i
      simp only [pairs, loss, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      dsimp only at hij
      by_cases hi : i = j
      · subst hi; omega
      · split_ifs at hij <;> simp_all)
  have := pairs_size [(G.count a b, a, b), (G.count c e, c, e)]
  simp at this
  omega

/-- A triangle has at least `f + 1` results. -/
lemma Exact.triangle (hd : 2 ≤ d) (h : Exact d f G) {a b c : Fin (d + 2)} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) : f + 1 ≤ G.count a b + G.count a c + G.count b c := by
  obtain ⟨u, hu⟩ : ∃ u, u ∉ ({a, b, c} : Finset (Fin (d + 2))) := by
    by_contra hcon
    push_neg at hcon
    have h1 : (univ : Finset (Fin (d + 2))) ⊆ {a, b, c} := fun i _ => hcon i
    have h2 := card_le_card h1
    have h3 := card_le_three (a := a) (b := b) (c := c)
    simp at h2; omega
  simp only [mem_insert, mem_singleton, not_or] at hu
  have h1 := h.equal_results (g := fun i => if i = b then a else if i = c then a else i)
    (image_card_le hbc fun i => by split_ifs <;> simp_all [eq_comm])
    ⟨a, u, by simp [hab, hac, hu.2.1, hu.2.2, Ne.symm hu.1]⟩
    (pairs [(G.count a b, a, b), (G.count a c, a, c), (G.count b c, b, c)]) (by
      intro i j hij
      have s1 := G.symm a b
      have s2 := G.symm a c
      have s4 := G.symm b c
      have s3 := G.diag i
      simp only [pairs, loss, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      dsimp only at hij
      by_cases hi : i = j
      · subst hi; omega
      · split_ifs at hij <;> simp_all <;> grind)
  have := pairs_size [(G.count a b, a, b), (G.count a c, a, c), (G.count b c, b, c)]
  simp at this
  omega

end Necessary

/-- Lemma 3.3(c): every agent has a pair with at least `f + 1` results. -/
lemma Exact.support {n d f : ℕ} {G : Comparisons n} (hd : 2 ≤ d) (hn : 2 ≤ n)
    (h : Exact d f G) (v : Fin n) : ∃ w, w ≠ v ∧ f + 1 ≤ G.count v w := by
  let x : Fin n → Fin d := fun i => if i = v then ⟨0, by omega⟩ else ⟨1, by omega⟩
  have hx : ∀ i j, x i = x j ↔ (i = v ↔ j = v) := by
    intro i j; simp only [x]; split_ifs <;> simp_all
  obtain ⟨u, hu⟩ : ∃ u, u ≠ v :=
    haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
    exists_ne v
  let L : Loss G f :=
    { lost := ⟨fun _ _ => 0, fun _ _ => rfl, fun _ => rfl⟩
      le := fun _ _ => Nat.zero_le _
      size_le := by simp [Comparisons.size] }
  obtain ⟨w, h1, h2⟩ := h x ⟨u, v, by simp [hx, hu]⟩ L
  have hwv : w ≠ v := by
    rintro rfl
    have : onesAt G x L w = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with hj
      · have : j = w := by simpa [hx] using hj
        subst this; simp [G.diag]
      · rfl
    omega
  refine ⟨w, hwv, h2.trans ?_⟩
  unfold zerosAt
  rw [Finset.sum_eq_single v]
  · rw [G.symm]; split_ifs <;> simp [L]
  · intro j _ hj
    rw [if_pos (by simp [hx, hwv, hj])]
  · simp

/-! ### Lower bound, `n ≥ 6` -/

lemma sum_split {n : ℕ} {x y : Fin n} (hxy : x ≠ y) (g : Fin n → ℤ) :
    ∑ v, g v = g x + g y + ∑ v ∈ (univ.erase x).erase y, g v := by
  rw [← Finset.add_sum_erase univ g (mem_univ x),
    ← Finset.add_sum_erase (univ.erase x) g (mem_erase.2 ⟨hxy.symm, mem_univ y⟩)]
  ring

/-- The excess `D` over `s + e` results for each pair, summed over ordered pairs. -/
lemma excess_ge {n : ℕ} (hn : 6 ≤ n) {s e : ℤ} (hs : 0 ≤ s) (he0 : 0 ≤ e) (he : e ≤ 1)
    (D : Fin n → Fin n → ℤ) (hsym : ∀ i j, D i j = D j i) (hdiag : ∀ i, D i i = 0)
    (hlow : ∀ i j, -(s + e) ≤ D i j)
    (hdis : ∀ a b c g, a ≠ b → a ≠ c → a ≠ g → b ≠ c → b ≠ g → c ≠ g → -e ≤ D a b + D c g)
    (hsup : ∀ v, ∃ w, w ≠ v ∧ s ≤ D v w) :
    2 * s * ((n + 1) / 2 : ℕ) - 2 * e * (n - 2) ≤ ∑ i, ∑ j, D i j := by
  classical
  -- supporting pairs
  let σ : Fin n → Fin n → ℕ := fun v w => if v ≠ w ∧ s ≤ D v w then 1 else 0
  have σsym : ∀ v w, σ v w = σ w v := fun v w => by simp only [σ, hsym v w, ne_comm]
  have σdiag : ∀ v, σ v v = 0 := fun v => by simp [σ]
  have nZ : (6 : ℤ) ≤ n := by exact_mod_cast hn
  by_cases hneg : ∀ i j, 0 ≤ D i j
  · have h1 : ∀ i j, s * (σ i j : ℤ) ≤ D i j := by
      intro i j
      have := hneg i j
      simp only [σ]; split_ifs with h
      · simpa using h.2
      · simpa using this
    have h2 : n ≤ E σ univ univ := by
      have : ∑ _v : Fin n, 1 ≤ E σ univ univ := by
        refine Finset.sum_le_sum fun v _ => ?_
        obtain ⟨w, hw, hsw⟩ := hsup v
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ w))
        simp [σ, hw.symm, hsw]
      simpa using this
    have h3 : 2 * ((n + 1) / 2) ≤ E σ univ univ := by
      have := (E_even σsym σdiag univ).two_dvd
      omega
    have h4 : s * (E σ univ univ : ℤ) ≤ ∑ i, ∑ j, D i j := by
      unfold E
      push_cast
      simp only [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j
    have h5 : (2 * ((n + 1) / 2 : ℕ) : ℤ) ≤ E σ univ univ := by exact_mod_cast h3
    have h6 := mul_le_mul_of_nonneg_left h5 hs
    have h7 : 0 ≤ e * (n - 2) := mul_nonneg he0 (by omega)
    linarith
  -- a pair `x, y` with the largest deficit `A`
  push_neg at hneg
  obtain ⟨i₀, j₀, h0⟩ := hneg
  obtain ⟨⟨x, y⟩, -, hmin⟩ := Finset.exists_min_image (univ : Finset (Fin n × Fin n))
    (fun p => D p.1 p.2) ⟨(i₀, j₀), mem_univ _⟩
  have hmin : ∀ i j, D x y ≤ D i j := fun i j => hmin (i, j) (mem_univ _)
  obtain ⟨A, hA⟩ : ∃ A, D x y = -A := ⟨-D x y, by ring⟩
  have hA1 : 1 ≤ A := by have := hmin i₀ j₀; omega
  have hAs : A ≤ s + e := by have := hlow x y; omega
  have hxy : x ≠ y := by rintro rfl; rw [hdiag] at hA; omega
  set R := (univ.erase x).erase y with hR
  have memR : ∀ z, z ∈ R ↔ z ≠ y ∧ z ≠ x := by intro z; simp [hR]
  have cardR : R.card = n - 2 := by
    rw [hR, card_erase_of_mem (by simp [hxy.symm]), card_erase_of_mem (mem_univ _)]
    simp; omega
  have cardRZ : (R.card : ℤ) = n - 2 := by rw [cardR]; omega
  -- outside the pair every pair has excess at least `A - e`
  have hRR : ∀ z ∈ R, ∀ w ∈ R, (A - e) - (if z = w then A - e else 0)
      + (s - (A - e)) * (σ z w : ℤ) ≤ D z w := by
    intro z hz w hw
    rw [memR] at hz hw
    by_cases hzw : z = w
    · subst hzw; simp [σdiag, hdiag]
    · have := hdis x y z w hxy hz.2.symm hw.2.symm hz.1.symm hw.1.symm hzw
      simp only [σ, hzw, if_false, ne_eq, not_false_eq_true, true_and]
      split_ifs with h
      · push_cast; linarith
      · push_cast; linarith
  have supx : ∃ w ∈ R, σ x w = 1 := by
    obtain ⟨w, hw, h⟩ := hsup x
    refine ⟨w, (memR w).2 ⟨?_, hw⟩, by simp [σ, hw.symm, h]⟩
    rintro rfl; omega
  have supy : ∃ w ∈ R, σ y w = 1 := by
    obtain ⟨w, hw, h⟩ := hsup y
    refine ⟨w, (memR w).2 ⟨hw, ?_⟩, by simp [σ, hw.symm, h]⟩
    rintro rfl; rw [hsym] at h; omega
  let N : Fin n → Finset (Fin n) := fun v => R.filter fun z => D v z < 0
  have hcross : ∀ v, ∀ z ∈ R, s * (σ v z : ℤ) - A * (if D v z < 0 then 1 else 0) ≤ D v z := by
    intro v z _
    have := hmin v z
    simp only [σ]
    split_ifs with h1 h2 h2 <;> push_cast <;> first | linarith [h1.2] | linarith
  have hNlt : ∀ v, (∃ w ∈ R, σ v w = 1) → (N v).card ≤ n - 3 := by
    rintro v ⟨w, hw, h⟩
    have h1 : N v ⊆ R.erase w := by
      intro z hz
      obtain ⟨hz, hz'⟩ := mem_filter.1 hz
      refine mem_erase.2 ⟨?_, hz⟩
      rintro rfl
      have : s ≤ D v z := by
        by_contra hc; simp [σ, hc] at h
      omega
    have := card_le_card h1
    rw [card_erase_of_mem hw, cardR] at this
    omega
  have hneg2 : ∀ z ∈ N x, ∀ w ∈ N y, z = w := by
    intro z hz w hw
    obtain ⟨hz, hz'⟩ := mem_filter.1 hz
    obtain ⟨hw, hw'⟩ := mem_filter.1 hw
    rw [memR] at hz hw
    by_contra hzw
    have := hdis x z y w hz.2.symm hxy hw.2.symm hz.1 hzw hw.1.symm
    omega
  have hN : (N x).card + (N y).card ≤ n - 3 := by
    rcases (N x).eq_empty_or_nonempty with h | ⟨z, hz⟩
    · rw [h]; simpa using hNlt y supy
    rcases (N y).eq_empty_or_nonempty with h | ⟨w, hw⟩
    · rw [h]; simpa using hNlt x supx
    have h1 : (N x).card ≤ 1 := card_le_one.2 fun a ha b hb =>
      (hneg2 a ha w hw).trans (hneg2 b hb w hw).symm
    have h2 : (N y).card ≤ 1 := card_le_one.2 fun a ha b hb =>
      (hneg2 z hz a ha).symm.trans (hneg2 z hz b hb)
    omega
  -- sums
  set P := E σ R R with hP
  set tx := ∑ z ∈ R, σ x z with htx
  set ty := ∑ z ∈ R, σ y z with hty
  have hsum : ∑ i, ∑ j, D i j = 2 * D x y + 2 * ∑ z ∈ R, D x z + 2 * ∑ z ∈ R, D y z
      + ∑ z ∈ R, ∑ w ∈ R, D z w := by
    have h1 : ∑ z ∈ R, ∑ j, D z j
        = ∑ z ∈ R, D x z + ∑ z ∈ R, D y z + ∑ z ∈ R, ∑ w ∈ R, D z w := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [sum_split hxy, hsym z x, hsym z y]
    rw [sum_split hxy, ← hR, h1, sum_split hxy (D x), sum_split hxy (D y), hdiag, hdiag, hsym y x]
    ring
  have hRRs : (A - e) * ((n - 2) * (n - 3)) + (s - (A - e)) * P
      ≤ ∑ z ∈ R, ∑ w ∈ R, D z w := by
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun w hw =>
      hRR z hz w hw)
    have h1 : ∑ z ∈ R, ∑ w ∈ R, (if z = w then A - e else 0) = (A - e) * (n - 2) := by
      rw [Finset.sum_congr rfl fun z hz => by rw [Finset.sum_ite_eq, if_pos hz]]
      rw [Finset.sum_const, nsmul_eq_mul, cardRZ]; ring
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, Finset.sum_const,
      nsmul_eq_mul, cardRZ, ← Finset.mul_sum]
    rw [hP]; unfold E; push_cast; ring
  have hcr : ∀ v, s * ((∑ z ∈ R, σ v z : ℕ) : ℤ) - A * (N v).card ≤ ∑ z ∈ R, D v z := by
    intro v
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun z hz => hcross v z hz)
    have h1 : ∑ z ∈ R, (if D v z < 0 then (1 : ℤ) else 0) = (N v).card := by simp [N]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, Nat.cast_sum]
  have htx1 : 1 ≤ tx := by
    obtain ⟨w, hw, h⟩ := supx
    exact h ▸ Finset.single_le_sum (f := σ x) (fun _ _ => Nat.zero_le _) hw
  have hty1 : 1 ≤ ty := by
    obtain ⟨w, hw, h⟩ := supy
    exact h ▸ Finset.single_le_sum (f := σ y) (fun _ _ => Nat.zero_le _) hw
  have hcov : n - 2 ≤ P + tx + ty := by
    have : ∑ _z ∈ R, 1 ≤ ∑ z ∈ R, ((∑ w ∈ R, σ z w) + σ x z + σ y z) := by
      refine Finset.sum_le_sum fun z hz => ?_
      obtain ⟨w, hw, h⟩ := hsup z
      have h1 : σ z w = 1 := by simp [σ, hw.symm, h]
      by_cases hwx : w = x
      · subst hwx; rw [σsym] at h1; omega
      by_cases hwy : w = y
      · subst hwy; rw [σsym] at h1; omega
      have := Finset.single_le_sum (f := σ z) (fun _ _ => Nat.zero_le _)
        ((memR w).2 ⟨hwy, hwx⟩)
      omega
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at this
    simp only [Finset.sum_const, smul_eq_mul, mul_one, cardR] at this
    exact this
  have hPe : 2 ∣ P := (E_even σsym σdiag R).two_dvd
  have hq : 2 * ((n + 1) / 2) ≤ P + 2 * (tx + ty) := by omega
  have h1 := hcr x
  have h2 := hcr y
  have hNZ : ((N x).card : ℤ) + (N y).card ≤ n - 3 := by omega
  have h3 := mul_le_mul_of_nonneg_left hNZ (show 0 ≤ A by omega)
  obtain ⟨q, hqdef⟩ : ∃ q, q = (n + 1) / 2 := ⟨_, rfl⟩
  rw [← hqdef] at hq ⊢
  have hq2 : 2 * (q : ℤ) ≤ n + 1 := by omega
  have hqZ : 0 ≤ (P : ℤ) + 2 * (tx + ty) - 2 * q := by omega
  have hAe : 0 ≤ A - e := by omega
  have h4 := mul_le_mul_of_nonneg_right (show A - e ≤ s by omega) hqZ
  have h5 : 0 ≤ (A - e) * (((n : ℤ) - 2) * (n - 3) - 2 * (n - 2) - P
      + (P + 2 * (tx + ty) - 2 * q)) := by
    refine mul_nonneg hAe ?_
    have : (2 : ℤ) ≤ tx + ty := by omega
    nlinarith
  rw [hsum, hA]
  rw [← htx] at h1
  rw [← hty] at h2
  linarith

/-! ### Lower bound, four and five agents -/

def cov {n : ℕ} (g : Fin n → Fin n) (a b : Fin n) : Prop := g a = b ∨ g b = a

instance {n : ℕ} (g : Fin n → Fin n) (a b : Fin n) : Decidable (cov g a b) := by
  unfold cov; infer_instance

lemma cover4 : ∀ g0 g1 g2 g3 : Fin 4, g0 ≠ 0 → g1 ≠ 1 → g2 ≠ 2 → g3 ≠ 3 →
    ∃ a b, cov ![g0, g1, g2, g3] a b ∧ ∃ c d, [a, b, c, d].Nodup ∧
      (cov ![g0, g1, g2, g3] c d ∨
        (cov ![g0, g1, g2, g3] a c ∧ cov ![g0, g1, g2, g3] a d)) := by decide +kernel

lemma cover5 : ∀ g0 g1 g2 g3 g4 : Fin 5, g0 ≠ 0 → g1 ≠ 1 → g2 ≠ 2 → g3 ≠ 3 → g4 ≠ 4 →
    (∃ a, ∀ v, v ≠ a → cov ![g0, g1, g2, g3, g4] a v) ∨
      ∃ a b, (a < b ∧ cov ![g0, g1, g2, g3, g4] a b) ∧ ∃ d, (d ≠ a ∧ d ≠ b) ∧
        ∃ c, (c ≠ a ∧ c ≠ b ∧ c ≠ d ∧ cov ![g0, g1, g2, g3, g4] d c) ∧
          ∃ k, k ≠ a ∧ k ≠ b ∧ k ≠ d ∧ k ≠ c ∧ cov ![g0, g1, g2, g3, g4] d k := by
  decide +kernel

lemma others5 : ∀ a : Fin 5, ∃ b c d k, [a, b, c, d, k].Nodup := by decide +kernel

section Small

variable {n s e : ℕ} {m : Fin n → Fin n → ℕ}

lemma le_of_cov (hsym : ∀ i j, m i j = m j i) {g : Fin n → Fin n}
    (hg : ∀ v, g v ≠ v ∧ 2 * s + e ≤ m v (g v)) {a b : Fin n} (h : cov g a b) :
    2 * s + e ≤ m a b := by
  rcases h with rfl | rfl
  · exact (hg a).2
  · rw [hsym]; exact (hg b).2

lemma sum_perm {p : Fin n → Fin n} (hp : Function.Injective p) :
    ∑ i, ∑ j, m i j = ∑ i, ∑ j, m (p i) (p j) := by
  let q := Equiv.ofBijective p (Finite.injective_iff_bijective.1 hp)
  rw [← Equiv.sum_comp q]
  exact Finset.sum_congr rfl fun i _ => (Equiv.sum_comp q _).symm

end Small

lemma small4 {s e : ℕ} (he : e ≤ 1) {m : Fin 4 → Fin 4 → ℕ} (hsym : ∀ i j, m i j = m j i)
    (hdiag : ∀ i, m i i = 0)
    (hdis : ∀ a b c g, a ≠ b → a ≠ c → a ≠ g → b ≠ c → b ≠ g → c ≠ g →
      2 * s + e ≤ m a b + m c g)
    (htri : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → 2 * s + e ≤ m a b + m a c + m b c)
    (hsup : ∀ v, ∃ w, w ≠ v ∧ 2 * s + e ≤ m v w) :
    12 * (s + e) + 4 * s ≤ ∑ i, ∑ j, m i j + 4 * e := by
  choose g hg using hsup
  obtain ⟨a, b, h1, c, d, hn, h⟩ := cover4 (g 0) (g 1) (g 2) (g 3) (hg 0).1 (hg 1).1 (hg 2).1
    (hg 3).1
  have hgg : ![g 0, g 1, g 2, g 3] = g := by ext i; fin_cases i <;> rfl
  rw [hgg] at h1 h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hn
  obtain ⟨⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := hn
  have hp : Function.Injective ![a, b, c, d] := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [*, Ne.symm, eq_comm]
  rw [sum_perm hp]
  simp only [Fin.sum_univ_four, Matrix.cons_val, hdiag]
  rw [hsym b a, hsym c a, hsym d a, hsym c b, hsym d b, hsym d c]
  have d1 := hdis a b c d ab ac ad bc bd cd
  have d2 := hdis a c b d ac ab ad (Ne.symm bc) cd bd
  have d3 := hdis a d b c ad ab ac (Ne.symm bd) (Ne.symm cd) bc
  have t1 := htri a b c ab ac bc
  have t2 := htri a b d ab ad bd
  have t3 := htri a c d ac ad cd
  have t4 := htri b c d bc bd cd
  have s1 := le_of_cov hsym hg h1
  rcases h with h | ⟨h, h'⟩
  · have s2 := le_of_cov hsym hg h
    interval_cases e <;> omega
  · have s2 := le_of_cov hsym hg h
    have s3 := le_of_cov hsym hg h'
    interval_cases e <;> omega

lemma small5 {s e : ℕ} (he : e ≤ 1) {m : Fin 5 → Fin 5 → ℕ} (hsym : ∀ i j, m i j = m j i)
    (hdiag : ∀ i, m i i = 0)
    (hdis : ∀ a b c g, a ≠ b → a ≠ c → a ≠ g → b ≠ c → b ≠ g → c ≠ g →
      2 * s + e ≤ m a b + m c g)
    (htri : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → 2 * s + e ≤ m a b + m a c + m b c)
    (hsup : ∀ v, ∃ w, w ≠ v ∧ 2 * s + e ≤ m v w) :
    20 * (s + e) + 6 * s ≤ ∑ i, ∑ j, m i j + 6 * e := by
  choose g hg using hsup
  have hgg : ![g 0, g 1, g 2, g 3, g 4] = g := by ext i; fin_cases i <;> rfl
  have hcov := cover5 (g 0) (g 1) (g 2) (g 3) (g 4) (hg 0).1 (hg 1).1 (hg 2).1 (hg 3).1 (hg 4).1
  rw [hgg] at hcov
  obtain ⟨a, b, c, d, k, hn, h1, h⟩ : ∃ a b c d k, [a, b, c, d, k].Nodup ∧ cov g a b ∧
      ((cov g d c ∧ cov g d k) ∨ (cov g a c ∧ cov g a d ∧ cov g a k)) := by
    rcases hcov with ⟨a, ha⟩ | ⟨a, b, ⟨hab, h1⟩, d, ⟨da, db⟩, c, ⟨ca, cb, cd, h2⟩, k, ka, kb, kd,
      kc, h3⟩
    · obtain ⟨b, c, d, k, hn⟩ := others5 a
      have hn' := hn
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
      obtain ⟨⟨ab, ac, ad, ak⟩, -⟩ := hn'
      exact ⟨a, b, c, d, k, hn, ha b (Ne.symm ab), Or.inr ⟨ha c (Ne.symm ac), ha d (Ne.symm ad),
        ha k (Ne.symm ak)⟩⟩
    · refine ⟨a, b, c, d, k, ?_, h1, Or.inl ⟨h2, h3⟩⟩
      simp [hab.ne, ca.symm, da.symm, ka.symm, cb.symm, db.symm, kb.symm, cd, kc.symm, kd.symm]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hn
  obtain ⟨⟨ab, ac, ad, ak⟩, ⟨bc, bd, bk⟩, ⟨cd, ck⟩, dk⟩ := hn
  have hp : Function.Injective ![a, b, c, d, k] := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [*, Ne.symm, eq_comm]
  rw [sum_perm hp]
  simp only [Fin.sum_univ_five, Matrix.cons_val, hdiag]
  rw [hsym b a, hsym c a, hsym d a, hsym k a, hsym c b, hsym d b, hsym k b, hsym d c, hsym k c,
    hsym k d]
  have d1 := hdis a c b d ac ab ad (Ne.symm bc) cd bd
  have d2 := hdis a c b k ac ab ak (Ne.symm bc) ck bk
  have d3 := hdis a c d k ac ad ak cd ck dk
  have d4 := hdis a d b c ad ab ac (Ne.symm bd) (Ne.symm cd) bc
  have d5 := hdis a d b k ad ab ak (Ne.symm bd) dk bk
  have d6 := hdis a d c k ad ac ak (Ne.symm cd) dk ck
  have d7 := hdis a k b c ak ab ac (Ne.symm bk) (Ne.symm ck) bc
  have d8 := hdis a k b d ak ab ad (Ne.symm bk) (Ne.symm dk) bd
  have d9 := hdis a k c d ak ac ad (Ne.symm ck) (Ne.symm dk) cd
  have d10 := hdis b c d k bc bd bk cd ck dk
  have d11 := hdis b d c k bd bc bk (Ne.symm cd) dk ck
  have d12 := hdis b k c d bk bc bd (Ne.symm ck) (Ne.symm dk) cd
  have t1 := htri c d k cd ck dk
  have t2 := htri a c k ac ak ck
  have t3 := htri b c k bc bk ck
  have t4 := htri b c d bc bd cd
  have t5 := htri b d k bd bk dk
  have s1 := le_of_cov hsym hg h1
  rcases h with ⟨h, h'⟩ | ⟨h, h', h''⟩
  · have s2 := le_of_cov hsym hg h
    have s3 := le_of_cov hsym hg h'
    rw [hsym d c] at s2
    interval_cases e <;> omega
  · have s2 := le_of_cov hsym hg h
    have s3 := le_of_cov hsym hg h'
    have s4 := le_of_cov hsym hg h''
    interval_cases e <;> omega

/-- Lower bound of Theorem 6.2, `f + 1 = 2 * s + e`. -/
lemma lowerSurplusTwo {d f s e : ℕ} (hd : 2 ≤ d) (he : e ≤ 1) (hf : f + 1 = 2 * s + e)
    {G : Comparisons (d + 2)} (h : Exact d f G) :
    (s + e) * ((d + 2) * (d + 1)) + 2 * s * ((d + 3) / 2) ≤ 2 * G.size + 2 * e * d := by
  have hdis : ∀ a b c g : Fin (d + 2), a ≠ b → a ≠ c → a ≠ g → b ≠ c → b ≠ g → c ≠ g →
      2 * s + e ≤ G.count a b + G.count c g := fun a b c g h1 h2 h3 h4 h5 h6 =>
    hf ▸ h.disjoint_pairs h1 h2 h3 h4 h5 h6
  have htri : ∀ a b c : Fin (d + 2), a ≠ b → a ≠ c → b ≠ c →
      2 * s + e ≤ G.count a b + G.count a c + G.count b c := fun a b c h1 h2 h3 =>
    hf ▸ h.triangle hd h1 h2 h3
  have hsup : ∀ v, ∃ w, w ≠ v ∧ 2 * s + e ≤ G.count v w := fun v =>
    hf ▸ h.support hd (by omega) v
  have hsize := two_mul_size G
  unfold E at hsize
  obtain rfl | rfl | hd4 : d = 2 ∨ d = 3 ∨ 4 ≤ d := by omega
  · have := (small4 he G.symm G.diag hdis htri hsup).trans_eq (congrArg (· + 4 * e) hsize)
    dsimp only at this
    norm_num
    omega
  · have := (small5 he G.symm G.diag hdis htri hsup).trans_eq (congrArg (· + 6 * e) hsize)
    dsimp only at this
    norm_num
    omega
  · let D : Fin (d + 2) → Fin (d + 2) → ℤ := fun i j => if i = j then 0 else G.count i j - (s + e)
    have key := excess_ge (n := d + 2) (by omega) (s := s) (e := e) (by omega) (by omega)
      (by omega) D (fun i j => by simp only [D, eq_comm, G.symm i j]) (fun i => by simp [D])
      (fun i j => by simp only [D]; split_ifs <;> omega)
      (fun a b c g h1 h2 h3 h4 h5 h6 => by
        have := hdis a b c g h1 h2 h3 h4 h5 h6
        simp only [D, h1, h6, if_false]; omega)
      (fun v => by
        obtain ⟨w, hw, h⟩ := hsup v
        refine ⟨w, hw, ?_⟩
        simp only [D, hw.symm, if_false]; omega)
    have hsum : ∑ i, ∑ j, D i j
        = ((∑ i, ∑ j, G.count i j : ℕ) : ℤ) - (s + e) * ((d + 2) * (d + 1)) := by
      have : ∀ i j, D i j = (G.count i j : ℤ) - (s + e) + (if i = j then (s + e : ℤ) else 0) := by
        intro i j
        simp only [D]; split_ifs with hij
        · subst hij; rw [G.diag]; push_cast; ring
        · ring
      simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast; ring
    rw [hsum, hsize] at key
    zify
    push_cast at key ⊢
    have e1 : (d : ℤ) + 2 - 2 = d := by ring
    rw [e1] at key
    have e2 : (d : ℤ) + 2 + 1 = d + 3 := by ring
    rw [e2] at key
    linarith

/-! ### Construction -/

section Loss

variable {n : ℕ} (L : Comparisons n)

lemma exists_sorted {a b : Fin n} (h : a ≠ b) : ∃ p : Fin n × Fin n,
    (if p.1 < p.2 then L.count p.1 p.2 else 0) = L.count a b ∧ (p = (a, b) ∨ p = (b, a)) := by
  rcases lt_or_gt_of_ne h with h | h
  · exact ⟨(a, b), by simp [h], Or.inl rfl⟩
  · exact ⟨(b, a), by simp [h, L.symm a b], Or.inr rfl⟩

lemma size_eq_sum : L.size = ∑ p : Fin n × Fin n, if p.1 < p.2 then L.count p.1 p.2 else 0 := by
  rw [Fintype.sum_prod_type]; rfl

lemma two_pairs_le {a b c g : Fin n} (hab : a ≠ b) (hcg : c ≠ g) (hc : a ≠ c) (hg : a ≠ g) :
    L.count a b + L.count c g ≤ L.size := by
  obtain ⟨p, hp, hp'⟩ := exists_sorted L hab
  obtain ⟨q, hq, hq'⟩ := exists_sorted L hcg
  rw [← hp, ← hq, size_eq_sum]
  refine Finset.add_le_sum (f := fun p : Fin n × Fin n => if p.1 < p.2 then L.count p.1 p.2 else 0)
    (fun _ _ => Nat.zero_le _) (mem_univ p) (mem_univ q) ?_
  rintro rfl
  rcases hp' with rfl | rfl <;> simp_all

lemma triangle_le {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    L.count a b + L.count a c + L.count b c ≤ L.size := by
  obtain ⟨p, hp, hp'⟩ := exists_sorted L hab
  obtain ⟨q, hq, hq'⟩ := exists_sorted L hac
  obtain ⟨r, hr, hr'⟩ := exists_sorted L hbc
  have h1 : p ≠ q := by rintro rfl; rcases hp' with rfl | rfl <;> simp_all
  have h2 : p ≠ r := by rintro rfl; rcases hp' with rfl | rfl <;> simp_all
  have h3 : q ≠ r := by rintro rfl; rcases hq' with rfl | rfl <;> simp_all
  rw [← hp, ← hq, ← hr, size_eq_sum]
  have := Finset.sum_le_sum_of_subset (f := fun p : Fin n × Fin n =>
    if p.1 < p.2 then L.count p.1 p.2 else 0) (Finset.subset_univ {p, q, r})
  rw [Finset.sum_insert (by simp [h1, h2]), Finset.sum_insert (by simp [h3]),
    Finset.sum_singleton] at this
  dsimp only at this ⊢
  omega

end Loss

/-- `s` results for the pairs of agent `o`, `s + e` for other pairs, and one pair with `2 s + e`
results for every agent: this is enough for `d + 2` agents and `f + 1 = 2 s + e`. -/
lemma dense_exact {d f s e : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s) (he : e ≤ 1) (hf : f + 1 = 2 * s + e)
    {G : Comparisons (d + 2)} (o : Fin (d + 2)) (ha : ∀ i j, i ≠ j → s ≤ G.count i j)
    (hb : ∀ i j, i ≠ j → i ≠ o → j ≠ o → s + e ≤ G.count i j)
    (hc : ∀ i, ∃ j, j ≠ i ∧ 2 * s + e ≤ G.count i j) : Exact d f G := by
  intro x hx L
  by_contra hno
  have hno : ∀ i, 1 ≤ onesAt G x L i → zerosAt G x L i ≤ f := by
    intro i hi
    by_contra h
    exact hno ⟨i, hi, by omega⟩
  have hLs := L.size_le
  have ones : ∀ {i j}, x i = x j → L.lost.count i j < G.count i j → 1 ≤ onesAt G x L i := by
    intro i j hij hlt
    have := Finset.single_le_sum (f := fun j => if x i = x j then
      G.count i j - L.lost.count i j else 0) (fun _ _ => Nat.zero_le _) (mem_univ j)
    simp only [hij, if_true] at this
    unfold onesAt
    simp only [hij]
    omega
  have zeros : ∀ {i j k}, j ≠ k → (if x i = x j then L.lost.count i j else G.count i j)
      + (if x i = x k then L.lost.count i k else G.count i k) ≤ zerosAt G x L i := by
    intro i j k hjk
    exact Finset.add_le_sum (f := fun j => if x i = x j then L.lost.count i j else G.count i j)
      (fun _ _ => Nat.zero_le _) (mem_univ j) (mem_univ k) hjk
  -- two different pairs have equal labels, the first without `o`
  have pigeon : ∀ r : Fin (d + 2), ∃ a b, a ≠ r ∧ b ≠ r ∧ a ≠ b ∧ x a = x b := by
    intro r
    obtain ⟨a, ha, b, hb, hab, h⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := univ.erase r) (t := (univ : Finset (Fin d)))
      (by rw [card_erase_of_mem (mem_univ _)]; simp) (f := x) (fun _ _ => by simp)
    exact ⟨a, b, by simpa using ha, by simpa using hb, hab, h⟩
  obtain ⟨a, b, hao, hbo, hab, hxab⟩ := pigeon o
  obtain ⟨c, g, hca, hga, hcg, hxcg⟩ := pigeon a
  -- some equal result survives
  obtain ⟨v, w, hvo, hxvw, hvw⟩ : ∃ v w, v ≠ o ∧ x v = x w ∧ L.lost.count v w < G.count v w := by
    by_cases h1 : L.lost.count a b < G.count a b
    · exact ⟨a, b, hao, hxab, h1⟩
    by_cases h2 : L.lost.count c g < G.count c g
    · by_cases hco : c = o
      · exact ⟨g, c, fun h => hcg (hco.trans h.symm), hxcg.symm, by
          rwa [L.lost.symm, G.symm]⟩
      · exact ⟨c, g, hco, hxcg, h2⟩
    have h3 := two_pairs_le L.lost hab hcg hca.symm hga.symm
    have h4 := hb a b hab hao hbo
    have h5 := ha c g hcg
    omega
  have hzv := hno v (ones hxvw hvw)
  -- exactly one agent has another label
  obtain ⟨y, hy⟩ : ∃ y, x y ≠ x v := by
    by_contra h
    push_neg at h
    obtain ⟨i, j, hij⟩ := hx
    exact hij ((h i).trans (h j).symm)
  have huniq : ∀ u, u ≠ y → x u = x v := by
    intro u huy
    by_contra hu
    have h1 := zeros (i := v) huy
    rw [if_neg (Ne.symm hu), if_neg (Ne.symm hy)] at h1
    have hvu : v ≠ u := by rintro rfl; exact hu rfl
    have hvy : v ≠ y := by rintro rfl; exact hy rfl
    have h2 := ha v u hvu
    have h3 := ha v y hvy
    by_cases huo : u = o
    · have := hb v y hvy hvo (fun h => huy (huo.trans h.symm)); omega
    · have := hb v u hvu hvo huo; omega
  -- the supporting agent `w` of `y` has lost all its ones
  obtain ⟨w, hwy, hw⟩ := hc y
  have hxw := huniq w hwy
  obtain ⟨u₁, u₂, h1w, h1y, h2w, h2y, h12, h1o⟩ : ∃ u₁ u₂, u₁ ≠ w ∧ u₁ ≠ y ∧ u₂ ≠ w ∧ u₂ ≠ y ∧
      u₁ ≠ u₂ ∧ u₁ ≠ o := by
    have hcard : 1 < ((univ.erase w).erase y).card := by
      rw [card_erase_of_mem (by simp [hwy.symm]), card_erase_of_mem (mem_univ _)]
      simp; omega
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 hcard
    simp only [mem_erase, mem_univ, and_true] at hp hq
    by_cases hpo : p = o
    · exact ⟨q, p, hq.2, hq.1, hp.2, hp.1, hpq.symm, fun h => hpq (hpo.trans h.symm)⟩
    · exact ⟨p, q, hp.2, hp.1, hq.2, hq.1, hpq, hpo⟩
  have hx1 := huniq u₁ h1y
  have hx2 := huniq u₂ h2y
  have hlost : ∀ u, x u = x v → G.count w u ≤ L.lost.count w u := by
    intro u hu
    by_contra hlt
    have h1 := hno w (ones (hxw.trans hu.symm) (by omega))
    have h2 := zeros (i := w) h1y.symm
    rw [if_neg (fun h => hy (h.symm.trans hxw)), G.symm w y] at h2
    omega
  have l1 := hlost u₁ hx1
  have l2 := hlost u₂ hx2
  have g1 := ha w u₁ h1w.symm
  have g2 := ha w u₂ h2w.symm
  have g3 := ha u₁ u₂ h12
  have t := triangle_le L.lost h1w.symm h2w.symm h12
  have h1 := hno u₁ (ones (j := u₂) (hx1.trans hx2.symm) (by omega))
  have h2 := zeros (i := u₁) hwy
  rw [if_pos (hx1.trans hxw.symm), if_neg (fun h => hy (h.symm.trans hx1)), L.lost.symm u₁ w] at h2
  have g4 := ha u₁ y h1y
  by_cases hwo : w = o
  · have := hb u₁ y h1y h1o (fun h => hwy (hwo.trans h.symm)); omega
  · have := hb w u₁ h1w.symm hwo h1o; omega

/-- The covering pairs `{0, 1}, {2, 3}, …` and, for an odd number of agents, `{d, d + 1}`. -/
def link (d i j : ℕ) : Prop := j = i + 1 ∧ (i % 2 = 0 ∨ i = d)

instance (d i j : ℕ) : Decidable (link d i j) := by unfold link; infer_instance

/-- The construction of Theorem 6.2. -/
def dense (d s e : ℕ) : Comparisons (d + 2) where
  count i j := if i = j then 0 else if link d i j ∨ link d j i then 2 * s + e
    else if i = 0 ∨ j = 0 then s else s + e
  symm i j := by simp only [eq_comm (a := i), or_comm]
  diag i := by simp

lemma sum_even (k : ℕ) : ∑ i ∈ range k, (if i % 2 = 0 then 1 else 0) = (k + 1) / 2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Finset.sum_range_succ, ih]; split_ifs <;> omega

lemma sum_link {d : ℕ} : ∑ i : Fin (d + 2), ∑ j : Fin (d + 2), (if link d i j then 1 else 0)
    = (d + 3) / 2 := by
  have h1 : ∀ i : Fin (d + 2), ∑ j : Fin (d + 2), (if link d i j then 1 else 0)
      = if (i : ℕ) < d + 1 ∧ ((i : ℕ) % 2 = 0 ∨ (i : ℕ) = d) then 1 else 0 := by
    intro i
    by_cases hi : (i : ℕ) < d + 1
    · rw [Finset.sum_eq_single (⟨i + 1, by omega⟩ : Fin (d + 2))]
      · simp [link, hi]
      · intro j _ hj
        rw [if_neg]
        rintro ⟨h, -⟩
        exact hj (Fin.ext h)
      · simp
    · rw [if_neg (by tauto)]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [if_neg]
      rintro ⟨h, -⟩
      omega
  simp only [h1]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < d + 1 ∧ (i % 2 = 0 ∨ i = d) then 1 else 0),
    Finset.sum_range_succ, Finset.sum_range_succ]
  have h2 : ∑ i ∈ range d, (if i < d + 1 ∧ (i % 2 = 0 ∨ i = d) then 1 else 0)
      = ∑ i ∈ range d, (if i % 2 = 0 then 1 else 0) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    congr 1
    simp only [eq_iff_iff]
    omega
  rw [h2, sum_even]
  simp
  omega

lemma dense_size {d s e : ℕ} (hd : 2 ≤ d) :
    2 * (dense d s e).size + 2 * e * d
      = (s + e) * ((d + 2) * (d + 1)) + 2 * s * ((d + 3) / 2) := by
  have h := two_mul_size (dense d s e)
  unfold E at h
  have key : ∀ i j : Fin (d + 2), (dense d s e).count i j + (if i = j then s + e else 0)
      + e * (if i = 0 then 1 else 0) + e * (if j = 0 then 1 else 0)
      = (s + e) + s * (if link d i j then 1 else 0) + s * (if link d j i then 1 else 0)
        + e * (if i = 0 then if j = 1 then 1 else 0 else 0)
        + e * (if j = 0 then if i = 1 then 1 else 0 else 0)
        + e * (if i = 0 then if j = 0 then 2 else 0 else 0) := by
    intro i j
    have v0 : ((0 : Fin (d + 2)) : ℕ) = 0 := rfl
    have v1 : ((1 : Fin (d + 2)) : ℕ) = 1 := by simp
    simp only [dense, link, Fin.ext_iff, v0, v1]
    split_ifs <;> omega
  have hs := Finset.sum_congr (rfl : (univ : Finset (Fin (d + 2))) = univ) fun i _ =>
    Finset.sum_congr (rfl : (univ : Finset (Fin (d + 2))) = univ) fun j _ => key i j
  have h2 : ∑ i : Fin (d + 2), ∑ j : Fin (d + 2), (if link d j i then 1 else 0)
      = (d + 3) / 2 := by rw [Finset.sum_comm]; exact sum_link
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h, h2, sum_link] at hs
  simp at hs
  nlinarith

lemma dense_is_exact {d f s e : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s) (he : e ≤ 1)
    (hf : f + 1 = 2 * s + e) : Exact d f (dense d s e) := by
  refine dense_exact hd hs he hf 0 ?_ ?_ ?_
  · intro i j hij
    simp only [dense, hij, if_false]; split_ifs <;> omega
  · intro i j hij hi hj
    simp only [dense, hij, hi, hj, if_false, or_false]; split_ifs <;> omega
  · intro i
    have hi := i.2
    obtain ⟨j, hj, h⟩ : ∃ j : Fin (d + 2), j ≠ i ∧ (link d i j ∨ link d j i) := by
      by_cases h1 : (i : ℕ) < d + 1 ∧ ((i : ℕ) % 2 = 0 ∨ (i : ℕ) = d)
      · exact ⟨⟨i + 1, by omega⟩, by simp [Fin.ext_iff], Or.inl ⟨rfl, h1.2⟩⟩
      · refine ⟨⟨i - 1, by omega⟩, by simp only [ne_eq, Fin.ext_iff]; omega, Or.inr ⟨?_, ?_⟩⟩
        · simp only; omega
        · simp only; omega
    refine ⟨j, hj, ?_⟩
    simp only [dense, hj.symm, h, if_false, if_true]
    exact le_rfl

/-! ### Theorem 6.2 -/

lemma cost_spec {d f s e : ℕ} (he : e ≤ 1) (hf : f + 1 = 2 * s + e) :
    2 * cost d f + 2 * e * d = (s + e) * ((d + 2) * (d + 1)) + 2 * s * ((d + 3) / 2) := by
  obtain ⟨N, hN⟩ : ∃ N, (d + 2) * (d + 1) = 2 * N := by
    obtain ⟨k, hk⟩ := Nat.even_mul_succ_self (d + 1)
    exact ⟨k, by linarith⟩
  have hNd : d ≤ N := by nlinarith
  unfold cost
  simp only [hN, Nat.mul_div_cancel_left N (by norm_num : 0 < 2)]
  interval_cases e
  · have h1 : f % 2 = 1 := by omega
    have h2 : (f + 1) / 2 = s := by omega
    simp only [h1, h2, if_true]; ring
  · have h1 : ¬ f % 2 = 1 := by omega
    have h2 : f / 2 = s := by omega
    simp only [h1, h2, if_false]
    have h3 : d ≤ (s + 1) * N + s * ((d + 3) / 2) := by nlinarith [Nat.zero_le (s * ((d + 3) / 2))]
    have h4 := Nat.sub_add_cancel h3
    nlinarith

/-- **Theorem 6.2.** For `n = d + 2` agents, `d ≥ 2` labels and `f ≥ 1` silent losses the least
number of results is `cost d f`. -/
theorem isLeast_cost {d f : ℕ} (hd : 2 ≤ d) (hf : 1 ≤ f) :
    IsLeast {k | ∃ G : Comparisons (d + 2), Exact d f G ∧ G.size = k} (cost d f) := by
  obtain ⟨s, e, he, hs, hse⟩ : ∃ s e, e ≤ 1 ∧ 1 ≤ s ∧ f + 1 = 2 * s + e :=
    ⟨(f + 1) / 2, (f + 1) % 2, by omega, by omega, by omega⟩
  have hc := cost_spec (d := d) he hse
  refine ⟨⟨dense d s e, dense_is_exact hd hs he hse, ?_⟩, ?_⟩
  · have := dense_size (s := s) (e := e) hd
    omega
  · rintro _ ⟨G, hG, rfl⟩
    have := lowerSurplusTwo hd he hse hG
    omega

theorem M_eq_cost {d f : ℕ} (hd : 2 ≤ d) (hf : 1 ≤ f) : M (d + 2) d f = cost d f :=
  (isLeast_cost hd hf).csInf_eq

/-- **Theorem 6.2 for decision rules.** -/
theorem isLeast_cost_protocol {d f : ℕ} (hd : 2 ≤ d) (hf : 1 ≤ f) :
    IsLeast {k | ∃ G : Comparisons (d + 2), (equality d (by omega) G).Solvable f ∧
      Fintype.card G.Test = k} (cost d f) := by
  have := isLeast_cost hd hf
  simpa only [solvable_iff_exact hd (by omega : 2 ≤ d + 2), Comparisons.card_test] using this

/-- Small values of Theorem 6.2. -/
example : [cost 2 1, cost 3 1, cost 4 1, cost 5 1, cost 6 1, cost 10 1] = [8, 13, 18, 25, 32, 72] ∧
    [cost 2 2, cost 3 2, cost 4 2, cost 5 2, cost 6 2, cost 10 2] = [12, 20, 29, 41, 54, 128] ∧
    [cost 2 3, cost 3 3, cost 4 3, cost 5 3, cost 6 3, cost 10 3] = [16, 26, 36, 50, 64, 144] := by
  decide

end ExactDiagnosis
