import ExactDiagnosis.Attach
import ExactDiagnosis.SurplusTwo

/-!
# The criterion (*) of Theorem 3.2 and the case of five agents

* `exact_iff`: `Exact d f G` holds iff for every labeling that is not constant and every set `H` of agents the
  equal pairs that touch `H` have at least `f + 1` results, or some agent outside `H` has at least `f + 1` results
  on its unequal pairs and its pairs with `H`. No loss occurs in this condition.
* `exact_iff_sufficient`: the same for the weights `count / (f + 1)`; the budget disappears from the condition.
* `M_five`: `M(5, 2, f) = ⌈14 (f + 1) / 3⌉` for every `f`.
-/

open Finset

namespace ExactDiagnosis

variable {n d f : ℕ}

/-! ### Definitions -/

/-- Results of the equal pairs that touch `H`; every pair is counted once. -/
def lostWeight (G : Comparisons n) (x : Fin n → Fin d) (H : Finset (Fin n)) : ℕ :=
  ∑ i, ∑ j, if i < j then (if x i = x j ∧ (i ∈ H ∨ j ∈ H) then G.count i j else 0) else 0

/-- Results of the unequal pairs of `i` and of its pairs with `H`. -/
def seenWeight (G : Comparisons n) (x : Fin n → Fin d) (H : Finset (Fin n)) (i : Fin n) : ℕ :=
  ∑ j, if x i ≠ x j ∨ j ∈ H then G.count i j else 0

/-- Condition (*) with the threshold `t`. -/
def Star (d t : ℕ) (G : Comparisons n) : Prop :=
  ∀ x : Fin n → Fin d, (∃ i j, x i ≠ x j) → ∀ H : Finset (Fin n),
    t ≤ lostWeight G x H ∨ ∃ i, i ∉ H ∧ t ≤ seenWeight G x H i

/-- Condition (*) for rational weights, threshold 1. -/
def Sufficient (d : ℕ) (w : Fin n → Fin n → ℚ) : Prop :=
  ∀ x : Fin n → Fin d, (∃ i j, x i ≠ x j) → ∀ H : Finset (Fin n),
    1 ≤ (∑ i, ∑ j, if i < j then (if x i = x j ∧ (i ∈ H ∨ j ∈ H) then w i j else 0) else 0) ∨
      ∃ i, i ∉ H ∧ 1 ≤ ∑ j, if x i ≠ x j ∨ j ∈ H then w i j else 0

/-! ### The criterion -/

/-- The loss of all equal pairs that touch `H`. -/
def touchLoss (G : Comparisons n) (x : Fin n → Fin d) (H : Finset (Fin n)) (h : lostWeight G x H ≤ f) :
    Loss G f where
  lost :=
    { count := fun i j => if x i = x j ∧ (i ∈ H ∨ j ∈ H) then G.count i j else 0
      symm := fun i j => by
        rw [G.symm i j]
        exact if_congr (by rw [eq_comm, or_comm]) rfl rfl
      diag := fun i => by simp [G.diag] }
  le := fun i j => by dsimp only; split_ifs <;> simp
  size_le := h

theorem exact_iff (G : Comparisons n) : Exact d f G ↔ Star d (f + 1) G := by
  constructor
  · intro h x hx H
    by_contra hc
    push_neg at hc
    obtain ⟨h1, h2⟩ := hc
    obtain ⟨i, ho, hz⟩ := h x hx (touchLoss G x H (by omega))
    by_cases hi : i ∈ H
    · have : onesAt G x (touchLoss G x H (f := f) (by omega)) i = 0 :=
        Finset.sum_eq_zero fun j _ => by by_cases hj : x i = x j <;> simp [touchLoss, hi, hj]
      omega
    · have h3 : zerosAt G x (touchLoss G x H (f := f) (by omega)) i = seenWeight G x H i :=
        Finset.sum_congr rfl fun j _ => by
          by_cases hj : x i = x j <;> by_cases hk : j ∈ H <;> simp [touchLoss, hi, hj, hk]
      have := h2 i hi
      omega
  · intro h x hx L
    by_contra hc
    push_neg at hc
    set H := univ.filter fun i => f + 1 ≤ zerosAt G x L i with hH
    have key : ∀ i ∈ H, ∀ j, x i = x j → G.count i j ≤ L.lost.count i j := by
      intro i hi j hj
      have h1 : onesAt G x L i = 0 := by
        by_contra h0
        have h2 := hc i (by omega)
        have h3 := (Finset.mem_filter.1 hi).2
        omega
      have h2 := (Finset.sum_eq_zero_iff.1 h1) j (mem_univ j)
      rw [if_pos hj] at h2
      omega
    have key' : ∀ i j, x i = x j → (i ∈ H ∨ j ∈ H) → G.count i j ≤ L.lost.count i j := by
      rintro i j hj (hi | hi)
      · exact key i hi j hj
      · rw [G.symm, L.lost.symm]; exact key j hi i hj.symm
    rcases h x hx H with h1 | ⟨i, hi, h1⟩
    · have h2 : lostWeight G x H ≤ L.lost.size :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          by_cases hij : i < j
          · rw [if_pos hij, if_pos hij]
            split_ifs with hk
            · exact key' i j hk.1 hk.2
            · exact Nat.zero_le _
          · simp [hij]
      have := L.size_le
      omega
    · have h2 : seenWeight G x H i ≤ zerosAt G x L i :=
        Finset.sum_le_sum fun j _ => by
          by_cases hj : x i = x j
          · rw [if_pos hj]
            split_ifs with hk
            · exact key' i j hj (Or.inr (hk.resolve_left (by simp [hj])))
            · exact Nat.zero_le _
          · simp [hj]
      exact hi (Finset.mem_filter.2 ⟨mem_univ i, h1.trans h2⟩)

/-- One condition for all budgets: `G` is exact for `f` losses iff the weights `count / (f + 1)` are sufficient. -/
theorem exact_iff_sufficient (G : Comparisons n) :
    Exact d f G ↔ Sufficient d fun i j => (G.count i j : ℚ) / (f + 1) := by
  have hf : (0 : ℚ) < f + 1 := by positivity
  rw [exact_iff]
  refine forall_congr' fun x => imp_congr_right fun _ => forall_congr' fun H => or_congr ?_ ?_
  · have : (∑ i, ∑ j, if i < j then (if x i = x j ∧ (i ∈ H ∨ j ∈ H) then (G.count i j : ℚ) / (f + 1) else 0) else 0)
        = (lostWeight G x H : ℚ) / (f + 1) := by
      unfold lostWeight
      push_cast
      simp only [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    rw [this, le_div_iff₀ hf, one_mul]
    exact_mod_cast Iff.rfl
  · refine exists_congr fun i => and_congr_right fun _ => ?_
    have : (∑ j, if x i ≠ x j ∨ j ∈ H then (G.count i j : ℚ) / (f + 1) else 0)
        = (seenWeight G x H i : ℚ) / (f + 1) := by
      unfold seenWeight
      push_cast
      simp only [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    rw [this, le_div_iff₀ hf, one_mul]
    exact_mod_cast Iff.rfl

/-! ### Five agents, two labels: the construction -/

/-- `q` copies of `A` and one copy of `B`. -/
def combine (q : ℕ) (A B : Comparisons n) : Comparisons n where
  count i j := q * A.count i j + B.count i j
  symm i j := by rw [A.symm, B.symm]
  diag i := by simp [A.diag, B.diag]

lemma lostWeight_combine (q : ℕ) (A B : Comparisons n) (x : Fin n → Fin d) (H : Finset (Fin n)) :
    lostWeight (combine q A B) x H = q * lostWeight A x H + lostWeight B x H := by
  simp only [lostWeight, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp [combine]

lemma seenWeight_combine (q : ℕ) (A B : Comparisons n) (x : Fin n → Fin d) (H : Finset (Fin n)) (i : Fin n) :
    seenWeight (combine q A B) x H i = q * seenWeight A x H i + seenWeight B x H i := by
  simp only [seenWeight, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp [combine]

/-- Multiplicities of the pairs 01, 02, 34, 03, 04, 12, 13. -/
def five (a b c d e g h : ℕ) : Comparisons 5 where
  count i j := (!![0, a, b, d, e; a, 0, g, h, 0; b, g, 0, 0, 0; d, h, 0, 0, c; e, 0, 0, c, 0] : Matrix _ _ ℕ) i j
  symm i j := by fin_cases i <;> fin_cases j <;> rfl
  diag i := by fin_cases i <;> rfl

def fiveBase : Comparisons 5 := five 3 3 3 2 1 1 1

def fiveRest : ℕ → Comparisons 5
  | 0 => five 0 0 0 0 0 0 0
  | 1 => five 1 1 1 1 0 0 1
  | _ => five 2 2 2 1 1 1 1

/-- One alternative of (*) serves the base and the rest at the same time. All 1024 pairs `(x, H)` for each `r`. -/
lemma five_common : ∀ r : Fin 3, ∀ x : Fin 5 → Fin 2, (∃ i j, x i ≠ x j) → ∀ H : Finset (Fin 5),
    (3 ≤ lostWeight fiveBase x H ∧ (r : ℕ) ≤ lostWeight (fiveRest r) x H) ∨
      ∃ i, i ∉ H ∧ 3 ≤ seenWeight fiveBase x H i ∧ (r : ℕ) ≤ seenWeight (fiveRest r) x H i := by
  decide +kernel

lemma five_exact {q : ℕ} (r : Fin 3) (hf : f + 1 = 3 * q + r) : Exact 2 f (combine q fiveBase (fiveRest r)) := by
  rw [exact_iff]
  intro x hx H
  rcases five_common r x hx H with ⟨h1, h2⟩ | ⟨i, hi, h1, h2⟩
  · left
    rw [lostWeight_combine]
    have := Nat.mul_le_mul_left q h1
    omega
  · refine Or.inr ⟨i, hi, ?_⟩
    rw [seenWeight_combine]
    have := Nat.mul_le_mul_left q h1
    omega

lemma five_size (q : ℕ) (r : Fin 3) :
    (combine q fiveBase (fiveRest r)).size = 14 * q + (14 * r + 2) / 3 := by
  fin_cases r <;> simp [Comparisons.size, combine, fiveBase, fiveRest, five, Fin.sum_univ_five] <;> ring

/-! ### Five agents, two labels: the lower bound -/

/-- The same comparisons under other names of the agents. -/
def relabel (G : Comparisons n) (σ : Equiv.Perm (Fin n)) : Comparisons n where
  count i j := G.count (σ i) (σ j)
  symm _ _ := G.symm _ _
  diag _ := G.diag _

lemma relabel_size (G : Comparisons n) (σ : Equiv.Perm (Fin n)) : (relabel G σ).size = G.size := by
  have h1 := two_mul_size G
  have h2 := two_mul_size (relabel G σ)
  have h3 : E (relabel G σ).count univ univ = E G.count univ univ := by
    unfold E relabel
    rw [← Equiv.sum_comp σ fun i => ∑ j, G.count i j]
    exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ fun j => G.count (σ i) j
  omega

lemma Exact.relabel {G : Comparisons n} (h : Exact d f G) (σ : Equiv.Perm (Fin n)) :
    Exact d f (relabel G σ) := by
  rintro x ⟨i, j, hij⟩ L
  let K : Loss G f :=
    { lost := ExactDiagnosis.relabel L.lost σ.symm
      le := fun a b => by simpa [ExactDiagnosis.relabel] using L.le (σ.symm a) (σ.symm b)
      size_le := by rw [relabel_size]; exact L.size_le }
  obtain ⟨v, h1, h2⟩ := h (x ∘ σ.symm) ⟨σ i, σ j, by simpa using hij⟩ K
  refine ⟨σ.symm v, h1.trans (le_of_eq ?_), h2.trans (le_of_eq ?_)⟩
  · unfold onesAt
    rw [← Equiv.sum_comp σ]
    simp [K, ExactDiagnosis.relabel]
  · unfold zerosAt
    rw [← Equiv.sum_comp σ]
    simp [K, ExactDiagnosis.relabel]

/-- Every agent has a pair with at least `t` results: take the labeling that singles it out and `H = {v}`. -/
lemma Star.heavy_pair {t : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) {G : Comparisons n} (h : Star d t G) (v : Fin n) :
    ∃ i, i ≠ v ∧ t ≤ G.count v i := by
  let a : Fin d := ⟨0, by omega⟩
  let b : Fin d := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a, b]
  obtain ⟨u, hu⟩ : ∃ u, u ≠ v := by
    haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
    exact exists_ne v
  rcases h (fun i => if i = v then a else b) ⟨v, u, by simp [hu, hab]⟩ {v} with h1 | ⟨i, hi, h1⟩
  · have h0 : lostWeight G (fun i => if i = v then a else b) {v} = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      by_cases hi : i = v <;> by_cases hj : j = v <;> simp [hi, hj, hab, hab.symm]
    exact ⟨u, hu, by omega⟩
  · have hi : i ≠ v := by simpa using hi
    refine ⟨i, hi, h1.trans ?_⟩
    unfold seenWeight
    rw [Finset.sum_eq_single v]
    · simp [hi, hab.symm, G.symm]
    · intro j _ hj; simp [hi, hj]
    · simp

set_option maxHeartbeats 1000000 in
/-- The tree of cases of the certificate for `c(5, 2)`: a star of two heavy pairs and one more heavy pair. -/
lemma five_lower_core {t : ℕ} {G : Comparisons 5} (h : Star 2 t G) (h01 : t ≤ G.count 0 1)
    (h02 : t ≤ G.count 0 2) (h34 : t ≤ G.count 3 4) : 14 * t ≤ 3 * G.size := by
  have e1 := h ![0, 1, 1, 0, 1] ⟨0, 1, by decide⟩ univ
  have e2 := h ![0, 1, 1, 1, 0] ⟨0, 1, by decide⟩ univ
  have e3 := h ![0, 0, 0, 0, 1] ⟨0, 4, by decide⟩ {3, 4}
  have e4 := h ![0, 0, 0, 1, 0] ⟨0, 3, by decide⟩ {3, 4}
  have e5 := h ![0, 1, 1, 1, 1] ⟨0, 1, by decide⟩ {0, 1, 2}
  have e6 := h ![0, 1, 1, 0, 0] ⟨0, 1, by decide⟩ {0, 1, 2}
  simp only [Fin.exists_fin_succ, lostWeight, seenWeight, Comparisons.size, Fin.sum_univ_five] at *
  have s10 := G.symm 1 0
  have s20 := G.symm 2 0
  have s30 := G.symm 3 0
  have s40 := G.symm 4 0
  have s21 := G.symm 2 1
  have s31 := G.symm 3 1
  have s41 := G.symm 4 1
  have s32 := G.symm 3 2
  have s42 := G.symm 4 2
  have s43 := G.symm 4 3
  simp [G.diag, s10, s20, s30, s40, s21, s31, s41, s32, s42, s43] at *
  omega

/-- The other root case: one agent has heavy pairs with all others. -/
lemma five_lower_star {t : ℕ} {G : Comparisons 5} (h : Star 2 t G) (h0 : ∀ v, v ≠ 0 → t ≤ G.count 0 v) :
    14 * t ≤ 3 * G.size := by
  have e := h ![0, 1, 1, 1, 1] ⟨0, 1, by decide⟩ univ
  have h1 := h0 1 (by decide)
  have h2 := h0 2 (by decide)
  have h3 := h0 3 (by decide)
  have h4 := h0 4 (by decide)
  simp [lostWeight, seenWeight, Comparisons.size, Fin.sum_univ_five] at *
  omega

lemma injective5 : ∀ a b c d k : Fin 5, (d ≠ a ∧ d ≠ b) → (c ≠ a ∧ c ≠ b ∧ c ≠ d) →
    (k ≠ a ∧ k ≠ b ∧ k ≠ d ∧ k ≠ c) → a < b → Function.Injective ![d, c, k, a, b] := by
  decide +kernel

theorem size_ge_five {G : Comparisons 5} (h : Exact 2 f G) : 14 * (f + 1) ≤ 3 * G.size := by
  choose g hg using ((exact_iff G).1 h).heavy_pair le_rfl (by omega)
  have hcov : ∀ {a b}, cov ![g 0, g 1, g 2, g 3, g 4] a b → f + 1 ≤ G.count a b := by
    have hv : ![g 0, g 1, g 2, g 3, g 4] = g := by ext i; fin_cases i <;> rfl
    rintro a b hab
    rw [hv] at hab
    rcases hab with rfl | rfl
    · exact (hg a).2
    · rw [G.symm]; exact (hg b).2
  rcases cover5 (g 0) (g 1) (g 2) (g 3) (g 4) (hg 0).1 (hg 1).1 (hg 2).1 (hg 3).1 (hg 4).1 with
    ⟨a, ha⟩ | ⟨a, b, ⟨hab, h1⟩, d, hd, c, ⟨c1, c2, c3, h2⟩, k, k1, k2, k3, k4, h3⟩
  · rw [← relabel_size G (Equiv.swap 0 a)]
    refine five_lower_star ((exact_iff _).1 (h.relabel _)) fun v hv => ?_
    have h4 : Equiv.swap 0 a v ≠ a := fun hc => hv (by
      rw [← Equiv.swap_apply_left 0 a] at hc
      exact (Equiv.swap 0 a).injective hc)
    simpa [relabel] using hcov (ha _ h4)
  · let σ := Equiv.ofBijective _ (Finite.injective_iff_bijective.1
      (injective5 a b c d k hd ⟨c1, c2, c3⟩ ⟨k1, k2, k3, k4⟩ hab))
    rw [← relabel_size G σ]
    exact five_lower_core ((exact_iff _).1 (h.relabel σ)) (hcov h2) (hcov h3) (hcov h1)

/-- `M(5, 2, f) = ⌈14 (f + 1) / 3⌉` for every `f`. -/
theorem M_five (f : ℕ) : M 5 2 f = (14 * (f + 1) + 2) / 3 := by
  have hf : f + 1 = 3 * ((f + 1) / 3) + ((⟨(f + 1) % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) : ℕ) := by
    simp only; omega
  have hE := five_exact _ hf
  refine le_antisymm ?_ ?_
  · have h1 := M_le hE
    rw [five_size] at h1
    simp only at h1
    omega
  · obtain ⟨G, hG, he⟩ := Nat.sInf_mem (s := {k | ∃ G : Comparisons 5, Exact 2 f G ∧ G.size = k}) ⟨_, _, hE, rfl⟩
    have h1 := size_ge_five hG
    rw [he] at h1
    change 14 * (f + 1) ≤ 3 * M 5 2 f at h1
    omega

end ExactDiagnosis
