import ExactDiagnosis.Uniform

/-!
# Lemma 3.3(e): gluing, and what it says about the coefficient of `n`

Two exact graphs with one common agent form an exact graph (`Exact.glue`). So one exact graph with
fewer than `(f + 1)(n - 1)` results would lower the coefficient of `n` (`M_glue_iterate`), and the
coefficient is `f + 1` iff there is no such graph. `without_loss_false` refutes a stronger
statement in which no result is lost. `M_two_labels_le` bounds the cost for two labels and every budget.
-/

open Finset

namespace ExactDiagnosis

/-! ### Gluing -/

section Glue

variable {n a b : ℕ}

/-- The results of `G` for the agents `ι p`. -/
def push (ι : Fin a → Fin n) (G : Comparisons a) (i j : Fin n) : ℕ :=
  ∑ p, ∑ q, if ι p = i ∧ ι q = j then G.count p q else 0

lemma push_symm (ι : Fin a → Fin n) (G : Comparisons a) (i j : Fin n) :
    push ι G i j = push ι G j i := by
  unfold push
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [G.symm]; simp only [and_comm]

lemma push_apply {ι : Fin a → Fin n} (hι : Function.Injective ι) (G : Comparisons a) (p q : Fin a) :
    push ι G (ι p) (ι q) = G.count p q := by
  unfold push
  rw [Finset.sum_eq_single p, Finset.sum_eq_single q]
  · simp
  · intro j _ hj; simp [hι.eq_iff, hj]
  · simp
  · intro i _ hi; exact Finset.sum_eq_zero fun j _ => by simp [hι.eq_iff, hi]
  · simp

lemma push_diag {ι : Fin a → Fin n} (hι : Function.Injective ι) (G : Comparisons a) (i : Fin n) :
    push ι G i i = 0 := by
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
  split_ifs with h
  · rw [hι (h.1.trans h.2.symm), G.diag]
  · rfl

lemma push_total (ι : Fin a → Fin n) (G : Comparisons a) :
    ∑ i, ∑ j, push ι G i j = 2 * G.size := by
  rw [← two_mul_size]
  unfold push E
  calc ∑ i, ∑ j, ∑ p, ∑ q, (if ι p = i ∧ ι q = j then G.count p q else 0)
      = ∑ p, ∑ q, ∑ i, ∑ j, (if ι p = i ∧ ι q = j then G.count p q else 0) := by
        simp only [Finset.sum_comm (s := (univ : Finset (Fin n))) (t := (univ : Finset (Fin a)))]
    _ = ∑ p, ∑ q, G.count p q := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        simp [ite_and]

/-- The union of two graphs on agents `ι p` and `κ q`. -/
def glue {ι : Fin a → Fin n} {κ : Fin b → Fin n} (hι : Function.Injective ι)
    (hκ : Function.Injective κ) (G : Comparisons a) (H : Comparisons b) : Comparisons n where
  count i j := push ι G i j + push κ H i j
  symm i j := by rw [push_symm ι, push_symm κ]
  diag i := by rw [push_diag hι, push_diag hκ]

lemma glue_size {ι : Fin a → Fin n} {κ : Fin b → Fin n} (hι : Function.Injective ι)
    (hκ : Function.Injective κ) (G : Comparisons a) (H : Comparisons b) :
    (glue hι hκ G H).size = G.size + H.size := by
  have h := two_mul_size (glue hι hκ G H)
  unfold E at h
  simp only [glue, Finset.sum_add_distrib, push_total] at h
  change _ = 2 * (glue hι hκ G H).size at h
  omega

/-- The witness of an exact part is a witness of the whole. -/
lemma part_witness {d f : ℕ} {ι : Fin a → Fin n} (hι : Function.Injective ι)
    {G : Comparisons a} (h : Exact d f G) {U : Comparisons n}
    (hU : ∀ p q, U.count (ι p) (ι q) = G.count p q) {x : Fin n → Fin d}
    (hx : ∃ p q, x (ι p) ≠ x (ι q)) (L : Loss U f) :
    ∃ i, 1 ≤ onesAt U x L i ∧ f + 1 ≤ zerosAt U x L i := by
  let L' : Loss G f :=
    { lost := ⟨fun p q => L.lost.count (ι p) (ι q), fun _ _ => L.lost.symm _ _,
        fun _ => L.lost.diag _⟩
      le := fun p q => (L.le _ _).trans (hU p q).le
      size_le := by
        refine le_trans ?_ L.size_le
        have h1 := two_mul_size L.lost
        rw [← Nat.mul_le_mul_left_iff (by norm_num : 0 < 2), ← h1, ← two_mul_size]
        unfold E
        calc ∑ p, ∑ q, L.lost.count (ι p) (ι q)
            ≤ ∑ p, ∑ j, L.lost.count (ι p) j := Finset.sum_le_sum fun p _ => by
              rw [← Finset.sum_image (f := fun j => L.lost.count (ι p) j) fun _ _ _ _ h => hι h]
              exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
          _ ≤ ∑ i, ∑ j, L.lost.count i j := by
              rw [← Finset.sum_image (f := fun i => ∑ j, L.lost.count i j) fun _ _ _ _ h => hι h]
              exact Finset.sum_le_sum_of_subset (Finset.subset_univ _) }
  obtain ⟨p, h1, h2⟩ := h (fun p => x (ι p)) hx L'
  have mono : ∀ g : Fin n → ℕ, ∑ q, g (ι q) ≤ ∑ j, g j := fun g => by
    rw [← Finset.sum_image (f := g) fun _ _ _ _ h => hι h]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  refine ⟨ι p, h1.trans ?_, h2.trans ?_⟩
  · refine le_trans (le_of_eq ?_) (mono _)
    exact Finset.sum_congr rfl fun q _ => by simp only [L', hU]
  · refine le_trans (le_of_eq ?_) (mono _)
    exact Finset.sum_congr rfl fun q _ => by simp only [L', hU]

/-- **Gluing.** Two exact graphs with exactly one common agent give an exact graph. -/
theorem Exact.glue {d f : ℕ} {ι : Fin a → Fin n} {κ : Fin b → Fin n}
    (hι : Function.Injective ι) (hκ : Function.Injective κ)
    (cover : ∀ i, (∃ p, ι p = i) ∨ ∃ q, κ q = i) {p₀ : Fin a} {q₀ : Fin b}
    (common : ∀ p q, ι p = κ q ↔ p = p₀ ∧ q = q₀)
    {G : Comparisons a} {H : Comparisons b} (hG : Exact d f G) (hH : Exact d f H) :
    Exact d f (ExactDiagnosis.glue hι hκ G H) := by
  have zero : ∀ p q, push κ H (ι p) (ι q) = 0 := by
    intro p q
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
    split_ifs with h
    · rw [((common p r).1 h.1.symm).2, ((common q s).1 h.2.symm).2, H.diag]
    · rfl
  have zero' : ∀ r s, push ι G (κ r) (κ s) = 0 := by
    intro r s
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
    split_ifs with h
    · rw [((common p r).1 h.1).1, ((common q s).1 h.2).1, G.diag]
    · rfl
  intro x hx L
  by_cases h1 : ∃ p q, x (ι p) ≠ x (ι q)
  · exact part_witness hι hG (fun p q => by simp [ExactDiagnosis.glue, push_apply hι, zero]) h1 L
  by_cases h2 : ∃ p q, x (κ p) ≠ x (κ q)
  · exact part_witness hκ hH (fun p q => by simp [ExactDiagnosis.glue, push_apply hκ, zero']) h2 L
  push_neg at h1 h2
  have hc : ι p₀ = κ q₀ := (common p₀ q₀).2 ⟨rfl, rfl⟩
  have all : ∀ i, x i = x (ι p₀) := by
    intro i
    rcases cover i with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · exact h1 p p₀
    · rw [hc]; exact h2 q q₀
  obtain ⟨i, j, hij⟩ := hx
  exact absurd ((all i).trans (all j).symm) hij

end Glue

/-- Exact graphs on `a + 1` and `b + 1` agents give one on `a + b + 1` agents. -/
theorem exists_glue {d f a b : ℕ} {G : Comparisons (a + 1)} {H : Comparisons (b + 1)}
    (hG : Exact d f G) (hH : Exact d f H) :
    ∃ U : Comparisons (a + b + 1), Exact d f U ∧ U.size = G.size + H.size := by
  let ι : Fin (a + 1) → Fin (a + b + 1) := fun p => ⟨p, by omega⟩
  let κ : Fin (b + 1) → Fin (a + b + 1) := fun q => ⟨a + q, by omega⟩
  have hι : Function.Injective ι := fun p q h => by
    simp only [ι, Fin.mk.injEq] at h; exact Fin.ext h
  have hκ : Function.Injective κ := fun p q h => by
    simp only [κ, Fin.mk.injEq] at h; exact Fin.ext (by omega)
  refine ⟨glue hι hκ G H, Exact.glue hι hκ ?_ (p₀ := Fin.last a) (q₀ := 0) ?_ hG hH,
    glue_size hι hκ G H⟩
  · intro i
    by_cases h : i.val ≤ a
    · exact Or.inl ⟨⟨i, by omega⟩, rfl⟩
    · exact Or.inr ⟨⟨i - a, by omega⟩, Fin.ext (by simp only [κ]; omega)⟩
  · intro p q
    simp only [ι, κ, Fin.ext_iff, Fin.val_last, Fin.val_zero]
    omega

/-- **Repeated gluing.** `q` copies of one exact graph on `m + 1` agents:
`M(q m + 1, d, f) ≤ q size`. One graph with `size < (f + 1) m` makes the coefficient of `n`
smaller than `f + 1`. -/
theorem M_glue_iterate {d f m q : ℕ} (hq : 1 ≤ q) {G : Comparisons (m + 1)} (hG : Exact d f G) :
    M (q * m + 1) d f ≤ q * G.size := by
  suffices h : ∃ U : Comparisons (q * m + 1), Exact d f U ∧ U.size = q * G.size by
    obtain ⟨U, hU, hs⟩ := h
    exact hs ▸ M_le hU
  induction q, hq using Nat.le_induction with
  | base => rw [one_mul, one_mul]; exact ⟨G, hG, rfl⟩
  | succ q _ ih =>
    obtain ⟨U, hU, hs⟩ := ih
    obtain ⟨V, hV, hs'⟩ := exists_glue hU hG
    rw [show (q + 1) * m + 1 = q * m + m + 1 by ring]
    exact ⟨V, hV, by rw [hs', hs]; ring⟩

/-! ### A stronger statement without losses is false -/

/-- Fifteen results on six agents. -/
def fifteen (a b : ℕ) : ℕ :=
  match a, b with
  | 0, 1 | 2, 4 | 3, 5 => 3
  | 2, 5 => 2
  | 0, 3 | 0, 4 | 0, 5 | 1, 2 => 1
  | _, _ => 0

/-- **The statement without losses is false.** For `f = 2`, `n = 6` there are `(f + 1)(n - 1) = 15`
results such that every non-constant labeling has an agent with a one and at least three zeros when
nothing is lost. -/
theorem without_loss_false :
    (∑ i : Fin 6, ∑ j : Fin 6, fifteen i j) = (2 + 1) * (6 - 1) ∧
    ∀ x : Fin 6 → Bool, (∃ i j, x i ≠ x j) → ∃ i,
      1 ≤ ∑ j, (if x i = x j then fifteen i j + fifteen j i else 0) ∧
      3 ≤ ∑ j, (if x i = x j then 0 else fifteen i j + fifteen j i) := by
  constructor <;> decide +kernel

/-! ### Two labels, every budget -/

/-- `c` times the graph of Theorem 5.7 on six agents and `o` further results on six pairs. -/
def six (c o a b : ℕ) : ℕ :=
  match a, b with
  | 0, 1 => c + o
  | 0, 2 => c + o
  | 0, 3 => 2 * c + o
  | 1, 2 => 2 * c + o
  | 1, 4 => c
  | 3, 4 => c + o
  | 3, 5 => c
  | 4, 5 => 2 * c + o
  | _, _ => 0

def sixGraph (c o : ℕ) : Comparisons 6 where
  count i j := six c o i j + six c o j i
  symm i j := add_comm _ _
  diag i := by fin_cases i <;> rfl

lemma sixGraph_size (c o : ℕ) : (sixGraph c o).size = 11 * c + 6 * o := by
  simp [Comparisons.size, sixGraph, Fin.sum_univ_six, six]
  ring

set_option maxHeartbeats 4000000 in
/-- Exact for `f + 1 = 2 c + o`, `o ≤ 1`, `c ≥ 1`. -/
lemma sixGraph_exact {c o f : ℕ} (hc : 1 ≤ c) (ho : o ≤ 1) (hf : f + 1 = 2 * c + o) :
    Exact 2 f (sixGraph c o) := by
  intro x hx L
  have s := L.size_le
  simp [Comparisons.size, Fin.sum_univ_six] at s
  have c01 : (sixGraph c o).count 0 1 = c + o := by simp [sixGraph, six]
  have l01 := L.le 0 1
  have c02 : (sixGraph c o).count 0 2 = c + o := by simp [sixGraph, six]
  have l02 := L.le 0 2
  have c03 : (sixGraph c o).count 0 3 = 2 * c + o := by simp [sixGraph, six]
  have l03 := L.le 0 3
  have c04 : (sixGraph c o).count 0 4 = 0 := by simp [sixGraph, six]
  have l04 := L.le 0 4
  have c05 : (sixGraph c o).count 0 5 = 0 := by simp [sixGraph, six]
  have l05 := L.le 0 5
  have c12 : (sixGraph c o).count 1 2 = 2 * c + o := by simp [sixGraph, six]
  have l12 := L.le 1 2
  have c13 : (sixGraph c o).count 1 3 = 0 := by simp [sixGraph, six]
  have l13 := L.le 1 3
  have c14 : (sixGraph c o).count 1 4 = c := by simp [sixGraph, six]
  have l14 := L.le 1 4
  have c15 : (sixGraph c o).count 1 5 = 0 := by simp [sixGraph, six]
  have l15 := L.le 1 5
  have c23 : (sixGraph c o).count 2 3 = 0 := by simp [sixGraph, six]
  have l23 := L.le 2 3
  have c24 : (sixGraph c o).count 2 4 = 0 := by simp [sixGraph, six]
  have l24 := L.le 2 4
  have c25 : (sixGraph c o).count 2 5 = 0 := by simp [sixGraph, six]
  have l25 := L.le 2 5
  have c34 : (sixGraph c o).count 3 4 = c + o := by simp [sixGraph, six]
  have l34 := L.le 3 4
  have c35 : (sixGraph c o).count 3 5 = c := by simp [sixGraph, six]
  have l35 := L.le 3 5
  have c45 : (sixGraph c o).count 4 5 = 2 * c + o := by simp [sixGraph, six]
  have l45 := L.le 4 5
  have d0 := (sixGraph c o).diag 0
  have e0 := L.lost.diag 0
  have d1 := (sixGraph c o).diag 1
  have e1 := L.lost.diag 1
  have d2 := (sixGraph c o).diag 2
  have e2 := L.lost.diag 2
  have d3 := (sixGraph c o).diag 3
  have e3 := L.lost.diag 3
  have d4 := (sixGraph c o).diag 4
  have e4 := L.lost.diag 4
  have d5 := (sixGraph c o).diag 5
  have e5 := L.lost.diag 5
  have r01 := (sixGraph c o).symm 1 0
  have q01 := L.lost.symm 1 0
  have r02 := (sixGraph c o).symm 2 0
  have q02 := L.lost.symm 2 0
  have r03 := (sixGraph c o).symm 3 0
  have q03 := L.lost.symm 3 0
  have r04 := (sixGraph c o).symm 4 0
  have q04 := L.lost.symm 4 0
  have r05 := (sixGraph c o).symm 5 0
  have q05 := L.lost.symm 5 0
  have r12 := (sixGraph c o).symm 2 1
  have q12 := L.lost.symm 2 1
  have r13 := (sixGraph c o).symm 3 1
  have q13 := L.lost.symm 3 1
  have r14 := (sixGraph c o).symm 4 1
  have q14 := L.lost.symm 4 1
  have r15 := (sixGraph c o).symm 5 1
  have q15 := L.lost.symm 5 1
  have r23 := (sixGraph c o).symm 3 2
  have q23 := L.lost.symm 3 2
  have r24 := (sixGraph c o).symm 4 2
  have q24 := L.lost.symm 4 2
  have r25 := (sixGraph c o).symm 5 2
  have q25 := L.lost.symm 5 2
  have r34 := (sixGraph c o).symm 4 3
  have q34 := L.lost.symm 4 3
  have r35 := (sixGraph c o).symm 5 3
  have q35 := L.lost.symm 5 3
  have r45 := (sixGraph c o).symm 5 4
  have q45 := L.lost.symm 5 4
  by_contra hcon
  push_neg at hcon
  have w0 := hcon 0
  have w1 := hcon 1
  have w2 := hcon 2
  have w3 := hcon 3
  have w4 := hcon 4
  have w5 := hcon 5
  simp only [onesAt, zerosAt, Fin.sum_univ_six, r01, q01, r02, q02, r03, q03, r04, q04, r05, q05, r12, q12, r13, q13, r14, q14, r15, q15, r23, q23, r24, q24, r25, q25, r34, q34, r35, q35, r45, q45, d0, e0, d1, e1, d2, e2, d3, e3, d4, e4, d5, e5, c01, c02, c03, c04, c05, c12, c13, c14, c15, c23, c24, c25, c34, c35, c45] at w0 w1 w2 w3 w4 w5
  simp only [c01, c02, c03, c04, c05, c12, c13, c14, c15, c23, c24, c25, c34, c35, c45] at l01 l02 l03 l04 l05 l12 l13 l14 l15 l23 l24 l25 l34 l35 l45
  clear hcon r01 q01 c01 r02 q02 c02 r03 q03 c03 r04 q04 c04 r05 q05 c05 r12 q12 c12 r13 q13 c13 r14 q14 c14 r15 q15 c15 r23 q23 c23 r24 q24 c24 r25 q25 c25 r34 q34 c34 r35 q35 c35 r45 q45 c45 d0 e0 d1 e1 d2 e2 d3 e3 d4 e4 d5 e5
  generalize L.lost.count 0 1 = z01 at *
  generalize L.lost.count 0 2 = z02 at *
  generalize L.lost.count 0 3 = z03 at *
  generalize L.lost.count 0 4 = z04 at *
  generalize L.lost.count 0 5 = z05 at *
  generalize L.lost.count 1 2 = z12 at *
  generalize L.lost.count 1 3 = z13 at *
  generalize L.lost.count 1 4 = z14 at *
  generalize L.lost.count 1 5 = z15 at *
  generalize L.lost.count 2 3 = z23 at *
  generalize L.lost.count 2 4 = z24 at *
  generalize L.lost.count 2 5 = z25 at *
  generalize L.lost.count 3 4 = z34 at *
  generalize L.lost.count 3 5 = z35 at *
  generalize L.lost.count 4 5 = z45 at *
  have two : ∀ i, x i = 0 ∨ x i = 1 := fun i => by omega
  have h0 := two 0
  have h1 := two 1
  have h2 := two 2
  have h3 := two 3
  have h4 := two 4
  have h5 := two 5
  have hx' : ¬ (x 0 = x 1 ∧ x 0 = x 2 ∧ x 0 = x 3 ∧ x 0 = x 4 ∧ x 0 = x 5) := by
    rintro ⟨g1, g2, g3, g4, g5⟩
    obtain ⟨i, j, hij⟩ := hx
    apply hij
    fin_cases i <;> fin_cases j <;> simp_all
  clear hx two
  generalize x 0 = y0 at *
  generalize x 1 = y1 at *
  generalize x 2 = y2 at *
  generalize x 3 = y3 at *
  generalize x 4 = y4 at *
  generalize x 5 = y5 at *
  rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
    rcases h3 with rfl | rfl <;> rcases h4 with rfl | rfl <;> rcases h5 with rfl | rfl <;>
    simp at w0 w1 w2 w3 w4 w5 hx' <;> omega

/-- **Two labels, every budget:** `M(n, 2, f) ≤ (f + 1) n - ⌊(f + 1) / 2⌋` for `n ≥ 6`, `f ≥ 1`. -/
theorem M_two_labels_le {n f : ℕ} (hn : 6 ≤ n) (hf : 1 ≤ f) :
    M n 2 f ≤ (f + 1) * n - (f + 1) / 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨c, o, ho, hc, he⟩ : ∃ c o, o ≤ 1 ∧ 1 ≤ c ∧ f + 1 = 2 * c + o :=
    ⟨(f + 1) / 2, (f + 1) % 2, by omega, by omega, by omega⟩
  obtain ⟨G, hG, hs⟩ := exists_attach le_rfl (by norm_num) (sixGraph_exact hc ho he) k
  refine (M_le hG).trans ?_
  rw [hs, sixGraph_size, he, show (2 * c + o) / 2 = c by omega, mul_add]
  omega

end ExactDiagnosis
