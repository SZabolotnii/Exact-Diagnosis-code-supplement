import ExactDiagnosis.Bound

/-!
# Theorem 5.7: `M(n, 2, 1) = 2n - 1` for `n ≥ 6`, and `M(n, d, 1) ≥ 2n - 1` for every `d ≥ 2`

Everything that has to be read to trust the statement is in the section "Definitions" and in the
statements of `size_ge`, `isLeast_two_labels` and `M_two_labels`.

The model (Section 2 of the paper): `n` agents with labels from
`Fin d`; `G.count i j` equality results for the pair `{i, j}`, each delivered to `i` and `j` only.
At most `f` results are lost without notice; a lost result looks like a zero.
-/

set_option linter.unusedSectionVars false

open Finset

namespace ExactDiagnosis

/-! ### Definitions -/

/-- A multiset of pairwise comparisons of `n` agents. -/
structure Comparisons (n : ℕ) where
  count : Fin n → Fin n → ℕ
  symm : ∀ i j, count i j = count j i
  diag : ∀ i, count i i = 0

/-- The number of comparison results: every unordered pair is counted once. -/
def Comparisons.size {n : ℕ} (G : Comparisons n) : ℕ :=
  ∑ i, ∑ j, if i < j then G.count i j else 0

/-- A loss of at most `f` results of `G`. -/
structure Loss {n : ℕ} (G : Comparisons n) (f : ℕ) where
  lost : Comparisons n
  le : ∀ i j, lost.count i j ≤ G.count i j
  size_le : lost.size ≤ f

/-- Ones received by agent `i` under the labels `x`. -/
def onesAt {n d f : ℕ} (G : Comparisons n) (x : Fin n → Fin d) (L : Loss G f) (i : Fin n) : ℕ :=
  ∑ j, if x i = x j then G.count i j - L.lost.count i j else 0

/-- Zeros seen by agent `i`: unequal results and all lost ones. -/
def zerosAt {n d f : ℕ} (G : Comparisons n) (x : Fin n → Fin d) (L : Loss G f) (i : Fin n) : ℕ :=
  ∑ j, if x i = x j then L.lost.count i j else G.count i j

/-- Exact diagnosis with `d` labels and at most `f` silent losses: for every labeling that is not
constant and every loss some agent receives a one and sees at least `f + 1` zeros. -/
def Exact {n : ℕ} (d f : ℕ) (G : Comparisons n) : Prop :=
  ∀ x : Fin n → Fin d, (∃ i j, x i ≠ x j) → ∀ L : Loss G f,
    ∃ i, 1 ≤ onesAt G x L i ∧ f + 1 ≤ zerosAt G x L i

/-- The least number of results of an exact set of comparisons. -/
noncomputable def M (n d f : ℕ) : ℕ := sInf {k | ∃ G : Comparisons n, Exact d f G ∧ G.size = k}

/-! ### Lower bound -/

lemma two_mul_size {n : ℕ} (G : Comparisons n) : E G.count univ univ = 2 * G.size := by
  have h1 : ∑ i, ∑ j, (if j < i then G.count i j else 0) = G.size := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [G.symm]
  have h2 : E G.count univ univ = G.size + ∑ i, ∑ j, (if j < i then G.count i j else 0) := by
    unfold E Comparisons.size
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.not_gt]
    · subst h; simp [G.diag]
    · simp [h, h.not_gt]
  omega

/-- The loss of one result of the pair `{a, b}`, if there is one. -/
def pairLoss {n : ℕ} (G : Comparisons n) (a b : Fin n) : Loss G 1 where
  lost :=
    { count := fun i j => min (G.count i j) (loss a b i j)
      symm := fun i j => by
        rw [G.symm]; congr 1; unfold loss; congr 1; simp only [eq_iff_iff]; tauto
      diag := fun i => by simp [G.diag] }
  le := fun i j => min_le_left _ _
  size_le := by
    set L : Comparisons n := ⟨fun i j => min (G.count i j) (loss a b i j), _, _⟩
    have h := two_mul_size L
    have h1 : E L.count univ univ ≤ ∑ i, ∑ j, loss a b i j :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => min_le_right _ _
    have h2 : ∑ i, ∑ j, loss a b i j ≤ 2 := by
      have : ∀ i j, loss a b i j ≤ (if i = a then if j = b then 1 else 0 else 0)
          + (if i = b then if j = a then 1 else 0 else 0) := by
        intro i j; unfold loss; split_ifs <;> simp_all
      refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => this i j).trans ?_
      simp [Finset.sum_add_distrib]
    omega

lemma Exact.ex {n d : ℕ} (hd : 2 ≤ d) {G : Comparisons n} (h : Exact d 1 G) :
    Ex G.count univ := by
  rintro x ⟨i, -, j, -, hij⟩ a - b -
  let t : Bool → Fin d := fun c => if c then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have ht : ∀ c c', t c = t c' ↔ c = c' := by
    intro c c'; cases c <;> cases c' <;> simp [t]
  obtain ⟨v, h1, h2⟩ := h (fun i => t (x i)) ⟨i, j, by simpa [ht] using hij⟩ (pairLoss G a b)
  have e1 : onesAt G (fun i => t (x i)) (pairLoss G a b) v = ones G.count univ x a b v := by
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [ht, pairLoss]
    split_ifs <;> omega
  have e2 : onesAt G (fun i => t (x i)) (pairLoss G a b) v
      + zerosAt G (fun i => t (x i)) (pairLoss G a b) v = ∑ w, G.count v w := by
    unfold onesAt zerosAt
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    have := (pairLoss G a b).le v w
    split_ifs <;> omega
  exact ⟨v, Finset.mem_univ _, by omega, by omega⟩

/-- **Lower bound of Theorem 5.7.** Exact diagnosis with `d ≥ 2` labels and one silent loss needs at
least `2n - 1` results. -/
theorem size_ge {n d : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) {G : Comparisons n} (h : Exact d 1 G) :
    2 * n - 1 ≤ G.size := by
  have := four_card_le G.symm G.diag n univ (by simp) hn (h.ex hd)
  rw [two_mul_size, Finset.card_univ, Fintype.card_fin] at this
  omega

/-! ### Construction -/

/-- Eleven results on the agents `0..5`; every agent `≥ 6` is compared twice with agent `0`. -/
def table (a b : ℕ) : ℕ :=
  match a, b with
  | 0, 1 | 2, 3 | 4, 5 => 2
  | 0, 2 | 0, 3 | 1, 4 | 1, 5 | 2, 4 => 1
  | 0, b => if 6 ≤ b then 2 else 0
  | _, _ => 0

def core (v w : Fin 6) : ℕ := table v w + table w v

instance (m : Fin 6 → Fin 6 → ℕ) (S : Finset (Fin 6)) (x : Fin 6 → Bool) (a b v : Fin 6) :
    Decidable (Wit m S x a b v) := by unfold Wit; infer_instance

/-- The six-agent graph is exact: all 62 labelings and all losses are checked by the kernel. -/
lemma core_exact : ∀ x : Fin 6 → Bool, (∃ i j, x i ≠ x j) → ∀ a b : Fin 6,
    ∃ v, Wit core univ x a b v := by decide +kernel

lemma table_of_six_le {a b : ℕ} (h : 6 ≤ a) : table a b = 0 := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' h
  simp [table]

lemma table_zero {b : ℕ} (h : 6 ≤ b) : table 0 b = 2 := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' h
  simp [table]

lemma table_pos {a b : ℕ} (ha : a ≠ 0) (h : 6 ≤ b) : table a b = 0 := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
  unfold table
  split <;> simp_all

def star (k : ℕ) : Comparisons (6 + k) where
  count i j := table i j + table j i
  symm i j := Nat.add_comm _ _
  diag i := by
    have : ∀ a : ℕ, table a a = 0 := by
      intro a; unfold table; split <;> simp_all
    simp [this]

lemma star_size (k : ℕ) : (star k).size = 2 * (6 + k) - 1 := by
  have h := two_mul_size (star k)
  have h1 : E (star k).count univ univ = 22 + 4 * k := by
    unfold E star
    simp only [Fin.sum_univ_add, Fin.val_castAdd, Fin.val_natAdd]
    have a1 : ∀ i j : Fin k, table (6 + i) (6 + j) = 0 := fun i j => table_of_six_le (by omega)
    have a2 : ∀ (i : Fin k) (j : Fin 6), table (6 + i) j = 0 :=
      fun i j => table_of_six_le (by omega)
    have a3 : ∀ (i : Fin 6) (j : Fin k), table i (6 + j) = if i = 0 then 2 else 0 := by
      intro i j
      split_ifs with h
      · subst h; exact table_zero (by omega)
      · exact table_pos (fun h' => h (Fin.ext h')) (by omega)
    have a4 : ∑ i : Fin 6, ∑ j : Fin 6, (table i j + table j i) = 22 := by decide
    simp only [a1, a2, a3, add_zero, zero_add, Finset.sum_add_distrib] at a4 ⊢
    simp only [Finset.sum_const, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_ite, mul_zero]
    omega
  omega

/-- Two lost results are results of the same pair. -/
lemma lost_unique {n : ℕ} {L : Comparisons n} (h : L.size ≤ 1) {i j i' j' : Fin n}
    (h1 : L.count i j ≠ 0) (h2 : L.count i' j' ≠ 0) :
    L.count i j = 1 ∧ ((i' = i ∧ j' = j) ∨ (i' = j ∧ j' = i)) := by
  have key : ∀ {i j i' j' : Fin n}, i < j → i' < j' → L.count i j ≠ 0 → L.count i' j' ≠ 0 →
      L.count i j = 1 ∧ i' = i ∧ j' = j := by
    intro i j i' j' hij hij' h1 h2
    have hs : L.size = ∑ p : Fin n × Fin n, if p.1 < p.2 then L.count p.1 p.2 else 0 := by
      rw [Fintype.sum_prod_type]; rfl
    have a := Finset.single_le_sum (f := fun p : Fin n × Fin n =>
      if p.1 < p.2 then L.count p.1 p.2 else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (i, j))
    simp only [hij, if_true] at a
    refine ⟨by omega, ?_⟩
    by_contra hne
    have b := Finset.add_le_sum (f := fun p : Fin n × Fin n =>
      if p.1 < p.2 then L.count p.1 p.2 else 0) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ (i, j)) (Finset.mem_univ (i', j')) (by
        intro he; obtain ⟨rfl, rfl⟩ := Prod.mk.inj he; exact hne ⟨rfl, rfl⟩)
    simp only [hij, hij', if_true] at b
    omega
  have ne : ∀ {i j}, L.count i j ≠ 0 → i ≠ j := by rintro i j h rfl; exact h (L.diag i)
  rcases lt_or_gt_of_ne (ne h1) with hij | hij <;> rcases lt_or_gt_of_ne (ne h2) with hij' | hij'
  · have := key hij hij' h1 h2; tauto
  · have := key hij hij' h1 (by rwa [L.symm]); tauto
  · have := key hij hij' (by rwa [L.symm]) h2; rw [L.symm]; tauto
  · have := key hij hij' (by rwa [L.symm]) (by rwa [L.symm]); rw [L.symm]; tauto

lemma star_exact (k : ℕ) : Exact 2 1 (star k) := by
  intro x hx L
  set e : Fin 6 ↪ Fin (6 + k) := Fin.castAddEmb k with he
  have hcount : ∀ v w, (star k).count (e v) (e w) = core v w := fun v w => rfl
  have hle : ∀ f : Fin (6 + k) → ℕ, ∑ w, f (e w) ≤ ∑ j, f j := fun f => by
    rw [← Finset.sum_map univ e f]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  by_cases hc : ∃ i j, x (e i) ≠ x (e j)
  · -- the six agents have different labels
    obtain ⟨a, b, hab⟩ : ∃ a b, ∀ v w, L.lost.count (e v) (e w) = loss a b v w := by
      by_cases h : ∃ a b, L.lost.count (e a) (e b) ≠ 0
      · obtain ⟨a, b, h⟩ := h
        have hne : a ≠ b := by rintro rfl; exact h (L.lost.diag _)
        refine ⟨a, b, fun v w => ?_⟩
        by_cases h' : L.lost.count (e v) (e w) = 0
        · rw [h']
          unfold loss
          rw [if_neg]
          rintro ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact h h'
          · rw [L.lost.symm] at h'; exact h h'
        · obtain ⟨h1, h2⟩ := lost_unique L.size_le h' h
          rw [h1]
          simp only [e.injective.eq_iff] at h2
          unfold loss
          rw [if_pos]
          exact ⟨hne, by tauto⟩
      · push_neg at h
        exact ⟨0, 0, fun v w => by simp [h v w]⟩
    let y : Fin 6 → Bool := fun v => decide (x (e v) = 0)
    have hy : ∀ v w, y v = y w ↔ x (e v) = x (e w) := by
      intro v w
      have : ∀ p q : Fin 2, (decide (p = 0) = decide (q = 0)) ↔ p = q := by decide
      exact this _ _
    obtain ⟨i, j, hij⟩ := hc
    obtain ⟨v, h1, h2⟩ := core_exact y ⟨i, j, fun h => hij ((hy i j).1 h)⟩ a b
    refine ⟨e v, h1.trans ?_, ?_⟩
    · refine le_trans (Finset.sum_le_sum fun w _ => ?_) (hle _)
      simp only [hy, hcount, hab]; exact le_rfl
    · have h3 : ∑ w, (if x (e v) = x (e w) then L.lost.count (e v) (e w)
          else (star k).count (e v) (e w)) ≤ zerosAt (star k) x L (e v) :=
        hle fun j => if x (e v) = x j then L.lost.count (e v) j else (star k).count (e v) j
      have h4 : ones core univ y a b v + ∑ w, (if x (e v) = x (e w) then L.lost.count (e v) (e w)
          else (star k).count (e v) (e w)) = ∑ w, core v w := by
        unfold ones
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ => ?_
        have := L.le (e v) (e w)
        rw [hcount, hab] at this
        simp only [hy, hcount, hab]
        split_ifs <;> omega
      omega
  · -- the six agents agree: agent `0` is the witness
    push_neg at hc
    obtain ⟨j, hj⟩ : ∃ j, x (e 0) ≠ x j := by
      by_contra h
      push_neg at h
      obtain ⟨i, j, hij⟩ := hx
      exact hij ((h i).symm.trans (h j))
    have hj6 : 6 ≤ (j : ℕ) := by
      by_contra h
      exact hj (hc 0 ⟨j, by omega⟩)
    refine ⟨e 0, ?_, ?_⟩
    · have h1 := Finset.single_le_sum (f := fun j => if x (e 0) = x j then
        (star k).count (e 0) j - L.lost.count (e 0) j else 0) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (e 1))
      have h2 : L.lost.count (e 0) (e 1) ≤ 1 := by
        by_cases h : L.lost.count (e 0) (e 1) = 0
        · omega
        · exact (lost_unique L.size_le h h).1.le
      have h3 : (star k).count (e 0) (e 1) = 2 := by rw [hcount]; decide
      simp only [hc 0 1, if_true, h3] at h1
      unfold onesAt
      simp only [hc 0 1]
      omega
    · have h1 := Finset.single_le_sum (f := fun j => if x (e 0) = x j then
        L.lost.count (e 0) j else (star k).count (e 0) j) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
      have h2 : (star k).count (e 0) j = 2 := by
        change table 0 j + table j 0 = 2
        rw [table_zero hj6, table_of_six_le hj6]
      simp only [hj, if_false, h2] at h1
      exact h1

/-! ### Theorem 5.7 -/

/-- **Theorem 5.7 for two labels.** For `n ≥ 6` the least number of results is `2n - 1`. -/
theorem isLeast_two_labels {n : ℕ} (hn : 6 ≤ n) :
    IsLeast {k | ∃ G : Comparisons n, Exact 2 1 G ∧ G.size = k} (2 * n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  refine ⟨⟨star k, star_exact k, star_size k⟩, ?_⟩
  rintro _ ⟨G, hG, rfl⟩
  exact size_ge le_rfl (by omega) hG

theorem M_two_labels {n : ℕ} (hn : 6 ≤ n) : M n 2 1 = 2 * n - 1 :=
  (isLeast_two_labels hn).csInf_eq

end ExactDiagnosis
