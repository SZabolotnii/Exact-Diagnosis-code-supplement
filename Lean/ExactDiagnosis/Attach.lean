import ExactDiagnosis.SurplusTwo

/-!
# Lemma 3.3(d): attaching agents

A new agent costs at most `f + 1` results. With Theorem 6.2 as the starting point this gives an
upper bound for every `f ≥ 1` and `n ≥ d + 2` (`M_le_cost_add`); `M_one_le` is the case `f = 1`.
-/

open Finset

namespace ExactDiagnosis

lemma count_le_size {n : ℕ} (L : Comparisons n) (a b : Fin n) : L.count a b ≤ L.size := by
  by_cases hab : a = b
  · subst hab; simp [L.diag]
  · obtain ⟨p, hp, -⟩ := exists_sorted L hab
    rw [← hp, size_eq_sum]
    exact Finset.single_le_sum (f := fun p : Fin n × Fin n =>
      if p.1 < p.2 then L.count p.1 p.2 else 0) (fun _ _ => Nat.zero_le _) (mem_univ p)

/-- A new agent `Fin.last n`, compared `k` times with agent `w`. -/
def attach {n : ℕ} (G : Comparisons n) (w : Fin n) (k : ℕ) : Comparisons (n + 1) where
  count i j := Fin.lastCases (motive := fun _ => ℕ)
    (Fin.lastCases (motive := fun _ => ℕ) 0 (fun j => if j = w then k else 0) j)
    (fun i => Fin.lastCases (motive := fun _ => ℕ) (if i = w then k else 0)
      (fun j => G.count i j) j) i
  symm i j := by
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j <;>
      simp [G.symm]
  diag i := by refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [G.diag]

section Attach

variable {n : ℕ} (G : Comparisons n) (w : Fin n) (k : ℕ)

@[simp] lemma attach_old (i j : Fin n) :
    (attach G w k).count i.castSucc j.castSucc = G.count i j := by simp [attach]

@[simp] lemma attach_new (i : Fin n) :
    (attach G w k).count i.castSucc (Fin.last n) = if i = w then k else 0 := by simp [attach]

/-- The comparisons among the first `n` agents. -/
def old (L : Comparisons (n + 1)) : Comparisons n where
  count i j := L.count i.castSucc j.castSucc
  symm _ _ := L.symm _ _
  diag _ := L.diag _

lemma size_succ (L : Comparisons (n + 1)) :
    L.size = (old L).size + ∑ i : Fin n, L.count i.castSucc (Fin.last n) := by
  unfold Comparisons.size
  rw [Fin.sum_univ_castSucc]
  have h1 : ∑ j, (if Fin.last n < j then L.count (Fin.last n) j else 0) = 0 :=
    Finset.sum_eq_zero fun j _ => if_neg (Fin.le_last j).not_gt
  rw [h1, add_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_castSucc]
  simp [old, Fin.castSucc_lt_last]

lemma attach_size : (attach G w k).size = G.size + k := by
  rw [size_succ]
  have : old (attach G w k) = G := by
    cases G; simp [old]
  rw [this]; simp

end Attach

/-- Lemma 3.3(d): attaching an agent by `f + 1` results keeps exactness. -/
lemma Exact.attach {n d f : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) {G : Comparisons n} (h : Exact d f G)
    (w : Fin n) : Exact d f (attach G w (f + 1)) := by
  intro x hx L
  by_cases hc : ∃ i j : Fin n, x i.castSucc ≠ x j.castSucc
  · let L' : Loss G f :=
      { lost := old L.lost
        le := fun i j => by simpa using L.le i.castSucc j.castSucc
        size_le := by have := size_succ L.lost; have := L.size_le; omega }
    obtain ⟨v, h1, h2⟩ := h (fun i => x i.castSucc) hc L'
    refine ⟨v.castSucc, h1.trans ?_, h2.trans ?_⟩
    · unfold onesAt
      rw [Fin.sum_univ_castSucc]
      simp only [attach_old]
      exact Nat.le_add_right _ _
    · unfold zerosAt
      rw [Fin.sum_univ_castSucc]
      simp only [attach_old]
      exact Nat.le_add_right _ _
  · push_neg at hc
    have hne : x w.castSucc ≠ x (Fin.last n) := by
      intro he
      obtain ⟨i, j, hij⟩ := hx
      have : ∀ i, x i = x w.castSucc := fun i => by
        refine Fin.lastCases he.symm (fun i => hc i w) i
      exact hij ((this i).trans (this j).symm)
    obtain ⟨u, hu, hs⟩ := h.support hd hn w
    refine ⟨w.castSucc, ?_, ?_⟩
    · have h1 := Finset.single_le_sum (f := fun j => if x w.castSucc = x j then
        (ExactDiagnosis.attach G w (f + 1)).count w.castSucc j - L.lost.count w.castSucc j else 0)
        (fun _ _ => Nat.zero_le _) (mem_univ u.castSucc)
      have h2 := (count_le_size L.lost w.castSucc u.castSucc).trans L.size_le
      simp only [hc w u, if_true, attach_old] at h1
      unfold onesAt
      simp only [hc w u]
      omega
    · have h1 := Finset.single_le_sum (f := fun j => if x w.castSucc = x j then
        L.lost.count w.castSucc j else (ExactDiagnosis.attach G w (f + 1)).count w.castSucc j)
        (fun _ _ => Nat.zero_le _) (mem_univ (Fin.last n))
      simp only [hne, if_false, attach_new, if_true] at h1
      exact h1

lemma exists_attach {n d f : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) {G : Comparisons n} (h : Exact d f G)
    (k : ℕ) : ∃ G' : Comparisons (n + k), Exact d f G' ∧ G'.size = G.size + (f + 1) * k := by
  induction k with
  | zero => exact ⟨G, h, by simp⟩
  | succ k ih =>
    obtain ⟨G', h', hs⟩ := ih
    have h0 : 0 < n + k := by omega
    refine ⟨attach G' ⟨0, h0⟩ (f + 1), h'.attach hd (by omega) _, ?_⟩
    rw [attach_size, hs]; ring

lemma M_le {n d f : ℕ} {G : Comparisons n} (h : Exact d f G) : M n d f ≤ G.size :=
  Nat.sInf_le ⟨G, h, rfl⟩

/-- Lemma 3.3(d): `M (n + 1) d f ≤ M n d f + f + 1`, when exact diagnosis is possible at all. -/
theorem M_succ_le {n d f : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) (h : ∃ G : Comparisons n, Exact d f G) :
    M (n + 1) d f ≤ M n d f + (f + 1) := by
  obtain ⟨G, hG⟩ := h
  obtain ⟨G₀, h₀, hs⟩ := Nat.sInf_mem (s := {k | ∃ G : Comparisons n, Exact d f G ∧ G.size = k})
    ⟨_, G, hG, rfl⟩
  have := M_le (h₀.attach hd hn ⟨0, by omega⟩)
  rw [attach_size, hs] at this
  exact this

/-- Upper bound for every `f ≥ 1`: the graph of Theorem 6.2 and `f + 1` results for every further
agent. -/
theorem M_le_cost_add {n d f : ℕ} (hd : 2 ≤ d) (hf : 1 ≤ f) (hn : d + 2 ≤ n) :
    M n d f ≤ cost d f + (f + 1) * (n - d - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨⟨G, hG, hs⟩, -⟩ := isLeast_cost hd hf
  obtain ⟨G', h', hs'⟩ := exists_attach hd (by omega) hG k
  have := M_le h'
  rw [hs', hs] at this
  rwa [show d + 2 + k - d - 2 = k by omega]

/-- **Upper bound for one loss.** `M(n, d, 1) ≤ 2n + d(d + 1)/2 - 2 - ⌊d/2⌋` for `n ≥ d + 2`. -/
theorem M_one_le {n d : ℕ} (hd : 2 ≤ d) (hn : d + 2 ≤ n) :
    M n d 1 ≤ 2 * n + d * (d + 1) / 2 - 2 - d / 2 := by
  refine (M_le_cost_add hd le_rfl hn).trans ?_
  obtain ⟨N, hN⟩ : ∃ N, d * (d + 1) = 2 * N := by
    obtain ⟨k, hk⟩ := Nat.even_mul_succ_self d
    exact ⟨k, by linarith⟩
  have h2 : (d + 2) * (d + 1) = 2 * (N + d + 1) := by linarith
  simp only [cost, h2, hN, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  norm_num
  omega

/-- The slope for `f = 1` is 2 for every number of labels. -/
theorem slope_one {n d : ℕ} (hd : 2 ≤ d) (hn : d + 2 ≤ n) :
    2 * n - 1 ≤ M n d 1 ∧ M n d 1 ≤ 2 * n + d * (d + 1) / 2 - 2 - d / 2 := by
  refine ⟨?_, M_one_le hd hn⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨⟨G, hG, -⟩, -⟩ := isLeast_cost (f := 1) hd le_rfl
  obtain ⟨G', h', -⟩ := exists_attach hd (by omega) hG k
  obtain ⟨G₀, h₀, hs⟩ := Nat.sInf_mem
    (s := {j | ∃ G : Comparisons (d + 2 + k), Exact d 1 G ∧ G.size = j}) ⟨_, G', h', rfl⟩
  have := size_ge hd (by omega) h₀
  rw [hs] at this
  exact this

end ExactDiagnosis
