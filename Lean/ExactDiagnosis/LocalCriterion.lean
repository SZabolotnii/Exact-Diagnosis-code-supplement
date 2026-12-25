import ExactDiagnosis.OneLoss

/-!
# Theorem 2.3: from decision rules to the static criterion

Local delivery and silent loss (Section 2 of the paper), here for arbitrary compatibility tests; the
paper uses equality of labels. A decision rule gives
every agent a vote `P`, `U` or `V` that depends only on the agent's own label and on the ones it
received; the decision is the largest vote. `System.Solvable f` says that some rule reproduces the
reference verdict in every world with at most `f` lost results.

To trust the results, read the section "Definitions", `equality`, and the statements of
`System.solvable_iff`, `solvable_iff_exact` and `isLeast_protocol`.
-/

open Finset

open scoped Classical

namespace ExactDiagnosis

/-! ### Definitions -/

/-- `P`: permit, `U`: evidence is missing, `V`: prohibited. -/
inductive Verdict
  | P | U | V

/-- `P < U < V`. -/
def Verdict.rank : Verdict → ℕ
  | P => 0 | U => 1 | V => 2

instance : LinearOrder Verdict :=
  LinearOrder.lift' Verdict.rank (by intro a b; cases a <;> cases b <;> simp [Verdict.rank])

/-- Agents `I` with labels `L` and compatibility tests `T`. -/
structure System (I L T : Type*) where
  /-- profiles of labels that can occur -/
  possible : Set (I → L)
  /-- globally compatible profiles -/
  compatible : Set (I → L)
  subset : compatible ⊆ possible
  nonempty : compatible.Nonempty
  /-- every label that occurs also occurs in a compatible profile -/
  usable : ∀ x ∈ possible, ∀ i, ∃ y ∈ compatible, y i = x i
  /-- agents that receive the result of a test -/
  scope : T → Set I
  pass : T → (I → L) → Prop
  /-- compatible profiles pass every test -/
  sound : ∀ t, ∀ x ∈ compatible, pass t x

variable {I L T : Type*} [Fintype T] [DecidableEq T]

namespace System

/-- The ones that agent `i` receives in the world `(x, K)` when the results `F` are lost. A failed
test, a lost result and `K = false` all look the same: no one arrives. -/
noncomputable def received (S : System I L T) (x : I → L) (K : Bool) (F : Finset T) (i : I) :
    Finset T :=
  univ.filter fun t => i ∈ S.scope t ∧ K = true ∧ S.pass t x ∧ t ∉ F

/-- The reference verdict. -/
noncomputable def reference (S : System I L T) (x : I → L) (K : Bool) : Verdict :=
  if K = false then .U else if x ∈ S.compatible then .P else .V

/-- Exact diagnosis: some local rule has the reference verdict as its largest vote in every world,
whatever at most `f` results are lost. -/
def Solvable (S : System I L T) (f : ℕ) : Prop :=
  ∃ rule : I → L → Finset T → Verdict, ∀ x ∈ S.possible, ∀ K : Bool, ∀ F : Finset T, F.card ≤ f →
    IsGreatest (Set.range fun i => rule i (x i) (S.received x K F i)) (S.reference x K)

/-- The tests of agent `i`. -/
noncomputable def own (S : System I L T) (i : I) : Finset T := univ.filter fun t => i ∈ S.scope t

/-! ### Exact diagnosis for arbitrary tests -/

lemma received_subset (S : System I L T) (x K F i) : S.received x K F i ⊆ S.own i := by
  intro t ht
  simp only [received, own, mem_filter, mem_univ, true_and] at ht ⊢
  exact ht.1

lemma received_false (S : System I L T) (x F i) : S.received x false F i = ∅ := by
  simp [received]

/-- **General criterion.** Exact diagnosis is possible iff
1. some agent has at least `f + 1` tests;
2. every incompatible profile has an agent with at least `f + 1` failed tests;
3. for every incompatible profile and every loss some agent receives a one and sees at least
   `f + 1` zeros, lost results included. -/
theorem solvable_iff (S : System I L T) (f : ℕ) :
    S.Solvable f ↔
      (∃ i, f + 1 ≤ (S.own i).card) ∧
      (∀ x ∈ S.possible, x ∉ S.compatible →
        ∃ i, f + 1 ≤ ((S.own i).filter fun t => ¬ S.pass t x).card) ∧
      (∀ x ∈ S.possible, x ∉ S.compatible → ∀ F : Finset T, F.card ≤ f →
        ∃ i, 1 ≤ (S.received x true F i).card ∧
          f + 1 ≤ (S.own i \ S.received x true F i).card) := by
  constructor
  · rintro ⟨rule, h⟩
    -- a view with at most `f` zeros also occurs in a permitted world
    have low : ∀ x ∈ S.possible, ∀ K F i, (S.own i \ S.received x K F i).card ≤ f →
        rule i (x i) (S.received x K F i) ≤ .P := by
      intro x hx K F i hc
      obtain ⟨y, hy, hyi⟩ := S.usable x hx i
      have h1 := (h y (S.subset hy) true _ hc).2 ⟨i, rfl⟩
      have h2 : S.received y true (S.own i \ S.received x K F i) i = S.received x K F i := by
        ext t
        have : t ∈ S.received x K F i → t ∈ S.own i := fun h => S.received_subset x K F i h
        have hs := S.sound t y hy
        simp only [received, own, mem_filter, mem_univ, true_and, mem_sdiff] at this ⊢
        tauto
      simpa [h2, hyi, reference, hy] using h1
    have three : ∀ x ∈ S.possible, x ∉ S.compatible → ∀ F : Finset T, F.card ≤ f →
        ∃ i, 1 ≤ (S.received x true F i).card ∧
          f + 1 ≤ (S.own i \ S.received x true F i).card := by
      intro x hx hxA F hF
      obtain ⟨i, hi⟩ := (h x hx true F hF).1
      have hi : rule i (x i) (S.received x true F i) = .V := by simpa [reference, hxA] using hi
      refine ⟨i, ?_, ?_⟩
      · by_contra hc
        have h0 : S.received x true F i = ∅ := by
          rw [← Finset.card_eq_zero]; omega
        have h1 := (h x hx false ∅ (by simp)).2 ⟨i, rfl⟩
        simp only [S.received_false, reference, if_true] at h1
        rw [h0] at hi
        rw [hi] at h1
        exact absurd h1 (by decide)
      · by_contra hc
        have h1 := low x hx true F i (by omega)
        rw [hi] at h1
        exact absurd h1 (by decide)
    refine ⟨?_, fun x hx hxA => ?_, three⟩
    · obtain ⟨x, hxA⟩ := S.nonempty
      obtain ⟨i, hi⟩ := (h x (S.subset hxA) false ∅ (by simp)).1
      refine ⟨i, ?_⟩
      by_contra hc
      have h1 := low x (S.subset hxA) false ∅ i (by
        have := Finset.card_le_card (Finset.sdiff_subset (s := S.own i)
          (t := S.received x false ∅ i))
        omega)
      simp only [reference, if_true] at hi
      rw [hi] at h1
      exact absurd h1 (by decide)
    · obtain ⟨i, -, hi⟩ := three x hx hxA ∅ (by simp)
      refine ⟨i, hi.trans (Finset.card_le_card fun t ht => ?_)⟩
      simp only [received, own, mem_filter, mem_univ, true_and, mem_sdiff, notMem_empty,
        not_false_eq_true, and_true] at ht ⊢
      tauto
  · rintro ⟨⟨i₀, h1⟩, -, h3⟩
    refine ⟨fun i _ R => if (S.own i).card ≤ f + R.card then .P else if R = ∅ then .U else .V, ?_⟩
    intro x hx K F hF
    have hsd : ∀ i, (S.own i \ S.received x K F i).card + (S.received x K F i).card
        = (S.own i).card := fun i => Finset.card_sdiff_add_card_eq_card (S.received_subset x K F i)
    cases K with
    | false =>
      simp only [S.received_false, reference, if_true, card_empty, add_zero]
      refine ⟨⟨i₀, by simp; omega⟩, ?_⟩
      rintro _ ⟨i, rfl⟩
      dsimp only
      split_ifs <;> decide
    | true =>
      by_cases hxA : x ∈ S.compatible
      · -- at most `f` results are missing, so everybody votes `P`
        have hP : ∀ i, (S.own i).card ≤ f + (S.received x true F i).card := by
          intro i
          have : (S.own i \ S.received x true F i).card ≤ F.card := by
            refine Finset.card_le_card fun t ht => ?_
            have hs := S.sound t x hxA
            simp only [received, own, mem_filter, mem_univ, true_and, mem_sdiff] at ht
            tauto
          have := hsd i
          omega
        simp only [hP, if_true, reference, hxA]
        exact ⟨⟨i₀, by simp⟩, by rintro _ ⟨i, rfl⟩; simp⟩
      · obtain ⟨i, hi1, hi2⟩ := h3 x hx hxA F hF
        have h4 := hsd i
        have h5 : S.received x true F i ≠ ∅ := by
          intro h0; simp [h0] at hi1
        refine ⟨⟨i, ?_⟩, ?_⟩
        · simp only [reference, hxA, h5, if_false]
          rw [if_neg (by omega)]; simp
        · rintro _ ⟨j, rfl⟩
          simp only [reference, hxA, if_false, reduceCtorEq]
          split_ifs <;> decide

end System

/-! ### Equality of labels -/

variable {n : ℕ}

/-- The results of `G` as separate tests: every pair `i < j` has `G.count i j` of them. -/
abbrev Comparisons.Test (G : Comparisons n) : Type :=
  Σ p : Fin n × Fin n, Fin (if p.1 < p.2 then G.count p.1 p.2 else 0)

lemma Comparisons.card_test (G : Comparisons n) : Fintype.card G.Test = G.size := by
  simp only [Comparisons.Test, Fintype.card_sigma, Fintype.card_fin, Comparisons.size]
  rw [Fintype.sum_prod_type]

/-- `n` agents with labels from `Fin d`. All profiles are possible, the constant ones are
compatible; a result of the pair `{i, j}` tells `i` and `j` whether their labels are equal. -/
def equality (d : ℕ) (hd : 0 < d) (G : Comparisons n) : System (Fin n) (Fin d) G.Test where
  possible := Set.univ
  compatible := {x | ∀ i j, x i = x j}
  subset := Set.subset_univ _
  nonempty := ⟨fun _ => ⟨0, hd⟩, fun _ _ => rfl⟩
  usable x _ i := ⟨fun _ => x i, fun _ _ => rfl, rfl⟩
  scope t := {i | i = t.1.1 ∨ i = t.1.2}
  pass t x := x t.1.1 = x t.1.2
  sound _ _ hx := hx _ _

section Count

variable {G : Comparisons n}

lemma Comparisons.Test.lt (t : G.Test) : t.1.1 < t.1.2 := by
  obtain ⟨p, k⟩ := t
  by_contra h
  simp only [h, if_false] at k
  exact k.elim0

/-- The tests in `F` of the pair `{i, j}`. -/
noncomputable def between (F : Finset G.Test) (i j : Fin n) : Finset G.Test :=
  F.filter fun t => t.1 = (i, j) ∨ t.1 = (j, i)

lemma between_comm (F : Finset G.Test) (i j) : between F i j = between F j i := by
  unfold between; congr 1; ext t; exact or_comm

lemma between_self (F : Finset G.Test) (i) : between F i i = ∅ := by
  unfold between
  refine Finset.filter_eq_empty_iff.2 fun t _ h => ?_
  have := t.lt
  rcases h with h | h <;> simp [h] at this

/-- For `i < j` the tests of the pair are the copies with the index in a given set. -/
lemma card_between_of_lt (q : ℕ → Prop) {i j : Fin n} (hij : i < j) :
    (between (univ.filter fun t : G.Test => t.1 = (i, j) → q t.2) i j).card
      = ((range (G.count i j)).filter q).card := by
  symm
  refine Finset.card_bij (fun k hk => ⟨(i, j), ⟨k, by
    simp only [hij, if_true]; exact mem_range.1 (mem_filter.1 hk).1⟩⟩) ?_ ?_ ?_
  · intro k hk
    simp only [between, mem_filter, mem_univ, true_and, true_or, and_true, forall_const]
    exact (mem_filter.1 hk).2
  · intro a _ b _ h
    simpa using h
  · rintro ⟨p, k⟩ ht
    simp only [between, mem_filter, mem_univ, true_and] at ht
    obtain ⟨hq, rfl | rfl⟩ := ht
    · have hk := k.2
      simp only [hij, if_true] at hk
      exact ⟨k, mem_filter.2 ⟨mem_range.2 hk, hq rfl⟩, rfl⟩
    · exact absurd (Comparisons.Test.lt (G := G) ⟨(j, i), k⟩) hij.asymm

lemma card_between_univ (i j : Fin n) : (between (univ : Finset G.Test) i j).card = G.count i j := by
  have key : ∀ {i j : Fin n}, i < j →
      (between (univ : Finset G.Test) i j).card = G.count i j := by
    intro i j hij
    have := card_between_of_lt (G := G) (fun _ => True) hij
    simpa using this
  rcases lt_trichotomy i j with h | h | h
  · exact key h
  · subst h; simp [between_self, G.diag]
  · rw [between_comm, key h, G.symm]

/-- The tests of agent `i` in `F`, counted by the other agent. -/
lemma card_own (F : Finset G.Test) (i : Fin n) :
    (F.filter fun t => i = t.1.1 ∨ i = t.1.2).card = ∑ j, (between F i j).card := by
  rw [Finset.card_eq_sum_card_fiberwise (t := univ)
    (f := fun t : G.Test => if t.1.1 = i then t.1.2 else t.1.1) (fun _ _ => by simp)]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  ext t
  have := t.lt
  obtain ⟨⟨a, b⟩, k⟩ := t
  simp only [between, mem_filter, Prod.mk.injEq] at this ⊢
  constructor
  · rintro ⟨⟨hF, h | h⟩, h'⟩
    · subst h; simp at h'; exact ⟨hF, Or.inl ⟨rfl, h'⟩⟩
    · subst h; rw [if_neg this.ne] at h'; exact ⟨hF, Or.inr ⟨h', rfl⟩⟩
  · rintro ⟨hF, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · simp [hF]
    · simp [hF, this.ne]

/-- A set of lost tests as numbers of lost results. -/
noncomputable def lostCount (F : Finset G.Test) : Comparisons n where
  count i j := (between F i j).card
  symm i j := by rw [between_comm]
  diag i := by simp [between_self]

lemma lostCount_size (F : Finset G.Test) : (lostCount F).size = F.card := by
  rw [Finset.card_eq_sum_card_fiberwise (t := univ) (f := fun t : G.Test => t.1)
    (fun _ _ => by simp), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · change (between F i j).card = _
    unfold between
    congr 1
    refine Finset.filter_congr fun t _ => or_iff_left fun h' => ?_
    have := t.lt
    rw [h'] at this
    exact h.asymm this
  · symm
    rw [Finset.card_eq_zero]
    refine Finset.filter_eq_empty_iff.2 fun t _ h' => h ?_
    have := t.lt
    rwa [h'] at this

noncomputable def lossOf {f : ℕ} (F : Finset G.Test) (hF : F.card ≤ f) : Loss G f where
  lost := lostCount F
  le i j := by
    rw [← card_between_univ (G := G)]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
  size_le := by rw [lostCount_size]; exact hF

/-- Every loss counted by pairs is the loss of a set of tests. -/
lemma exists_tests {f : ℕ} (A : Loss G f) : ∃ F : Finset G.Test, lostCount F = A.lost := by
  refine ⟨univ.filter fun t => (t.2 : ℕ) < A.lost.count t.1.1 t.1.2, ?_⟩
  have key : ∀ i j : Fin n, i < j → (between (univ.filter fun t : G.Test =>
      (t.2 : ℕ) < A.lost.count t.1.1 t.1.2) i j).card = A.lost.count i j := by
    intro i j hij
    have h1 := card_between_of_lt (G := G) (fun k => k < A.lost.count i j) hij
    have h2 : (range (G.count i j)).filter (fun k => k < A.lost.count i j)
        = range (A.lost.count i j) := by
      ext k
      have := A.le i j
      simp only [mem_filter, mem_range]
      omega
    have h3 := (congrArg Finset.card h2).trans (card_range _)
    rw [← h3]
    refine Eq.trans ?_ (h1.trans (by congr))
    congr 1
    ext t
    have := t.lt
    simp only [between, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h, h' | h'⟩
      · exact ⟨fun _ => by simpa [h'] using h, Or.inl h'⟩
      · rw [h'] at this; exact absurd this hij.asymm
    · rintro ⟨h, h' | h'⟩
      · exact ⟨by simpa [h'] using h h', Or.inl h'⟩
      · rw [h'] at this; exact absurd this hij.asymm
  have : (lostCount (univ.filter fun t : G.Test =>
      (t.2 : ℕ) < A.lost.count t.1.1 t.1.2)).count = A.lost.count := by
    funext i j
    rcases lt_trichotomy i j with h | h | h
    · exact key i j h
    · subst h; rw [(lostCount _).diag, A.lost.diag]
    · rw [(lostCount _).symm, A.lost.symm]; exact key j i h
  cases hA : A.lost
  rw [hA] at this
  unfold lostCount at this ⊢
  congr

lemma onesAt_add_zerosAt {d f : ℕ} (x : Fin n → Fin d) (A : Loss G f) (i : Fin n) :
    onesAt G x A i + zerosAt G x A i = ∑ j, G.count i j := by
  unfold onesAt zerosAt
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := A.le i j
  split_ifs <;> omega

variable {d : ℕ} (hd : 0 < d)

lemma card_received {f : ℕ} (x : Fin n → Fin d) (F : Finset G.Test) (hF : F.card ≤ f)
    (i : Fin n) : ((equality d hd G).received x true F i).card = onesAt G x (lossOf F hF) i := by
  have h : (equality d hd G).received x true F i
      = (univ.filter fun t : G.Test => x t.1.1 = x t.1.2 ∧ t ∉ F).filter
          fun t => i = t.1.1 ∨ i = t.1.2 := by
    ext t
    simp only [System.received, equality, Set.mem_setOf_eq, mem_filter, mem_univ, true_and]
    tauto
  rw [h, card_own]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hx
  · have h1 : between (univ.filter fun t : G.Test => x t.1.1 = x t.1.2 ∧ t ∉ F) i j
        = between univ i j \ between F i j := by
      ext t
      simp only [between, mem_filter, mem_univ, true_and, mem_sdiff]
      constructor
      · tauto
      · rintro ⟨h1, h2⟩
        refine ⟨⟨?_, by tauto⟩, h1⟩
        rcases h1 with h1 | h1 <;> simp [h1, hx]
    have h2 : between F i j ⊆ between univ i j :=
      Finset.filter_subset_filter _ (Finset.subset_univ _)
    rw [h1, Finset.card_sdiff_of_subset h2, card_between_univ]
    rfl
  · rw [Finset.card_eq_zero]
    refine Finset.filter_eq_empty_iff.2 fun t ht h' => hx ?_
    have := (mem_filter.1 ht).2.1
    rcases h' with h' | h' <;> simp [h'] at this <;> simp [this]

lemma card_own_equality (i : Fin n) :
    ((equality d hd G).own i).card = ∑ j, G.count i j := by
  have := card_own (univ : Finset G.Test) i
  simp only [card_between_univ] at this
  rw [← this]
  unfold System.own
  congr

end Count

/-- **Theorem 2.3.** Some decision rule is exact iff the static criterion
`Exact` of `OneLoss.lean` holds. -/
theorem solvable_iff_exact {d f : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) (G : Comparisons n) :
    (equality d (by omega) G).Solvable f ↔ Exact d f G := by
  have hd0 : 0 < d := by omega
  have zeros : ∀ (x : Fin n → Fin d) (F : Finset G.Test) (hF : F.card ≤ f) (i : Fin n),
      ((equality d hd0 G).own i \ (equality d hd0 G).received x true F i).card
        = zerosAt G x (lossOf F hF) i := by
    intro x F hF i
    have h1 := Finset.card_sdiff_add_card_eq_card ((equality d hd0 G).received_subset x true F i)
    rw [card_received hd0 x F hF, card_own_equality,
      ← onesAt_add_zerosAt x (lossOf F hF)] at h1
    omega
  rw [System.solvable_iff]
  constructor
  · rintro ⟨-, -, h⟩ x ⟨i, j, hij⟩ A
    obtain ⟨F, hFA⟩ := exists_tests A
    have hF : F.card ≤ f := by rw [← lostCount_size, hFA]; exact A.size_le
    obtain ⟨v, h1, h2⟩ := h x (Set.mem_univ _) (fun hx => hij (hx i j)) F hF
    rw [card_received hd0 x F hF] at h1
    rw [zeros x F hF] at h2
    have hA : lossOf F hF = A := by
      cases A; unfold lossOf; congr
    rw [hA] at h1 h2
    exact ⟨v, h1, h2⟩
  · intro h
    have three : ∀ x : Fin n → Fin d, x ∉ (equality d hd0 G).compatible → ∀ F : Finset G.Test,
        F.card ≤ f → ∃ i, 1 ≤ ((equality d hd0 G).received x true F i).card ∧
          f + 1 ≤ ((equality d hd0 G).own i \ (equality d hd0 G).received x true F i).card := by
      intro x hx F hF
      have hx : ∃ i j, x i ≠ x j := by
        by_contra hc
        push_neg at hc
        exact hx hc
      obtain ⟨v, h1, h2⟩ := h x hx (lossOf F hF)
      exact ⟨v, by rwa [card_received hd0 x F hF], by rwa [zeros x F hF]⟩
    refine ⟨?_, fun x _ hx => ?_, fun x _ hx => three x hx⟩
    · obtain ⟨i, -, hi⟩ := three (fun i => if (i : ℕ) = 0 then ⟨0, hd0⟩ else ⟨1, by omega⟩)
        (fun hc => by simpa using hc ⟨0, by omega⟩ ⟨1, by omega⟩) ∅ (by simp)
      exact ⟨i, hi.trans (Finset.card_le_card Finset.sdiff_subset)⟩
    · obtain ⟨i, -, hi⟩ := three x hx ∅ (by simp)
      refine ⟨i, hi.trans (Finset.card_le_card fun t ht => ?_)⟩
      simp only [System.received, System.own, mem_filter, mem_univ, true_and, mem_sdiff,
        notMem_empty, not_false_eq_true, and_true] at ht ⊢
      tauto

/-- **Theorem 5.7 for decision rules.** For two labels, one silent loss and `n ≥ 6` agents, `2n - 1`
is the least number of results with which some local decision rule is exact. -/
theorem isLeast_protocol (hn : 6 ≤ n) :
    IsLeast {k | ∃ G : Comparisons n, (equality 2 (by omega) G).Solvable 1 ∧
      Fintype.card G.Test = k} (2 * n - 1) := by
  have := isLeast_two_labels hn
  simpa only [solvable_iff_exact le_rfl (by omega : 2 ≤ n), Comparisons.card_test] using this

end ExactDiagnosis
