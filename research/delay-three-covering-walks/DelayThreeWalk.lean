import WalkCalendar

namespace YuWeightedBurning

/-- The conjectural deadline holds whenever a covering walk uses at most one extra position. -/
theorem ceiling_of_covering_walk_with_one_repeat {V : Type*} [Fintype V] {G : SimpleGraph V}
    {w : V → ℕ} {W : ℕ} (hW : 2 ≤ W) (delay : ∀ v, w v ≤ W)
    {a b : V} (p : G.Walk a b) (covers : ∀ v, v ∈ p.support)
    (short : p.length + 1 ≤ Fintype.card V + 1) :
    ∃ S : Calendar V, Legal G w S ∧
      Completes G w S ⌈Real.sqrt ((Fintype.card V : ℝ) * W)⌉₊ := by
  classical
  let k := ⌈Real.sqrt ((Fintype.card V : ℝ) * W)⌉₊
  have ceilBound : Real.sqrt ((Fintype.card V : ℝ) * W) ≤ k := Nat.le_ceil _
  have square := Real.sq_sqrt (show 0 ≤ (Fintype.card V : ℝ) * W by positivity)
  have enough : Fintype.card V * W ≤ k^2 := by
    exact_mod_cast (show (Fintype.card V : ℝ) * W ≤ (k : ℝ)^2 by
      nlinarith [Real.sqrt_nonneg ((Fintype.card V : ℝ) * W)])
  have card_le : Fintype.card V ≤ walkCapacity W k := by
    have weighted := enough.trans (sq_le_weighted_walkCapacity (by omega : 0 < W) k)
    rw [Nat.mul_comm W (walkCapacity W k)] at weighted
    exact Nat.le_of_mul_le_mul_right weighted (by omega)
  have steps (i : ℕ) :
      p.getVert i = p.getVert (i + 1) ∨ G.Adj (p.getVert i) (p.getVert (i + 1)) := by
    by_cases hi : i < p.length
    · exact Or.inr (p.adj_getVert_succ hi)
    · exact Or.inl ((p.getVert_of_length_le (i := i) (by omega)).trans
        (p.getVert_of_length_le (i := i + 1) (by omega)).symm)
  have index (v : V) : p.support.idxOf v < p.length + 1 := by
    simpa only [SimpleGraph.Walk.length_support] using List.idxOf_lt_length_iff.mpr (covers v)
  change ∃ S : Calendar V, Legal G w S ∧ Completes G w S k
  by_cases fits : p.length + 1 ≤ Fintype.card V
  · refine legal_calendar_of_walk_omitting_position p.getVert steps delay hW
      (m := p.length + 1) (omitted := p.length + 1) ?_ (fits.trans card_le) (by omega)
    exact fun v => ⟨_, index v, (index v).ne, p.getVert_support_idxOf (covers v)⟩
  · let vertexAt : Fin (p.length + 1) → V := fun i => p.getVert i
    have noInjection : ¬ Function.Injective vertexAt := by
      intro injective
      have card := Fintype.card_le_of_injective vertexAt injective
      exact fits (by simpa only [Fintype.card_fin] using card)
    obtain ⟨i, j, same, distinct⟩ := Function.not_injective_iff.mp noInjection
    have distinctIndex : (j : ℕ) ≠ (i : ℕ) :=
      fun eq => distinct (Fin.ext eq.symm)
    have omitted_le : (i : ℕ) ≤ walkCapacity W k := by
      have := i.isLt
      omega
    refine legal_calendar_of_walk_omitting_position p.getVert steps delay hW
      (m := p.length + 1) (omitted := i) ?_ omitted_le (by omega)
    intro v
    by_cases atOmitted : p.support.idxOf v = i
    · refine ⟨j, j.isLt, distinctIndex, ?_⟩
      have first := p.getVert_support_idxOf (covers v)
      rw [atOmitted] at first
      exact same.symm.trans first
    · exact ⟨_, index v, atOmitted, p.getVert_support_idxOf (covers v)⟩

theorem delayThree_of_covering_walk_with_one_repeat {V : Type*} [Fintype V]
    {G : SimpleGraph V} {w : V → ℕ} (delay : maximumDelay w = 3)
    {a b : V} (p : G.Walk a b) (covers : ∀ v, v ∈ p.support)
    (short : p.length + 1 ≤ Fintype.card V + 1) :
    ∃ S : Calendar V, Legal G w S ∧
      Completes G w S ⌈Real.sqrt ((Fintype.card V : ℝ) * maximumDelay w)⌉₊ := by
  apply ceiling_of_covering_walk_with_one_repeat (by omega : 2 ≤ maximumDelay w) _ p covers short
  exact fun v => Finset.le_sup (f := w) (Finset.mem_univ v)

end YuWeightedBurning

#print axioms YuWeightedBurning.ceiling_of_covering_walk_with_one_repeat
#print axioms YuWeightedBurning.delayThree_of_covering_walk_with_one_repeat
