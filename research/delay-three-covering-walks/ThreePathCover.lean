import ThreePathCalendar

namespace YuWeightedBurning

/-- A cover by disjoint paths gives the square-root deadline at delay three with one spare position, or whenever
at most one path has two vertices. -/
theorem ceiling_of_three_disjoint_paths {V : Type*} [Fintype V] {G : SimpleGraph V}
    {w : V → ℕ}
    (delays : ∀ v, w v ≤ 3) {a b : Fin 3 → V} (path : ∀ side, G.Walk (a side) (b side))
    (simple : ∀ side, (path side).IsPath)
    (disjoint : ∀ i j, i ≠ j → ∀ v, v ∈ (path i).support → v ∉ (path j).support)
    (covers : ∀ v, ∃ side, v ∈ (path side).support) :
    let k := ⌈Real.sqrt ((Fintype.card V : ℝ) * 3)⌉₊
    7 ≤ k →
    (k % 3 ≠ 0 ∨ AtMostOneTwo ((path 0).length + 1) ((path 1).length + 1)
      ((path 2).length + 1)) →
    ∃ S : Calendar V, Legal G w S ∧ Completes G w S k := by
  classical
  let k := ⌈Real.sqrt ((Fintype.card V : ℝ) * 3)⌉₊
  change 7 ≤ k → (k % 3 ≠ 0 ∨ AtMostOneTwo ((path 0).length + 1)
    ((path 1).length + 1) ((path 2).length + 1)) →
    ∃ S : Calendar V, Legal G w S ∧ Completes G w S k
  intro deadline condition
  let supports (i : Fin 3) := (path i).support.toFinset
  let sizes (side : Fin 3) := (path side).length + 1
  have pairwise : ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint supports := by
    intro i _ j _ ne
    simpa [supports, Finset.disjoint_left] using disjoint i j ne
  have lengths : ∑ i, ((path i).length + 1) ≤ Fintype.card V := by
    have total := Finset.card_le_univ (Finset.univ.biUnion supports)
    rw [Finset.card_biUnion pairwise] at total
    simpa [supports, List.toFinset_card_of_nodup (simple _).support_nodup] using total
  have sqrtLe : Real.sqrt ((Fintype.card V : ℝ) * 3) ≤ k := Nat.le_ceil _
  have square := Real.sq_sqrt (show 0 ≤ (Fintype.card V : ℝ) * 3 by positivity)
  have nLe : Fintype.card V * 3 ≤ k ^ 2 := by
    exact_mod_cast (show (Fintype.card V : ℝ) * 3 ≤ (k : ℝ) ^ 2 by
      nlinarith [Real.sqrt_nonneg ((Fintype.card V : ℝ) * 3)])
  have cardLe : Fintype.card V ≤ walkCapacity 3 k := by
    have weighted := nLe.trans (sq_le_weighted_walkCapacity (by decide : 0 < 3) k)
    rw [Nat.mul_comm 3 (walkCapacity 3 k)] at weighted
    omega
  have total : sizes 0 + sizes 1 + sizes 2 ≤ Fintype.card V := by
    simpa only [sizes, Fin.sum_univ_three] using lengths
  have fit : ThreePathFits k (sizes 0) (sizes 1) (sizes 2) := by
    have aPos : 1 ≤ sizes 0 := by simp [sizes]
    have bPos : 1 ≤ sizes 1 := by simp [sizes]
    have cPos : 1 ≤ sizes 2 := by simp [sizes]
    by_cases tight : sizes 0 + sizes 1 + sizes 2 = walkCapacity 3 k
    · apply three_paths_fit_at_capacity deadline aPos bPos cPos _ tight
      rcases condition with rem | pattern
      · exfalso
        have h := walkCapacity_identity (by decide : 0 < 3) k
        have q : k % 3 = 1 ∨ k % 3 = 2 := by omega
        rcases q with q | q <;> rw [q] at h <;> norm_num at h <;> omega
      · exact pattern
    · exact three_paths_fit_with_slack (by omega) aPos bPos cPos (by omega)
  refine legal_calendar_of_three_covering_walks (fun side => (path side).getVert)
    ?_ delays ?_ fit
  · intro side i
    by_cases hi : i < (path side).length
    · exact Or.inr ((path side).adj_getVert_succ hi)
    · exact Or.inl (((path side).getVert_of_length_le (i := i) (by omega)).trans
        ((path side).getVert_of_length_le (i := i + 1) (by omega)).symm)
  · intro v
    obtain ⟨side, present⟩ := covers v
    refine ⟨side, (path side).support.idxOf v, ?_, (path side).getVert_support_idxOf present⟩
    have h : (![sizes 0, sizes 1, sizes 2] : Fin 3 → ℕ) side = sizes side := by
      fin_cases side <;> rfl
    rw [h]
    simpa only [sizes, SimpleGraph.Walk.length_support] using List.idxOf_lt_length_iff.mpr present

end YuWeightedBurning

#print axioms YuWeightedBurning.ceiling_of_three_disjoint_paths
