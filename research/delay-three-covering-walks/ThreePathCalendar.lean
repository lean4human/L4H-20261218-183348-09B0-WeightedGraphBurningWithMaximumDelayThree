import ThreePathCapacity
import WalkCalendar

namespace YuWeightedBurning

private def HasCenters (k : ℕ) (lengths : Fin 3 → ℕ) : Prop :=
  ∃ center : ℕ → Fin 3 × ℕ, ∀ side i, i < lengths side →
    ∃ j < k, (center j).1 = side ∧
      i ≤ (center j).2 + j / 3 ∧ (center j).2 ≤ i + j / 3

private theorem extend_centers {k : ℕ} {lengths : Fin 3 → ℕ} (side : Fin 3)
    (h : HasCenters k lengths) :
    HasCenters (k + 1) (Function.update lengths side (lengths side + delayThreeWidth k)) := by
  obtain ⟨previous, covers⟩ := h
  let center (j : ℕ) := if j = k then (side, lengths side + k / 3) else previous j
  refine ⟨center, fun part i hi => ?_⟩
  by_cases old : i < lengths part
  · obtain ⟨j, hj, row, lower, upper⟩ := covers part i old
    exact ⟨j, by omega, by simpa [center, Nat.ne_of_lt hj] using ⟨row, lower, upper⟩⟩
  · have equal : part = side := by
      by_contra different
      rw [Function.update_of_ne different] at hi
      exact old hi
    subst part
    have bound : i < lengths side + delayThreeWidth k := by simpa using hi
    unfold delayThreeWidth at bound
    refine ⟨k, by omega, ?_⟩
    simp only [center, ite_true, true_and]
    omega

private theorem centers_of_slots {k a b c : ℕ} (slots : ThreePathSlots k a b c) :
    HasCenters k ![a, b, c] := by
  induction slots with
  | zero =>
    refine ⟨fun _ => (0, 0), fun side i h => ?_⟩
    fin_cases side <;> simp at h
  | left _ ih =>
    convert extend_centers 0 ih using 1
    funext side
    fin_cases side <;> rfl
  | middle _ ih =>
    convert extend_centers 1 ih using 1
    funext side
    fin_cases side <;> rfl
  | right _ ih =>
    convert extend_centers 2 ih using 1
    funext side
    fin_cases side <;> rfl

/-- The checked assignment of slots gives a legal calendar along three walks. -/
theorem legal_calendar_of_three_covering_walks {V : Type*} {G : SimpleGraph V}
    {w : V → ℕ} {k a b c : ℕ} (walk : Fin 3 → ℕ → V)
    (steps : ∀ side i, walk side i = walk side (i + 1) ∨ G.Adj (walk side i) (walk side (i + 1)))
    (delays : ∀ v, w v ≤ 3)
    (cover : ∀ v, ∃ side i, i < (![a, b, c] : Fin 3 → ℕ) side ∧ walk side i = v)
    (fits : ThreePathFits k a b c) :
    ∃ S : Calendar V, Legal G w S ∧ Completes G w S k := by
  obtain ⟨x, y, z, slots, ha, hb, hc⟩ := fits
  have adequate (side : Fin 3) : (![a, b, c] : Fin 3 → ℕ) side ≤ ![x, y, z] side := by
    fin_cases side <;> assumption
  obtain ⟨center, covered⟩ := centers_of_slots slots
  let S : Calendar V := fun t =>
    let pt := center (k - 1 - t)
    if t < k then some (walk pt.1 pt.2) else none
  apply (completes_iff_legal_completes G w k).mp
  refine ⟨S, fun v => ?_⟩
  obtain ⟨side, i, hi, rfl⟩ := cover v
  obtain ⟨j, hj, sameSide, lower, upper⟩ := covered side i (hi.trans_le (adequate side))
  refine reach_of_center (steps side) delays hj ?_ lower upper
  have flip : k - 1 - (k - 1 - j) = j := by omega
  have inTime : k - 1 - j < k := by omega
  simp [S, flip, inTime, sameSide]

end YuWeightedBurning

#print axioms YuWeightedBurning.legal_calendar_of_three_covering_walks
