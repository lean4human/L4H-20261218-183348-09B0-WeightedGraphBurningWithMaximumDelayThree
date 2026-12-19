import WalkCapacity

namespace YuWeightedBurning

def delayThreeWidth (j : ℕ) : ℕ := 2 * (j / 3) + 1

/-- Exact totals produced by assigning each available slot to one of three paths. -/
inductive ThreePathSlots : ℕ → ℕ → ℕ → ℕ → Prop
  | zero : ThreePathSlots 0 0 0 0
  | left {k a b c : ℕ} (slots : ThreePathSlots k a b c) :
      ThreePathSlots (k + 1) (a + delayThreeWidth k) b c
  | middle {k a b c : ℕ} (slots : ThreePathSlots k a b c) :
      ThreePathSlots (k + 1) a (b + delayThreeWidth k) c
  | right {k a b c : ℕ} (slots : ThreePathSlots k a b c) :
      ThreePathSlots (k + 1) a b (c + delayThreeWidth k)

def ThreePathFits (k a b c : ℕ) : Prop :=
  ∃ x y z, ThreePathSlots k x y z ∧ a ≤ x ∧ b ≤ y ∧ c ≤ z

private def totals : ℕ → List (ℕ × ℕ × ℕ)
  | 0 => [(0, 0, 0)]
  | k + 1 =>
    (totals k).flatMap fun (a, b, c) =>
      [(a + delayThreeWidth k, b, c), (a, b + delayThreeWidth k, c), (a, b, c + delayThreeWidth k)]

private theorem slots_of_mem_totals {k a b c : ℕ}
    (h : (a, b, c) ∈ totals k) : ThreePathSlots k a b c := by
  induction k generalizing a b c with
  | zero =>
    simp [totals] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact .zero
  | succ k ih =>
    obtain ⟨⟨x, y, z⟩, member, next⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at next
    have prior := ih member
    rcases next with equal | equal | equal
    · injection equal with ha hbc
      injection hbc with hb hc
      subst a b c
      exact .left prior
    · injection equal with ha hbc
      injection hbc with hb hc
      subst a b c
      exact .middle prior
    · injection equal with ha hbc
      injection hbc with hb hc
      subst a b c
      exact .right prior

private def fits (k a b c : ℕ) : Bool :=
  (totals k).any fun (x, y, z) => a ≤ x && b ≤ y && c ≤ z

private theorem fits_sound {k a b c : ℕ} (h : fits k a b c = true) :
    ThreePathFits k a b c := by
  obtain ⟨⟨x, y, z⟩, member, checks⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at checks
  exact ⟨x, y, z, slots_of_mem_totals member, checks.1.1, checks.1.2, checks.2⟩

private theorem fits_mono {k a b c x y z : ℕ}
    (h : ThreePathFits k x y z) (ha : a ≤ x) (hb : b ≤ y) (hc : c ≤ z) :
    ThreePathFits k a b c := by
  obtain ⟨X, Y, Z, slots, hx, hy, hz⟩ := h
  exact ⟨X, Y, Z, slots, ha.trans hx, hb.trans hy, hc.trans hz⟩

private theorem fits_succ {k a b c minimum : ℕ}
    (ha : minimum ≤ a) (hb : minimum ≤ b) (hc : minimum ≤ c)
    (large : 3 * (delayThreeWidth k + minimum) ≤ a + b + c + 2)
    (next : ∀ x y z, minimum ≤ x → minimum ≤ y → minimum ≤ z →
      x + y + z + delayThreeWidth k = a + b + c → ThreePathFits k x y z) :
    ThreePathFits (k + 1) a b c := by
  by_cases left : delayThreeWidth k + minimum ≤ a
  · have widthLe : delayThreeWidth k ≤ a := by omega
    obtain ⟨x, y, z, slots, hx, hy, hz⟩ := next (a - delayThreeWidth k) b c
      (by omega) hb hc (by omega)
    exact ⟨x + delayThreeWidth k, y, z, slots.left, by omega, hy, hz⟩
  by_cases middle : delayThreeWidth k + minimum ≤ b
  · have widthLe : delayThreeWidth k ≤ b := by omega
    obtain ⟨x, y, z, slots, hx, hy, hz⟩ := next a (b - delayThreeWidth k) c
      ha (by omega) hc (by omega)
    exact ⟨x, y + delayThreeWidth k, z, slots.middle, hx, by omega, hz⟩
  · have right : delayThreeWidth k + minimum ≤ c := by omega
    obtain ⟨x, y, z, slots, hx, hy, hz⟩ := next a b (c - delayThreeWidth k)
      ha hb (by omega) (by omega)
    exact ⟨x, y, z + delayThreeWidth k, slots.right, hx, hy, by omega⟩

private def checkBase (k total minimum : ℕ) : Bool :=
  (List.range (total + 1)).all fun a =>
    (List.range (total + 1 - a)).all fun b =>
      let c := total - a - b
      !(minimum ≤ a && minimum ≤ b && minimum ≤ c) || fits k a b c

private theorem base_sound {k total minimum a b c : ℕ}
    (check : checkBase k total minimum = true)
    (ha : minimum ≤ a) (hb : minimum ≤ b) (hc : minimum ≤ c)
    (sum : a + b + c = total) : ThreePathFits k a b c := by
  have outer := List.all_eq_true.mp check a (List.mem_range.mpr (by omega))
  have inner := List.all_eq_true.mp outer b (List.mem_range.mpr (by omega))
  have diff : total - a - b = c := by omega
  rw [diff] at inner
  exact fits_sound (by simpa [ha, hb, hc] using inner)

private theorem block_capacity (k : ℕ) : 3 * (k / 3)^2 ≤ walkCapacity 3 k := by
  have mulLe : 3 * (k / 3) ≤ k := by omega
  have squared := (Nat.pow_le_pow_left mulLe 2).trans
    (sq_le_weighted_walkCapacity (by decide : 0 < 3) k)
  exact Nat.le_of_mul_le_mul_left
    ((show 3 * (3 * (k / 3)^2) = (3 * (k / 3))^2 by ring).le.trans squared) (by decide)

private theorem capacity_mono : Monotone (walkCapacity 3) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [walkCapacity_succ]
  omega

/-- Among the three required lengths, at most one equals two. -/
def AtMostOneTwo (a b c : ℕ) : Prop :=
  (a ≠ 2 ∨ b ≠ 2) ∧ (a ≠ 2 ∨ c ≠ 2) ∧ (b ≠ 2 ∨ c ≠ 2)

instance (a b c : ℕ) : Decidable (AtMostOneTwo a b c) :=
  inferInstanceAs (Decidable ((a ≠ 2 ∨ b ≠ 2) ∧ (a ≠ 2 ∨ c ≠ 2) ∧ (b ≠ 2 ∨ c ≠ 2)))

private def checkExact (k total : ℕ) : Bool :=
  (List.range (total + 1)).all fun a =>
    (List.range (total + 1 - a)).all fun b =>
      let c := total - a - b
      !(1 ≤ a && 1 ≤ b && 1 ≤ c && decide (AtMostOneTwo a b c)) || fits k a b c

set_option maxRecDepth 10000 in
set_option maxHeartbeats 18000000 in
private theorem exact_at_seven : checkExact 7 17 = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 18000000 in
private theorem slack_at_six : checkBase 6 11 1 = true := by decide

private theorem widthTarget (k : ℕ) (hk : 7 ≤ k) :
    3 * (delayThreeWidth k + 3) ≤ walkCapacity 3 (k + 1) + 2 := by
  have low := block_capacity k
  have monotoneBound : 17 ≤ walkCapacity 3 k :=
    (show 17 ≤ walkCapacity 3 7 by decide).trans (capacity_mono hk)
  have quad : 4 * (k / 3) + 9 ≤ walkCapacity 3 k := by
    by_cases small : k / 3 = 2
    · rw [small]
      exact monotoneBound
    · have derived := Nat.mul_le_mul_right (k / 3) (show 9 ≤ 3 * (k / 3) by omega)
      nlinarith only [derived, low, show 3 ≤ k / 3 by omega]
  rw [walkCapacity_succ]
  unfold delayThreeWidth
  omega

private theorem fits_exact (k : ℕ) (hk : 7 ≤ k) :
    ∀ a b c, 1 ≤ a → 1 ≤ b → 1 ≤ c → AtMostOneTwo a b c →
      a + b + c = walkCapacity 3 k → ThreePathFits k a b c := by
  induction k, hk using Nat.le_induction with
  | base =>
    intro a b c ha hb hc pattern sum
    have exactSum : a + b + c = 17 := sum.trans (by decide)
    have outer := List.all_eq_true.mp exact_at_seven a (List.mem_range.mpr (by omega))
    have inner := List.all_eq_true.mp outer b (List.mem_range.mpr (by omega))
    have diff : 17 - a - b = c := by omega
    rw [diff] at inner
    exact fits_sound (by simpa [ha, hb, hc, pattern] using inner)
  | succ k hk ih =>
    intro a b c ha hb hc pattern sum
    have large := widthTarget k hk
    rw [← sum] at large
    rw [walkCapacity_succ] at sum
    change a + b + c = walkCapacity 3 k + delayThreeWidth k at sum
    by_cases left : delayThreeWidth k + 3 ≤ a
    · let a' := a - delayThreeWidth k
      have aq : 3 ≤ a' := by dsimp [a']; omega
      have reduced : AtMostOneTwo a' b c := by
        exact ⟨Or.inl (by omega), Or.inl (by omega), pattern.2.2⟩
      obtain ⟨x, y, z, slots, hx, hy, hz⟩ := ih a' b c (by omega) hb hc reduced
        (by dsimp [a']; omega)
      exact ⟨x + delayThreeWidth k, y, z, slots.left, by dsimp [a'] at hx; omega, hy, hz⟩
    by_cases middle : delayThreeWidth k + 3 ≤ b
    · let b' := b - delayThreeWidth k
      have bq : 3 ≤ b' := by dsimp [b']; omega
      have reduced : AtMostOneTwo a b' c := by
        exact ⟨Or.inr (by omega), pattern.2.1, Or.inl (by omega)⟩
      obtain ⟨x, y, z, slots, hx, hy, hz⟩ := ih a b' c ha (by omega) hc reduced
        (by dsimp [b']; omega)
      exact ⟨x, y + delayThreeWidth k, z, slots.middle, hx, by dsimp [b'] at hy; omega, hz⟩
    · have right : delayThreeWidth k + 3 ≤ c := by omega
      let c' := c - delayThreeWidth k
      have cq : 3 ≤ c' := by dsimp [c']; omega
      have reduced : AtMostOneTwo a b c' := by
        exact ⟨pattern.1, Or.inr (by omega), Or.inr (by omega)⟩
      obtain ⟨x, y, z, slots, hx, hy, hz⟩ := ih a b c' ha hb (by omega) reduced
        (by dsimp [c']; omega)
      exact ⟨x, y, z + delayThreeWidth k, slots.right, hx, hy, by dsimp [c'] at hz; omega⟩

private theorem fits_with_slack (k : ℕ) (hk : 6 ≤ k) :
    ∀ a b c, 1 ≤ a → 1 ≤ b → 1 ≤ c → a + b + c + 1 = walkCapacity 3 k →
      ThreePathFits k a b c := by
  induction k, hk using Nat.le_induction with
  | base => exact fun a b c ha hb hc sum =>
      base_sound slack_at_six ha hb hc (by
        have h : walkCapacity 3 6 = 12 := by decide
        omega)
  | succ k hk ih =>
    intro a b c ha hb hc sum
    apply fits_succ ha hb hc _ _
    · have low := block_capacity k
      have mul := Nat.mul_le_mul_right (k / 3) (show 6 ≤ 3 * (k / 3) by omega)
      rw [walkCapacity_succ] at sum
      simp [delayThreeWidth]
      nlinarith only [low, mul, sum, show 2 ≤ k / 3 by omega]
    · intro x y z hx hy hz same
      apply ih x y z hx hy hz
      rw [walkCapacity_succ] at sum
      change a + b + c + 1 = walkCapacity 3 k + delayThreeWidth k at sum
      omega

theorem three_paths_fit_at_capacity {k a b c : ℕ}
    (hk : 7 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (lengths : AtMostOneTwo a b c) (total : a + b + c = walkCapacity 3 k) :
    ThreePathFits k a b c := fits_exact k hk a b c ha hb hc lengths total

theorem three_paths_fit_with_slack {k a b c : ℕ}
    (hk : 6 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (bound : a + b + c < walkCapacity 3 k) : ThreePathFits k a b c := by
  let c' := walkCapacity 3 k - a - b - 1
  have increase : c ≤ c' := by dsimp [c']; omega
  have exactCap : a + b + c' + 1 = walkCapacity 3 k := by dsimp [c']; omega
  exact fits_mono (fits_with_slack k hk a b c' ha hb (hc.trans increase) exactCap) le_rfl le_rfl increase

end YuWeightedBurning

#print axioms YuWeightedBurning.three_paths_fit_at_capacity
#print axioms YuWeightedBurning.three_paths_fit_with_slack
