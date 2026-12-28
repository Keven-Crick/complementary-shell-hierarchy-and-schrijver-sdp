import Init
namespace ShellLift

-- Assemble the three local incidence cases.
theorem pay (a b r s U G K D : Nat) (ha : a ≤ 1) (hb : b ≤ 1)
    (empty : a = 1 → b = 0 ∧ r = 0 ∧ s = 0)
    (pair : b = 1 → r = 0 ∧ K + D*s ≤ U)
    (ordinary : a = 0 → b = 0 → G*r + D*s ≤ U) :
    U*a + K*b + G*r + D*s ≤ U := by
  by_cases h : a = 1
  · obtain ⟨h1,h2,h3⟩ := empty h
    simp [h,h1,h2,h3]
  have h0 : a = 0 := by omega
  by_cases g : b = 1
  · obtain ⟨h1,h2⟩ := pair g
    simpa [h0,h1,g] using h2
  have g0 : b = 0 := by omega
  simpa [h0,g0] using ordinary h0 g0

-- The exact one-mark loss, when n - (m-1) = (m+1) C.
theorem mark (m C j v : Nat) (hj : j < m+1)
    (hv : (m+1)*v + m*j ≤ (m+1)*C) : v+j ≤ C := by
  apply Classical.byContradiction
  intro bad
  have le : C+1 ≤ v+j := by omega
  have h := Nat.mul_le_mul_left (m+1) le
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.add_mul m 1 j, Nat.one_mul] at h
  omega

theorem d10 (C n r s : Nat)
    (h : 56*s + (20*C)*r + 15*(n-6)*r ≤ C*(n*(n-1)*(n-2)/6)) :
    (20*C+15*(n-6))*r + 56*s ≤ C*(n*(n-1)*(n-2)/6) := by
  rw [Nat.add_mul]; omega

theorem d12 (C n r s : Nat)
    (h : 210*s + (70*C)*r + 56*(n-8)*r ≤ C*(n*(n-1)*(n-2)*(n-3)/24)) :
    (70*C+56*(n-8))*r + 210*s ≤ C*(n*(n-1)*(n-2)*(n-3)/24) := by
  rw [Nat.add_mul]; omega

theorem audit50 :
    2972117368832 / 117 = 25402712554 ∧
    61378656072630272 / 2417337 = 25391021637 ∧
    2680798327078912 / 106353 = 25206607496 ∧
    25402712554 - 25391021637 = 11690917 ∧
    11690917 ≥ 7987633 ∧
    25391021637 - 25206607496 = 184414141 := by decide

#print axioms pay
#print axioms mark
#print axioms d10
#print axioms d12
#print axioms audit50
end ShellLift
