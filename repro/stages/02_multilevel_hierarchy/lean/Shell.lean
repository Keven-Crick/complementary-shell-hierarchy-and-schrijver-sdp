import Init
namespace ShellHierarchy

-- If two blocks touch, their inside traces cover the mark.
-- u counts common elements inside, v outside, e the uncovered part.
theorem disjoint (a b q u v e : Int)
    (h : a+b-u+e=q) (bound : u+v ≤ a+b-q)
    (hv : 0 ≤ v) (he : 0 ≤ e) : v=0 ∧ e=0 := by omega

theorem blocked (a b q u v : Int)
    (h : a+b+1-u ≤ q) (bound : u+v ≤ a+b-q)
    (hv : 0 ≤ v) : False := by omega

-- cap and loss are measured in whole slots. The residual budget is R + used.
theorem mixed (p deg cap touches R used : Nat) (_hp : 0 < p)
    (cost : p*(deg+touches) ≤ p*cap + R + used)
    (room : R + used < p) : deg+touches ≤ cap := by
  apply Classical.byContradiction
  intro bad
  have h := Nat.mul_le_mul_left p (show cap+1 ≤ deg+touches by omega)
  rw [Nat.mul_add, Nat.mul_one] at h
  omega

theorem refund (p deg cap touches R used : Nat) (_hp : 0 < p)
    (cost : p*(deg+touches) ≤ p*cap + R + used)
    (room : R + used < 2*p) : deg+touches ≤ cap+1 := by
  apply Classical.byContradiction
  intro bad
  have h := Nat.mul_le_mul_left p (show cap+2 ≤ deg+touches by omega)
  rw [Nat.mul_add, Nat.mul_two] at h
  omega

theorem triple (m c s j : Nat)
    (hj : j ≤ 1)
    (h : (m+1)*s + m*j + 3 ≤ (m+1)*c + 1) :
    s+j+1 ≤ c := by
  apply Classical.byContradiction
  intro bad
  have hh := Nat.mul_le_mul_left (m+1) (show c ≤ s+j by omega)
  rw [Nat.mul_add, Nat.add_mul m 1 j, Nat.one_mul] at hh
  omega

-- Strict coefficient ratio after bounding consecutive absolute integrals.
theorem decay (a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    a*b < (b+1)*(a+b-1) := by
  have h := Nat.mul_le_mul_left (b+1) (show a ≤ a+b-1 by omega)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm b a] at h
  omega

theorem cancel (m i x : Int) :
    (m+1)*x - (i+1)*x = (m-i)*x := by
  rw [Int.add_mul, Int.add_mul, Int.sub_mul]
  omega

-- All monetary units cleared by a common positive scaling.
theorem dual (obj base penalty budget disc : Int)
    (h : obj ≤ base) (h1 : penalty ≤ 0) (h2 : 0 ≤ disc)
    (h3 : base - disc*penalty ≤ budget) : obj ≤ budget := by
  have hp := Int.mul_nonneg h2 (show 0 ≤ -penalty by omega)
  rw [Int.mul_neg] at hp
  omega
end ShellHierarchy
