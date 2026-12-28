import Init
namespace Intersection

-- All scalars have cleared denominators.
theorem anchored (total chosen : Int) (h : chosen ≤ total) :
    0 ≤ total - chosen := by omega

theorem price (p slack : Int) (hp : 0 ≤ p) (hs : 0 ≤ slack) :
    0 ≤ p * slack := Int.mul_nonneg hp hs

theorem tracePair (a b c x y z : Int) :
    a*x + b*y + b*y + c*z = a*x + 2*b*y + c*z := by grind

theorem pivot (a b c x y : Int) :
    a * (a*x*x + 2*b*x*y + c*y*y) =
    (a*x + b*y)^2 + (a*c - b*b)*y*y := by grind

theorem absorb (r z x : Int) (hr : 0 ≤ r) (hz : z ≤ x) :
    r*z ≤ r*x := Int.mul_le_mul_of_nonneg_left hz hr

theorem close (D e C M slack : Int) (hs : 0 ≤ slack)
    (h : D*M + slack ≤ C + e*(M-1)) :
    (D-e)*M ≤ C-e := by
  rw [Int.sub_mul] 
  rw [Int.mul_sub, Int.mul_one] at h
  omega

theorem integerCut (D e C M U : Int) (hp : e < D)
    (hc : (D-e)*M ≤ C-e) (hu : C-e < (D-e)*(U+1)) : M ≤ U := by
  apply Classical.byContradiction
  intro h
  have hh := Int.mul_le_mul_of_nonneg_left (show U+1 ≤ M by omega)
    (show 0 ≤ D-e by omega)
  omega
end Intersection
