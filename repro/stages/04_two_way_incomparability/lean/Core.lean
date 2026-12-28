import Init
namespace Wave18

-- Distinct neighbors seen from an anchor, inside its complementary ball.
theorem fourth (p r n total pairs union : Int)
    (hn : n = 3*p+r) (hr : 3*r < p)
    (hi : total ≤ 4*(p+r)) (hd : 6*pairs ≤ 9*total-36*p)
    (hu : total-pairs ≤ union) (ht : union ≤ n) : False := by omega

-- A zero residue plus a strict local obstruction refunds a whole lattice step.
theorem lattice (s gamma : Int) (hp : 0 < s) (_hg : 0 < gamma)
    (h : s%gamma = 0) : gamma ≤ s := by
  by_cases k : s < gamma
  · rw [Int.emod_eq_of_lt (by omega) k] at h
    omega
  · omega

-- Higher contact law after denominators have been cleared.
theorem contact (a b t y T delta : Int)
    (e : a*t=b) (h : a*y ≤ b) (p : 0 < a)
    (ht : T=t-y) (hd : delta=b-a*y) : 0 ≤ T ∧ delta=a*T := by
  have u : y ≤ t := by
    by_cases r : t < y
    · have k := Int.mul_lt_mul_of_pos_left r p
      omega
    omega
  constructor
  · omega
  · rw [ht,Int.mul_sub,e,hd]

-- Compression to residue endpoints and their convex interpolation.
theorem chord (x y z b s h k j u v : Int)
    (p : 0 ≤ u) (q : 0 ≤ v)
    (a : b*x+s ≤ h) (c : b*y+s ≤ k)
    (m : (u+v)*z = u*x+v*y) (l : (u+v)*j = u*h+v*k) :
    (u+v)*(b*z+s) ≤ (u+v)*j := by
  have A := Int.mul_le_mul_of_nonneg_left a p
  have B := Int.mul_le_mul_of_nonneg_left c q
  rw [l,Int.mul_add,Int.mul_left_comm (u+v) b z,m]
  rw [Int.mul_add,Int.mul_left_comm u b x] at A
  grind

-- Expansion around a formal Lloyd contact.
theorem lloyd (n z a b P F ball : Int)
    (h0 : F = n*n*(n*n-a)*(n*n-b))
    (h1 : P = (15*n*n*n-30*n*n+16*n) - (a+b)*(3*n*n-2*n) + a*b*n)
    (h2 : 6*ball = n*(n*n-3*n+8))
    (h3 : z = 3*n-8) :
    6*(F-ball*P) = 6*(n*n-ball*n)*(a-z)*(b-z) := by
  rw [h0,h1,h3]
  grind

-- Degree-two character test on the projected full-cube three-point program.
theorem orbit (d b14 b10 cross trace T : Int)
    (h : 0 ≤ trace-4*cross+24*b14)
    (t : trace ≤ 524288*d) (c : 12*b14-4*T ≤ cross)
    (e : T ≤ 2520*b10) : 24*b14 ≤ 524288*d+40320*b10 := by omega

-- The actual positive multipliers in the n=18 upper certificate.
theorem separate (a b c d e f total scale : Int)
    (t : total = scale+a+b+c+d+e+f)
    (nonb : 0 ≤ b) (none : 0 ≤ e) (nonf : 0 ≤ f)
    (first : 0 ≤ 18*scale+2*a-2*b-6*c-10*d-14*e-18*f)
    (second : 0 ≤ 153*scale-7*a-7*b+9*c+41*d+89*e+153*f)
    (third : 0 ≤ 816*scale-16*a+16*b+16*c-80*d-336*e-816*f)
    (extra : 24*d ≤ 524288*(153*scale-7*a-7*b+9*c+41*d+89*e+153*f)+40320*b) :
    15625*total ≤ 1272727*scale := by omega
end Wave18
#print axioms Wave18.fourth
#print axioms Wave18.lattice
#print axioms Wave18.contact
#print axioms Wave18.chord
#print axioms Wave18.lloyd
#print axioms Wave18.orbit
#print axioms Wave18.separate
