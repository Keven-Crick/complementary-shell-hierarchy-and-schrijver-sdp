import Init
namespace Wave17

-- Use the total of rounded site degrees, with arbitrary multiplicities.
theorem aggregate (B gR P L H : Int)
    (E : 2*(B-gR)=5*P+L) (eH : H=P/6) :
    2*(B-gR-15*H)=L+5*(P%6) := by omega

theorem markLoss (B paid slack step : Int)
    (nonneg : 0 ≤ slack) (h : B-paid=slack) (hs : 0 < step)
    (hm : paid%step=0) : B%step ≤ slack := by
  have h0 : B = paid+slack := by omega
  rw [h0, Int.add_emod, hm, Int.zero_add, Int.emod_emod]
  have h1 : 0 ≤ step := by omega
  have h2 := Int.mul_nonneg h1 (Int.ediv_nonneg nonneg h1)
  rw [Int.emod_def]
  omega

-- At distance ten two exceptional vertex labels cannot coexist.
theorem clique (a b e f g : Int)
    (ha : (1-a-e)%3=0) (hb : (1-b-f)%3=0)
    (hc : (1-a-b-g)%3=0)
    (he : 0 ≤ e ∧ e ≤ 1) (hf : 0 ≤ f ∧ f ≤ 1)
    (hg : 0 ≤ g ∧ g ≤ 1) : e=1 ∨ f=1 := by omega

theorem missing (n c D : Int) (hn : n=5*c+3) (h : D ≤ c) :
    n-1-5*D ≥ 2 := by omega

-- A clean (s+3)-set has odd many s-faces and a defect of at least two.
theorem overlap (count residual multiples : Int) (h : count%2=1)
    (r : 0 ≤ residual) (e : (residual-2*count-4*multiples)%4=0) :
    2 ≤ residual := by omega

theorem exceptional (count residual multiples exceptions : Int)
    (h : count%2=1) (r : 0 ≤ residual) (b : 0 ≤ exceptions)
    (e : exceptions=0 → (residual-2*count-4*multiples)%4=0) :
    2 ≤ residual+2*exceptions := by
  by_cases z : exceptions=0
  · have hh := overlap count residual multiples h r (e z)
    omega
  · omega

-- Cleared debt incurred by all leading contacts.
theorem annihilate (N i m comb next : Int)
    (hm : m+2=4*N) (h : (m-i)*comb=4*next) :
    (i+2)*comb=4*(N*comb-next) := by
  have e : i+2=4*N-(m-i) := by omega
  rw [e, Int.sub_mul, h, Int.mul_assoc, Int.mul_sub]

-- Premises are in scaled units after applying the two spectral selectors.
theorem price (objective grid cap paid fee bound : Int)
    (h : objective ≤ grid + fee*paid) (k : paid ≤ cap)
    (hf : 0 ≤ fee) (b : grid+fee*cap ≤ bound) : objective ≤ bound := by
  have l := Int.mul_le_mul_of_nonneg_left k hf
  omega
end Wave17
