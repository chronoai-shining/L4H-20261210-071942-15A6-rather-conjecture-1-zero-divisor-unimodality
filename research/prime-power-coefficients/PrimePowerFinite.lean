import ThreePrimeFinite

namespace PrimePowerIndependence

open Finset

def lowSize (p e : ℕ) : ℕ := p^(e-1) - p^(e/2)

def rowSize (p e s : ℕ) : ℕ := p^(e-1) - p^(e-s)

def rowWeight (p s : ℕ) : ℕ := (p-1)*p^(s-1)

def coefficient (p e : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => Nat.fast_choose (lowSize p e) (k+1) +
      ∑ s ∈ range (e/2), rowWeight p (s+1) * Nat.fast_choose (rowSize p e (s+1)) k

private def smallCase (p h offset : ℕ) : Bool :=
  if p.Prime ∧ 2 ≤ h ∧ p^h < 64 then
    let e := 2*h+offset
    ThreeFieldSupport.scan (coefficient p e) (lowSize p e + 1) 0 false
  else true

private def exhaustive : Bool :=
  (List.range 64).all fun p => (List.range 6).all fun h =>
    (List.range 2).all fun offset => smallCase p h offset

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem exhaustive_verified : exhaustive = true := by decide

theorem small_prime_power_scan (p h offset : ℕ) (prime : p.Prime)
    (hlarge : 2 ≤ h) (small : p^h < 64) (parity : offset < 2) :
    ThreeFieldSupport.scan (coefficient p (2*h+offset)) (lowSize p (2*h+offset) + 1) 0 false = true := by
  have hp : 2 ≤ p := prime.two_le
  have ph : p < 64 := (Nat.le_pow (by omega : 0 < h)).trans_lt small
  have hh : h < 6 := by
    by_contra! hfail
    have step : 64 ≤ p ^ h := by
      calc
        64 = 2^6 := by decide
        _ ≤ p^6 := Nat.pow_le_pow_left hp _
        _ ≤ p^h := Nat.pow_le_pow_right (by omega : 0 < p) hfail
    omega
  have checkedP := List.all_eq_true.mp exhaustive_verified p (List.mem_range.2 ph)
  have checkedH := List.all_eq_true.mp checkedP h (List.mem_range.2 hh)
  have checkedOffset := List.all_eq_true.mp checkedH offset (List.mem_range.2 parity)
  simpa [smallCase, prime, hlarge, small] using checkedOffset

end PrimePowerIndependence

#print axioms PrimePowerIndependence.small_prime_power_scan
