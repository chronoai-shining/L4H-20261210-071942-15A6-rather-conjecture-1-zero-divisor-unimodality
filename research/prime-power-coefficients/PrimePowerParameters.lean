import PrimePowerFinite
import PrimePowerMode

namespace PrimePowerIndependence

open Finset

private theorem weight_sum (p h : ℕ) (hp : 2 ≤ p) :
    (∑ s ∈ range h, rowWeight p (s+1)) = p^h-1 := by
  induction h with
  | zero => simp
  | succ h ih =>
      rw [sum_range_succ, ih, rowWeight, Nat.add_sub_cancel, pow_succ', Nat.sub_mul, one_mul]
      have positive : 0 < p^h := pow_pos (by omega) _
      have hlarge : p^h ≤ p*p^h := by
        simpa using Nat.mul_le_mul_right (p^h) (show 1 ≤ p by omega)
      omega

private theorem row_bound (p e s : ℕ) (hp : 2 ≤ p)
    (hs : s ≤ e/2) : rowSize p e s ≤ lowSize p e := by
  unfold rowSize lowSize
  apply Nat.sub_le_sub_left
  exact Nat.pow_le_pow_right (by omega : 0 < p) (by omega)

theorem coefficient_zero_above {p e k : ℕ} (hp : 2 ≤ p) (hk : lowSize p e + 1 < k) :
    coefficient p e k = 0 := by
  cases k with
  | zero => omega
  | succ j =>
      simp only [coefficient, ← Nat.choose_eq_fast_choose]
      rw [Nat.choose_eq_zero_of_lt (by omega : lowSize p e < j + 1)]
      simp only [zero_add]
      apply sum_eq_zero
      intro s hs
      have smaller := row_bound p e (s+1) hp (by have := mem_range.1 hs; omega)
      rw [Nat.choose_eq_zero_of_lt (by omega : rowSize p e (s+1) < j), mul_zero]

private theorem large_coefficients_have_mode (p e : ℕ) (hp : 2 ≤ p) (he : 4 ≤ e)
    (large : 64 ≤ p^(e/2)) :
    ∃ m, (∀ k < m, coefficient p e k ≤ coefficient p e (k+1)) ∧
      (∀ k ≥ m, coefficient p e (k+1) ≤ coefficient p e k) := by
  let h := e/2
  let M := p^h
  let U := lowSize p e
  have hhalf : 2 ≤ h := by dsimp [h]; omega
  have expRange : h+1 ≤ e-1 ∧ e-1 ≤ 2*h := by dsimp [h]; omega
  have small : M ≤ p^(e-1) := Nat.pow_le_pow_right (by omega : 0 < p) (by omega)
  have hUpper : U ≤ M^2 := by
    have bound : p^(e-1) ≤ p^(2*h) := Nat.pow_le_pow_right (by omega : 0 < p) expRange.2
    have power : p^(2*h) = M^2 := by rw [Nat.mul_comm, pow_mul]
    exact (Nat.sub_le _ _).trans (power ▸ bound)
  have hLower : M ≤ U := by
    have bound : p^(h+1) ≤ p^(e-1) := Nat.pow_le_pow_right (by omega : 0 < p) expRange.1
    have times : 2*M ≤ p^(h+1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ hp
    change M ≤ p^(e-1)-M
    omega
  have even : Even U := by
    change Even (p^(e-1) - p^h)
    rw [Nat.even_sub small, Nat.even_pow' (by omega), Nat.even_pow' (by omega)]
  obtain ⟨m, hm⟩ := even
  have width : U = 2*m := by omega
  let mainWeight := if e % 2 = 0 then rowWeight p h else 0
  let minorIndices := range (if e % 2 = 0 then h-1 else h)
  have minorRange (s : ℕ) (hs : s ∈ minorIndices) : s < h ∧ h+1 ≤ e-(s+1) := by
    have hs' : s < (if e % 2 = 0 then h-1 else h) := mem_range.1 hs
    by_cases parity : e % 2 = 0
    · simp only [ite_eq_left parity] at hs'
      dsimp [h] at *
      omega
    · simp only [ite_eq_right parity] at hs'
      dsimp [h] at *
      omega
  have splitWeighted (f : ℕ → ℕ) :
      (∑ s ∈ range h, rowWeight p (s+1) * f (s+1)) =
        mainWeight * f h + ∑ s ∈ minorIndices, rowWeight p (s+1) * f (s+1) := by
    by_cases parity : e % 2 = 0
    · simp only [mainWeight, minorIndices, ite_eq_left parity]
      conv_lhs => rw [show h = (h-1)+1 by omega, sum_range_succ]
      rw [show h-1+1=h by omega, Nat.add_comm]
    · simp [mainWeight, minorIndices, parity]
  have hWeight : mainWeight + ∑ s ∈ minorIndices, rowWeight p (s+1) ≤ M := by
    have total := weight_sum p h hp
    have eq := splitWeighted (fun _ => 1)
    simp only [mul_one] at eq
    omega
  have hRowsHigh (s : ℕ) (hs : s ∈ minorIndices) : rowSize p e (s+1)+M ≤ 2*m := by
    obtain ⟨_, lower⟩ := minorRange s hs
    have more : 2*M ≤ p^(e-(s+1)) := by
      have exp : p^(h+1) ≤ p^(e-(s+1)) := Nat.pow_le_pow_right (by omega : 0 < p) lower
      exact (show 2*M ≤ p^(h+1) by rw [pow_succ']; exact Nat.mul_le_mul_right _ hp).trans exp
    have upper : p^(e-(s+1)) ≤ p^(e-1) := Nat.pow_le_pow_right (by omega : 0 < p) (by omega)
    rw [← width]
    change p^(e-1)-p^(e-(s+1))+M ≤ p^(e-1)-M
    omega
  have hRowsLow (s : ℕ) (hs : s ∈ minorIndices) : rowSize p e (s+1) = 0 ∨ m ≤ rowSize p e (s+1) := by
    by_cases zero : s = 0
    · left
      simp [zero, rowSize]
    · right
      have low : p^(e-(s+1)) ≤ p^(e-2) :=
        Nat.pow_le_pow_right (by omega : 0 < p) (by omega)
      have twice : 2*p^(e-2) ≤ p^(e-1) := by
        conv_rhs => rw [show e-1=(e-2)+1 by omega, pow_succ']
        exact Nat.mul_le_mul_right _ hp
      have hw : 2*m ≤ p^(e-1) := by rw [← width]; exact Nat.sub_le _ _
      unfold rowSize
      omega
  have coefficientEq : coefficient p e =
      mixture minorIndices (fun s => rowSize p e (s+1)) (fun s => rowWeight p (s+1))
        (2*m) mainWeight := by
    funext k
    cases k with
    | zero => rfl
    | succ j =>
        simp only [coefficient, mixture, ← Nat.choose_eq_fast_choose, ← width]
        have count := splitWeighted (fun s => (rowSize p e s).choose j)
        change (∑ s ∈ range (e/2), rowWeight p (s+1) * (rowSize p e (s+1)).choose j) = _ at count
        rw [count]
        have hMain : mainWeight * (rowSize p e h).choose j = mainWeight * U.choose j := by
          by_cases parity : e % 2 = 0
          · rw [show rowSize p e h = U by
              change p^(e-1) - p^(e-h) = p^(e-1) - p^(e/2)
              rw [show e-h=e/2 by dsimp [h]; omega]]
          · simp [mainWeight, parity]
        rw [hMain]
        rfl
  rw [coefficientEq]
  obtain ⟨mode, _, _, rise, fall⟩ :=
    mixture_mode minorIndices (fun s => rowSize p e (s+1)) (fun s => rowWeight p (s+1))
      M m mainWeight large (width ▸ hLower) (width ▸ hUpper) hWeight hRowsLow hRowsHigh
  exact ⟨mode, rise, fall⟩

theorem large_exponent_no_valley (p e : ℕ) (hp : p.Prime) (he : 4 ≤ e) :
    ∀ j k, j < k → coefficient p e (j+1) < coefficient p e j →
      coefficient p e (k+1) ≤ coefficient p e k := by
  by_cases large : 64 ≤ p^(e/2)
  · obtain ⟨m, rise, fall⟩ := large_coefficients_have_mode p e hp.two_le he large
    intro j k hjk drop
    by_cases hj : j < m
    · exact (not_lt_of_ge (rise j hj) drop).elim
    · exact fall k (by omega)
  · let h := e/2
    let d := e % 2
    have form : 2*h+d=e := by dsimp [h, d]; omega
    have small : p^h < 64 := Nat.lt_of_not_ge large
    have scan := small_prime_power_scan p h d hp (by dsimp [h]; omega) small (by dsimp [d]; omega)
    rw [form] at scan
    intro j k hjk drop
    by_cases hk : k < lowSize p e + 1
    · exact (ThreeFieldSupport.scan_sound _ _ _ _ scan).2 j k (Nat.zero_le _) hjk (by simpa using hk) drop
    · rw [coefficient_zero_above hp.two_le (by omega : lowSize p e + 1 < k+1)]
      exact Nat.zero_le _

end PrimePowerIndependence

#print axioms PrimePowerIndependence.large_exponent_no_valley
