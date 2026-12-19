import PrimePowerParameters
import PrimePowerCardinality

namespace PrimePowerIndependence

open Finset
open scoped Classical

private theorem short_no_valley (p e : ℕ) (hp : 2 ≤ p) (positive : 1 ≤ e) (he : e < 4) :
    ∀ j k, j < k → coefficient p e (j+1) < coefficient p e j →
      coefficient p e (k+1) ≤ coefficient p e k := by
  intro j k hjk drop
  by_cases h3 : e = 3
  · subst e
    let U := lowSize p 3
    have afterOne (t : ℕ) : coefficient p 3 (t+2) = U.choose (t+2) := by
      simp [coefficient, rowSize, Nat.choose_eq_zero_of_lt, ← Nat.choose_eq_fast_choose, U]
    have atOne : coefficient p 3 1 = U+(p-1) := by
      simp [coefficient, rowWeight, ← Nat.choose_eq_fast_choose, U]
    have hU : U = p^2-p := by simp [U, lowSize]
    have notFirst : j ≠ 0 := by
      intro eq
      subst j
      change coefficient p 3 1 < 1 at drop
      rw [atOne] at drop
      omega
    have afterTwo : ∀ t ≥ 2, U ≤ 2*t+1 →
        coefficient p 3 (t+1) ≤ coefficient p 3 t := by
      intro t ht late
      obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' ht
      have next : U.choose (a+2+1) ≤ U.choose (a+2) := by
        apply Nat.le_of_mul_le_mul_right _ (show 0 < a+2+1 by omega)
        rw [Nat.choose_succ_right_eq]
        exact Nat.mul_le_mul_left _ (by omega)
      rw [show a+2+1=(a+1)+2 by omega] at *
      simpa only [afterOne] using next
    by_cases isTwo : p = 2
    · have value : U = 2 := by simpa [isTwo] using hU
      exact afterTwo k (by omega) (by omega)
    · have pp : 3 ≤ p := by omega
      have twoP : 2*p ≤ U := by
        rw [hU, pow_two]
        have step := Nat.mul_le_mul_left p pp
        omega
      have atLeastSix : 6 ≤ U := by omega
      have atTwo : coefficient p 3 1 ≤ coefficient p 3 2 := by
        rw [atOne, show (2 : ℕ) = 0 + 2 from rfl, afterOne, Nat.zero_add]
        have gain : U*2 ≤ U.choose 2 := by
          apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 2)
          rw [Nat.choose_succ_right_eq U 1, Nat.choose_one_right, Nat.mul_assoc]
          exact Nat.mul_le_mul_left _ (by omega)
        omega
      have atLeastTwo : 2 ≤ j := by
        by_contra! h
        have e : j = 1 := by omega
        subst j
        exact not_lt_of_ge atTwo drop
      have crossed : U/2 ≤ j := by
        by_contra! small
        obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' atLeastTwo
        have grows : U.choose (a+2) ≤ U.choose (a+2+1) :=
          Nat.choose_le_succ_of_lt_half_left small
        have drop' : U.choose ((a+1)+2) < U.choose (a+2) := by
          have decomp : a+2+1 = (a+1)+2 := by omega
          rwa [decomp, afterOne, afterOne] at drop
        exact not_lt_of_ge grows drop'
      exact afterTwo k (by omega) (by omega)
  · have low : lowSize p e = 0 := by
      have form : e=1 ∨ e=2 := by omega
      rcases form with rfl | rfl <;> simp [lowSize]
    have small : lowSize p e+1 < k+1 := by omega
    rw [coefficient_zero_above hp small]
    exact Nat.zero_le _

private theorem has_mode (f : ℕ → ℕ) (d : ℕ)
    (h : ∀ j k, j < k → f (j+1) < f j → f (k+1) ≤ f k) :
    ∃ m : ℕ, m ≤ d ∧ MonotoneOn f (Set.Iic m) ∧ AntitoneOn f (Set.Icc m d) := by
  classical
  by_cases drop : ∃ j, j < d ∧ f (j+1) < f j
  · let m := Nat.find drop
    have hm := Nat.find_spec drop
    refine ⟨m, hm.1.le, ?_, ?_⟩
    · apply monotoneOn_of_le_succ (Set.ordConnected_Iic : (Set.Iic m).OrdConnected)
      intro j _ _ hj
      have hjm : j < m := by
        exact Nat.lt_of_succ_le hj
      exact Nat.le_of_not_gt fun hd => Nat.find_min drop hjm ⟨hjm.trans hm.1, hd⟩
    · apply antitoneOn_of_succ_le (Set.ordConnected_Icc : (Set.Icc m d).OrdConnected)
      intro j _ hj _
      rcases Nat.eq_or_lt_of_le hj.1 with rfl | hj'
      · exact hm.2.le
      · exact h _ _ hj' hm.2
  · refine ⟨d, le_rfl, ?_, ?_⟩
    · apply monotoneOn_of_le_succ (Set.ordConnected_Iic : (Set.Iic d).OrdConnected)
      intro j _ _ hj
      exact Nat.le_of_not_gt fun hd => drop ⟨j, Nat.lt_of_succ_le hj, hd⟩
    · intro x hx y hy hxy
      have equal : x=y := by have := hx.1; have := hy.2; omega
      rw [equal]

/-- The frozen zero-divisor graph assertion on all prime-power moduli. -/
theorem prime_power_unimodal (p e : ℕ) (prime : p.Prime) (positive : 1 ≤ e) :
    letI : NeZero (p^e) := ⟨pow_ne_zero _ prime.ne_zero⟩
    let G := RatherConjectureOne.graph (p^e)
    let a := RatherConjectureOne.coefficient G
    ∃ m : ℕ, m ≤ G.indepNum ∧ MonotoneOn a (Set.Iic m) ∧ AntitoneOn a (Set.Icc m G.indepNum) := by
  dsimp only
  let : Fact p.Prime := ⟨prime⟩
  let : NeZero (p^e) := ⟨pow_ne_zero _ prime.ne_zero⟩
  apply has_mode
  have formula (k : ℕ) := prime_power_coefficients (p := p) positive k
  intro j k hjk
  rw [formula, formula, formula, formula]
  by_cases large : 4 ≤ e
  · exact large_exponent_no_valley p e prime large j k hjk
  · exact short_no_valley p e prime.two_le positive (by omega) j k hjk

end PrimePowerIndependence

#print axioms PrimePowerIndependence.prime_power_unimodal
