import Mathlib

namespace PrimePowerIndependence

theorem choose_shrink_one (n k : ℕ) (fraction : n + 1 ≤ 5 * k) :
    (n.choose k : ℝ) ≤ (4 / 5 : ℝ) * ((n + 1).choose k : ℝ) := by
  by_cases hk : k ≤ n + 1
  · have identity := congrArg (fun x : ℕ => (x : ℝ)) (Nat.choose_mul_succ_eq n k)
    push_cast [Nat.cast_sub hk] at identity
    have fractionReal : (n : ℝ) + 1 ≤ 5 * (k : ℝ) := by exact_mod_cast fraction
    apply le_of_mul_le_mul_right _ (show (0 : ℝ) < (n : ℝ) + 1 by positivity)
    calc
      (n.choose k : ℝ) * ((n : ℝ) + 1) =
          ((n + 1).choose k : ℝ) * ((n : ℝ) + 1 - (k : ℝ)) := identity
      _ ≤ ((n + 1).choose k : ℝ) * ((4 / 5 : ℝ) * ((n : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ((4 / 5 : ℝ) * ((n + 1).choose k : ℝ)) * ((n : ℝ) + 1) := by ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < k)]
    simp [Nat.choose_eq_zero_of_lt (by omega : n + 1 < k)]

theorem choose_shrink (base deficit k : ℕ) (fraction : base + deficit ≤ 5 * k) :
    (base.choose k : ℝ) ≤ (4 / 5 : ℝ)^deficit * ((base + deficit).choose k : ℝ) := by
  induction deficit with
  | zero => simp
  | succ d ih =>
      have first := ih (by omega)
      have step := choose_shrink_one (base + d) k (by omega)
      calc
        (base.choose k : ℝ) ≤ (4 / 5 : ℝ)^d * ((base + d).choose k : ℝ) := first
        _ ≤ (4 / 5 : ℝ)^d * ((4 / 5 : ℝ) * ((base + d + 1).choose k : ℝ)) :=
          mul_le_mul_of_nonneg_left step (by positivity)
        _ = (4 / 5 : ℝ)^(d + 1) * ((base + (d + 1)).choose k : ℝ) := by
          rw [pow_succ, Nat.add_assoc, mul_assoc]

theorem exponential_suppression (M : ℕ) (large : 64 ≤ M) :
    (M : ℝ) * ((M : ℝ)^2 + 1) * (4 / 5 : ℝ)^M < 1 := by
  induction M, large using Nat.le_induction with
  | base => norm_num
  | succ M large ih =>
      have bound : (64 : ℝ) ≤ (M : ℝ) := by exact_mod_cast large
      let x : ℝ := (M : ℝ) - 64
      have hx : 0 ≤ x := sub_nonneg.2 bound
      have hm : (M : ℝ) = x + 64 := by dsimp [x]; ring
      have step : ((M : ℝ) + 1) * (((M : ℝ) + 1)^2 + 1) * (4 / 5 : ℝ) ≤
          (M : ℝ) * ((M : ℝ)^2 + 1) := by
        rw [hm]
        have difference :
            (x + 64) * ((x + 64)^2 + 1) -
              (x + 64 + 1) * ((x + 64 + 1)^2 + 1) * (4 / 5 : ℝ) =
              (x^3 + 180*x^2 + 10741*x + 212280) / 5 := by ring
        refine sub_nonneg.mp ?_
        rw [difference]
        positivity
      have next := (mul_le_mul_of_nonneg_right step (show 0 ≤ (4 / 5 : ℝ)^M by positivity)).trans_lt ih
      calc
        (↑(M + 1) : ℝ) * (((M + 1 : ℕ) : ℝ)^2 + 1) * (4 / 5 : ℝ)^(M + 1) =
            ((M : ℝ) + 1) * (((M : ℝ) + 1)^2 + 1) * (4 / 5 : ℝ) * (4 / 5 : ℝ)^M := by
          simp only [Nat.cast_add, Nat.cast_one, pow_succ (4 / 5 : ℝ) M]
          ring
        _ < 1 := next

end PrimePowerIndependence

#print axioms PrimePowerIndependence.choose_shrink
#print axioms PrimePowerIndependence.exponential_suppression
