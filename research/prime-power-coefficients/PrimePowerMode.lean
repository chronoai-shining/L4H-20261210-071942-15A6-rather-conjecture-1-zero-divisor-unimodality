import BinomialSuppression

namespace PrimePowerIndependence

open Finset

private theorem choose_falls (n k : ℕ) (late : n ≤ 2*k+1) :
    n.choose (k+1) ≤ n.choose k := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
  rw [Nat.choose_succ_right_eq]
  exact Nat.mul_le_mul_left _ (by omega)

private theorem base_gain (n k : ℕ) (early : 2*k+2 ≤ n) :
    (n.choose k : ℝ) / ((n : ℝ)+1) ≤ (n.choose (k+1) : ℝ) - (n.choose k : ℝ) := by
  have identity := congrArg (fun x : ℕ => (x : ℝ)) (Nat.choose_succ_right_eq n k)
  have hkn : k ≤ n := by omega
  push_cast [Nat.cast_sub hkn] at identity
  have increment : (n.choose k : ℝ) ≤
      ((n.choose (k+1) : ℝ) - (n.choose k : ℝ)) * ((k : ℝ)+1) := by
    calc
      (n.choose k : ℝ) = (n.choose k : ℝ) * 1 := (mul_one _).symm
      _ ≤ (n.choose k : ℝ) * ((n : ℝ)-2*(k : ℝ)-1) := by
        have earlyReal : 2*(k : ℝ)+2 ≤ (n : ℝ) := by exact_mod_cast early
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ((n.choose (k+1) : ℝ) - (n.choose k : ℝ)) * ((k : ℝ)+1) := by
        linear_combination -identity
  have nonnegative : 0 ≤ (n.choose (k+1) : ℝ) - (n.choose k : ℝ) := by
    have sign : 0 ≤ ((n.choose (k+1) : ℝ) - (n.choose k : ℝ)) * ((k : ℝ)+1) :=
      (Nat.cast_nonneg _).trans increment
    exact nonneg_of_mul_nonneg_left sign (by positivity)
  apply (div_le_iff₀ (by positivity)).2
  exact increment.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.succ_le_succ hkn) nonnegative)

private noncomputable def shiftedSum {ι : Type*} (indices : Finset ι) (rows weights : ι → ℕ)
    (k : ℕ) : ℕ :=
  ∑ i ∈ indices, weights i * (rows i).choose k

noncomputable def mixture {ι : Type*} (indices : Finset ι) (rows weights : ι → ℕ)
    (width mainWeight : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => width.choose (k+1) +
      (mainWeight * width.choose k + shiftedSum indices rows weights k)

theorem mixture_mode {ι : Type*} (indices : Finset ι) (rows weights : ι → ℕ)
    (M m mainWeight : ℕ) (large : 64 ≤ M) (widthLow : M ≤ 2*m) (widthHigh : 2*m ≤ M^2)
    (weightsTotal : mainWeight + ∑ i ∈ indices, weights i ≤ M)
    (rowsLow : ∀ i ∈ indices, rows i = 0 ∨ m ≤ rows i)
    (rowsHigh : ∀ i ∈ indices, rows i + M ≤ 2*m) :
    let a := mixture indices rows weights (2*m) mainWeight
    ∃ mode, m ≤ mode ∧ mode ≤ m+1 ∧
      (∀ k < mode, a k ≤ a (k+1)) ∧ (∀ k ≥ mode, a (k+1) ≤ a k) := by
  let a := mixture indices rows weights (2*m) mainWeight
  have rise : ∀ k < m, a k ≤ a (k+1) := by
    intro k hk
    rcases k with _ | k
    · simp only [a, mixture, Nat.zero_add, Nat.choose_one_right, Nat.choose_zero_right]
      omega
    · rcases k with _ | j
      · have cap : (2*m)*2 ≤ (2*m).choose 2 := by
          apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 2)
          rw [show (2 : ℕ) = 1 + 1 by decide, Nat.choose_succ_right_eq, Nat.choose_one_right]
          rw [Nat.mul_assoc]
          exact Nat.mul_le_mul_left _ (by omega)
        simp only [a, mixture, Nat.choose_one_right, Nat.choose_zero_right, Nat.zero_add, mul_one,
          shiftedSum]
        change 2*m + (mainWeight + ∑ i ∈ indices, weights i) ≤
          (2*m).choose 2 + (mainWeight * (2*m) + ∑ i ∈ indices, weights i * rows i)
        omega
      · change a (j+2) ≤ a (j+3)
        have baseRise : (2*m).choose (j+2) ≤ (2*m).choose (j+3) :=
          Nat.choose_le_succ_of_lt_half_left (by omega)
        have shiftedRise : (2*m).choose (j+1) ≤ (2*m).choose (j+2) :=
          Nat.choose_le_succ_of_lt_half_left (by omega)
        by_cases sparse : 5*(j+1) < 2*m
        · have otherRise : shiftedSum indices rows weights (j+1) ≤
              shiftedSum indices rows weights (j+2) := by
            apply sum_le_sum
            intro i hi
            apply Nat.mul_le_mul_left
            rcases rowsLow i hi with zero | big
            · simp [zero]
            · exact Nat.choose_le_succ_of_lt_half_left (by omega)
          exact Nat.add_le_add baseRise
            (Nat.add_le_add (Nat.mul_le_mul_left _ shiftedRise) otherRise)
        · have suppressed (i : ι) (hi : i ∈ indices) :
              ((rows i).choose (j+1) : ℝ) ≤
                (4/5 : ℝ)^M * ((2*m).choose (j+1) : ℝ) := by
            have rowBound := rowsHigh i hi
            have split : rows i + (2*m - rows i) = 2*m := by omega
            have shrunk := choose_shrink (rows i) (2*m - rows i) (j+1) (by omega)
            rw [split] at shrunk
            refine shrunk.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
            exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          have sumBound :
              (shiftedSum indices rows weights (j+1) : ℝ) ≤
                (M : ℝ) * (4/5 : ℝ)^M * ((2*m).choose (j+1) : ℝ) := by
            simp only [shiftedSum, Nat.cast_sum, Nat.cast_mul]
            calc
              ∑ i ∈ indices, (weights i : ℝ) * ((rows i).choose (j+1) : ℝ) ≤
                  ∑ i ∈ indices, (weights i : ℝ) *
                    ((4/5 : ℝ)^M * ((2*m).choose (j+1) : ℝ)) := by
                exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (suppressed i hi) (by positivity)
              _ ≤ (M : ℝ) * (4/5 : ℝ)^M * ((2*m).choose (j+1) : ℝ) := by
                rw [← sum_mul, mul_assoc]
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                have total : (∑ i ∈ indices, weights i) ≤ M := by omega
                exact_mod_cast total
          have expBound : (M : ℝ) * (4/5 : ℝ)^M ≤ 1 / ((2*m : ℕ) + 1 : ℝ) := by
            apply (le_div_iff₀ (by positivity)).2
            have widthReal : ((2*m : ℕ) : ℝ) ≤ (M : ℝ)^2 := by exact_mod_cast widthHigh
            calc
              (M : ℝ) * (4/5 : ℝ)^M * ((2*m : ℕ) + 1 : ℝ) ≤
                  (M : ℝ) * (4/5 : ℝ)^M * ((M : ℝ)^2 + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
              _ ≤ 1 := by
                rw [mul_assoc, mul_comm ((4/5 : ℝ)^M), ← mul_assoc]
                exact (exponential_suppression M large).le
          have mainGain := base_gain (2*m) (j+2) (by omega)
          have combined :
              (shiftedSum indices rows weights (j+1) : ℝ) ≤
                ((2*m).choose (j+3) : ℝ) - ((2*m).choose (j+2) : ℝ) := by
            calc
              _ ≤ _ := sumBound
              _ ≤ (1 / ((2*m : ℕ) + 1 : ℝ)) * ((2*m).choose (j+2) : ℝ) :=
                mul_le_mul expBound (by exact_mod_cast shiftedRise) (by positivity) (by positivity)
              _ = ((2*m).choose (j+2) : ℝ) / ((2*m : ℕ) + 1 : ℝ) := by ring
              _ ≤ _ := mainGain
          have floor : (2*m).choose (j+2) + shiftedSum indices rows weights (j+1) ≤
              (2*m).choose (j+3) := by
            exact_mod_cast (show ((2*m).choose (j+2) : ℝ) +
              (shiftedSum indices rows weights (j+1) : ℝ) ≤ ((2*m).choose (j+3) : ℝ) by linarith)
          have main := Nat.mul_le_mul_left mainWeight shiftedRise
          change (2*m).choose (j+2) +
              (mainWeight * (2*m).choose (j+1) + shiftedSum indices rows weights (j+1)) ≤
            (2*m).choose (j+3) +
              (mainWeight * (2*m).choose (j+2) + shiftedSum indices rows weights (j+2))
          omega
  have fall : ∀ k ≥ m+1, a (k+1) ≤ a k := by
    intro k hk
    cases k with
    | zero => omega
    | succ j =>
        have base := choose_falls (2*m) (j+1) (by omega)
        have main := Nat.mul_le_mul_left mainWeight (choose_falls (2*m) j (by omega))
        have minor : shiftedSum indices rows weights (j+1) ≤ shiftedSum indices rows weights j := by
          apply sum_le_sum
          intro i hi
          have cap := rowsHigh i hi
          exact Nat.mul_le_mul_left _ (choose_falls _ _ (by omega))
        exact Nat.add_le_add base (Nat.add_le_add main minor)
  by_cases up : a m ≤ a (m+1)
  · refine ⟨m+1, by omega, le_rfl, ?_, fall⟩
    intro k hk
    rcases Nat.eq_or_lt_of_le (show k ≤ m by omega) with rfl | small
    · exact up
    · exact rise k small
  · refine ⟨m, le_rfl, by omega, rise, ?_⟩
    intro k hk
    rcases Nat.eq_or_lt_of_le hk with rfl | bigger
    · exact (Nat.lt_of_not_ge up).le
    · exact fall k (by omega)

end PrimePowerIndependence

#print axioms PrimePowerIndependence.mixture_mode
