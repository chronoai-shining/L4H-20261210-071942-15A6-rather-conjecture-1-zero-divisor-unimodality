import BinomialDeficit
import BinomialRatio

open scoped BigOperators

namespace ThreeFieldSupport

noncomputable def weighted (M j : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ m ∈ Finset.range (M+1), w m * (m.choose j : ℝ)

noncomputable def moment (M j l : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ m ∈ Finset.range (M+1), w m * (m.choose j : ℝ) * ((M-m).choose l : ℝ)

private theorem moment_uniform (M j l : ℕ) : moment M j l (fun _ => 1) =
    ((M+1).choose (j+1+l) : ℝ) := by
  simp only [moment, one_mul, ← Nat.cast_mul, ← Nat.cast_sum, binomial_deficit]

private theorem weighted_uniform (M j : ℕ) : weighted M j (fun _ => 1) =
    ((M+1).choose (j+1) : ℝ) := by
  simpa [moment, weighted] using moment_uniform M j 0

private theorem weighted_lower {M j : ℕ} {w : ℕ → ℝ} (h : ∀ m ≤ M, 1 ≤ w m) :
    ((M+1).choose (j+1) : ℝ) ≤ weighted M j w := by
  rw [← weighted_uniform]
  apply Finset.sum_le_sum
  intro m hm
  exact mul_le_mul_of_nonneg_right (h m (Nat.le_of_lt_succ (Finset.mem_range.mp hm))) (by positivity)

private theorem weighted_upper {M j : ℕ} {w : ℕ → ℝ} (h : ∀ m ≤ M, w m ≤ 4) :
    weighted M j w ≤ 4 * ((M+1).choose (j+1) : ℝ) := by
  rw [← weighted_uniform, weighted, weighted, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m hm
  simp only [one_mul]
  exact mul_le_mul_of_nonneg_right (h m (Nat.le_of_lt_succ (Finset.mem_range.mp hm))) (by positivity)

private theorem moment_upper {M j l : ℕ} {w : ℕ → ℝ} (h : ∀ m ≤ M, w m ≤ 4) :
    moment M j l w ≤ 4 * ((M+1).choose (j+1+l) : ℝ) := by
  rw [← moment_uniform, moment, moment, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m hm
  rw [one_mul, ← mul_assoc]
  have hw := h m (Nat.le_of_lt_succ (Finset.mem_range.mp hm))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw (by positivity)) (by positivity)

private theorem wpos {M j : ℕ} {w : ℕ → ℝ} (h : ∀ m ≤ M, 1 ≤ w m) (hj : j ≤ M) :
    0 < weighted M j w := by
  have hb : 0 < (M+1).choose (j+1) := Nat.choose_pos (by omega)
  exact (by exact_mod_cast hb : (0:ℝ) < ((M+1).choose (j+1) : ℝ)).trans_le (weighted_lower h)

private theorem choose_steps (M j : ℕ) (hj : j ≤ M) :
    (((M+1).choose (j+2) : ℕ) : ℝ) * (j+2) =
      (((M+1).choose (j+1) : ℕ) : ℝ) * ((M : ℝ)-j) := by
  have ha := Nat.choose_succ_right_eq (M+1) (j+1)
  rw [Nat.add_sub_add_right] at ha
  exact_mod_cast (show (M+1).choose (j+2) * (j+2) = (M+1).choose (j+1) * (M-j) from ha)

theorem grows_early {M j : ℕ} {w : ℕ → ℝ} (hM : 300 ≤ M) (hj : 6*j ≤ M)
    (lo : ∀ m ≤ M, 1 ≤ w m) (hi : ∀ m ≤ M, w m ≤ 4) :
    weighted M j w ≤ weighted M (j+1) w := by
  have h1 : j ≤ M := by omega
  have h2 : 4*j+8 ≤ M-j := by omega
  have h2' : (4:ℝ)*(j+2) ≤ (M:ℝ)-j := by exact_mod_cast h2
  apply (weighted_upper hi).trans
  apply le_trans _ (weighted_lower (M:=M) (j:=j+1) lo)
  apply (le_of_mul_le_mul_right ?_ (by positivity : (0:ℝ) < j+2))
  rw [choose_steps M j h1]
  rw [mul_comm (4:ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left h2' (by positivity)

private theorem choose_step_point (m j : ℕ) :
    (m.choose (j+1) : ℝ) * (j+1) = (m.choose j : ℝ) * ((m : ℝ)-j) := by
  by_cases h : j ≤ m
  · exact_mod_cast Nat.choose_succ_right_eq m j
  · rw [Nat.choose_eq_zero_of_lt (by omega : m < j), Nat.choose_eq_zero_of_lt (by omega : m < j+1)]
    simp

private theorem deficit_square (d : ℕ) : (d:ℝ)^2 = 2*(d.choose 2 : ℝ) + (d:ℝ) := by
  cases d with
  | zero => norm_num
  | succ d =>
    have h := Nat.choose_succ_right_eq (d+1) 1
    simp only [Nat.choose_one_right, Nat.add_sub_cancel] at h
    have hr : (((d+1).choose 2 : ℕ) : ℝ)*2 = ((d:ℝ)+1)*d := by exact_mod_cast h
    push_cast
    linarith only [hr, show ((d:ℝ)+1)^2 = ((d:ℝ)+1)*d + ((d:ℝ)+1) by ring]

private theorem weighted_step (M j : ℕ) (w : ℕ → ℝ) :
    weighted M (j+1) w * (j+1) = ((M:ℝ)-j)*weighted M j w - moment M j 1 w := by
  unfold weighted moment
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  have h := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  rw [mul_assoc, choose_step_point, Nat.choose_one_right, Nat.cast_sub h]
  ring

private theorem moment_step (M j : ℕ) (w : ℕ → ℝ) :
    moment M (j+1) 1 w * (j+1) =
      ((M:ℝ)-j-1)*moment M j 1 w - 2*moment M j 2 w := by
  unfold moment
  rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  have h := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  have ht := deficit_square (M-m)
  rw [Nat.cast_sub h] at ht
  simp only [Nat.choose_one_right, Nat.cast_sub h]
  calc
    w m * (m.choose (j+1) : ℝ) * ((M:ℝ)-m) * (j+1) =
        w m * ((m.choose (j+1) : ℝ)*(j+1)) * ((M:ℝ)-m) := by ring
    _ = _ := by
      rw [choose_step_point]
      linear_combination -(w m * (m.choose j : ℝ)) * ht

theorem falls_late {M j : ℕ} {w : ℕ → ℝ} (hj : M ≤ 2*j)
    (lo : ∀ m ≤ M, 1 ≤ w m) : weighted M (j+1) w ≤ weighted M j w := by
  unfold weighted
  apply Finset.sum_le_sum
  intro m hm
  have h := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  apply mul_le_mul_of_nonneg_left _ (by linarith [lo m h])
  have hn : (m:ℝ) ≤ (j:ℝ)+(j:ℝ)+1 := by exact_mod_cast (show m ≤ j+j+1 by omega)
  have ht : (m:ℝ)-j ≤ j+1 := by linarith
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<j+1)
  rw [choose_step_point]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

private theorem middle_moments {M j : ℕ} {w : ℕ → ℝ} (hj : M ≤ 6*j) (hM : j ≤ M)
    (lo : ∀ m ≤ M, 1 ≤ w m) (hi : ∀ m ≤ M, w m ≤ 4) :
    moment M j 1 w ≤ 20*weighted M j w ∧
      2*moment M j 2 w + moment M j 1 w ≤ 220*weighted M j w := by
  let C (k : ℕ) : ℝ := ((M+1).choose k : ℝ)
  have hCL : C (j+1) ≤ weighted M j w := weighted_lower lo
  have four1 : moment M j 1 w ≤ 4*C (j+2) := moment_upper hi
  have four2 : moment M j 2 w ≤ 4*C (j+3) := moment_upper hi
  have hJ : (M:ℝ) ≤ 6*(j:ℝ) := by exact_mod_cast hj
  have hstep : C (j+2)*((j:ℝ)+2) = C (j+1)*((M:ℝ)-j) := choose_steps M j hM
  have cap1 : C (j+2) ≤ 5*C (j+1) := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (j:ℝ)+2)
    rw [hstep, mul_assoc, mul_comm (5:ℝ)]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (by unfold C; positivity)
  have cap2 : C (j+3) ≤ 5*C (j+2) := by
    by_cases hj' : j+1 ≤ M
    · have hstep' : C (j+3)*((j:ℝ)+3) = C (j+2)*((M:ℝ)-(j+1)) := by
        convert choose_steps M (j+1) hj' using 1 <;> push_cast <;> ring
      apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (j:ℝ)+3)
      rw [hstep', mul_assoc, mul_comm (5:ℝ)]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) (by unfold C; positivity)
    · unfold C
      rw [Nat.choose_eq_zero_of_lt (by omega : M+1 < j+3)]
      simpa only [Nat.cast_zero] using (mul_nonneg (by norm_num : (0:ℝ) ≤ 5)
        (Nat.cast_nonneg ((M+1).choose (j+2))))
  constructor <;> linarith

private noncomputable def mean (M j : ℕ) (w : ℕ → ℝ) : ℝ :=
  (M:ℝ) - moment M j 1 w / weighted M j w

private noncomputable def variance (M j : ℕ) (w : ℕ → ℝ) : ℝ :=
  (2*moment M j 2 w + moment M j 1 w)/weighted M j w -
    (moment M j 1 w/weighted M j w)^2

private theorem ratio_eq {M j : ℕ} {w : ℕ → ℝ} (h : weighted M j w ≠ 0) :
    weighted M (j+1) w / weighted M j w = (mean M j w - j)/(j+1) := by
  have hn : (j:ℝ)+1 ≠ 0 := by positivity
  have step := weighted_step M j w
  unfold mean
  field_simp
  linear_combination step

private theorem next_mean {M j : ℕ} {w : ℕ → ℝ} (hB : 0 < weighted M j w)
    (hB' : 0 < weighted M (j+1) w) :
    mean M (j+1) w = mean M j w + variance M j w/(mean M j w-j) := by
  have step := weighted_step M j w
  have momentstep := moment_step M j w
  have hn : (j:ℝ)+1 ≠ 0 := by positivity
  have tilt : mean M j w - j = weighted M (j+1) w * (j+1) / weighted M j w := by
    have hr := ratio_eq (ne_of_gt hB : weighted M j w ≠ 0)
    field_simp [hB.ne', hn] at hr ⊢
    linarith
  rw [tilt]
  unfold mean variance
  field_simp [hB.ne', hB'.ne', hn]
  linear_combination moment M j 1 w * step - weighted M j w * momentstep

theorem ratio_decreases {M j : ℕ} {w : ℕ → ℝ} (hM : 300 ≤ M) (hj : M ≤ 6*j)
    (hj' : 2*j ≤ M) (lo : ∀ m ≤ M, 1 ≤ w m) (hi : ∀ m ≤ M, w m ≤ 4) :
    weighted M (j+2) w / weighted M (j+1) w < weighted M (j+1) w / weighted M j w := by
  have pos := wpos lo (show j ≤ M by omega)
  have pos' := wpos lo (show j+1 ≤ M by omega)
  have hMoments := middle_moments hj (by omega : j ≤ M) lo hi
  have meanLower : (M:ℝ)-20 ≤ mean M j w := by
    unfold mean
    have ht := (div_le_iff₀ pos).2 hMoments.1
    linarith
  have varUpper : variance M j w ≤ 220 := by
    unfold variance
    have ht := (div_le_iff₀ pos).2 hMoments.2
    linarith [sq_nonneg (moment M j 1 w/weighted M j w)]
  have hM' : (300:ℝ) ≤ M := by exact_mod_cast hM
  have hJ : (M:ℝ) ≤ 6*(j:ℝ) := by exact_mod_cast hj
  have hJ' : 2*(j:ℝ) ≤ M := by exact_mod_cast hj'
  rw [ratio_eq pos'.ne', ratio_eq pos.ne', next_mean pos pos']
  push_cast
  convert middle_ratio_decreases M j (mean M j w) (variance M j w) hM'
    (by linarith) (by linarith) meanLower varUpper using 1; ring_nf

/-- A nonnegative weighted binomial transform cannot rise after its first strict drop. -/
theorem weighted_no_valley {M j k : ℕ} {w : ℕ → ℝ} (hM : 300 ≤ M) (hjk : j ≤ k)
    (lo : ∀ m ≤ M, 1 ≤ w m) (hi : ∀ m ≤ M, w m ≤ 4)
    (drop : weighted M (j+1) w < weighted M j w) :
    weighted M (k+1) w ≤ weighted M k w := by
  by_cases hLate : M ≤ 2*k
  · exact falls_late hLate lo
  · have hEarly : M ≤ 6*j := by
      by_contra h
      exact drop.not_ge (grows_early hM (by omega) lo hi)
    have strict : ∀ t, j ≤ t → t ≤ k → weighted M (t+1) w < weighted M t w := by
      intro t hjt
      induction t, hjt using Nat.le_induction with
      | base => exact fun _ => drop
      | succ t hm ih =>
        intro ht
        have old := ih (by omega)
        have pos := wpos lo (show t ≤ M by omega)
        have pos' := wpos lo (show t+1 ≤ M by omega)
        have sep := ratio_decreases hM (show M ≤ 6*t by omega) (show 2*t ≤ M by omega) lo hi
        have hLt : weighted M (t+1) w / weighted M t w < 1 :=
          (div_lt_one pos).2 old
        exact (div_lt_one pos').1 (sep.trans hLt)
    exact (strict k hjk le_rfl).le

end ThreeFieldSupport

#print axioms ThreeFieldSupport.grows_early

#print axioms ThreeFieldSupport.falls_late

#print axioms ThreeFieldSupport.ratio_decreases

#print axioms ThreeFieldSupport.weighted_no_valley
