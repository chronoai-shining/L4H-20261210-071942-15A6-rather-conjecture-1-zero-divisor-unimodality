import Mathlib

namespace ThreeFieldSupport

/-- The multiplier needed to overcome a variance of at most 220 in the middle range. -/
theorem middle_variance_bound (M j μ : ℝ) (hM : 300 ≤ M) (hj : M/6 ≤ j) (hj' : j ≤ M/2)
    (hμ : M-20 ≤ μ) : 220*(j+1) < (μ+1)*(μ-j) := by
  have hright : (5/6)*(j+1) ≤ μ-j := by linarith
  have hμ' : 264 < μ+1 := by linarith
  have hpos : 0 < j+1 := by linarith
  calc
    220*(j+1) = 264*((5/6)*(j+1)) := by ring
    _ < (μ+1)*((5/6)*(j+1)) := mul_lt_mul_of_pos_right hμ' (by positivity)
    _ ≤ (μ+1)*(μ-j) := mul_le_mul_of_nonneg_left hright (by linarith)

/-- The ratio of two consecutive transformed coefficients decreases in the middle interval. -/
theorem middle_ratio_decreases (M j μ v : ℝ) (hM : 300 ≤ M) (hj : M/6 ≤ j)
    (hj' : j ≤ M/2) (hμ : M-20 ≤ μ) (hv : v ≤ 220) :
    (μ + v/(μ-j) - (j+1))/(j+2) < (μ-j)/(j+1) := by
  have hpos : 0 < μ-j := by linarith
  have h1 : 0 < j+1 := by linarith
  have h2 : 0 < j+2 := by linarith
  have he : v*(j+1) < (μ+1)*(μ-j) :=
    (mul_le_mul_of_nonneg_right hv h1.le).trans_lt (middle_variance_bound M j μ hM hj hj' hμ)
  have hs : (v/(μ-j))*(j+1) < μ+1 := by
    rw [div_mul_eq_mul_div]
    exact (div_lt_iff₀ hpos).2 he
  apply (div_lt_div_iff₀ h2 h1).2
  calc
    (μ + v/(μ-j) - (j+1))*(j+1) =
      (μ-j)*(j+2) + (v/(μ-j))*(j+1) - (μ+1) := by ring
    _ < (μ-j)*(j+2) := by linarith

end ThreeFieldSupport

#print axioms ThreeFieldSupport.middle_ratio_decreases
