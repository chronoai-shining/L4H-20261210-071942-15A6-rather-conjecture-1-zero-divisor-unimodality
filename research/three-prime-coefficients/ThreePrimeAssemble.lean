import BinomialWeights
import ThreePrimeFinite

open scoped BigOperators

namespace ThreeFieldSupport

private def indicator (x y m : ℕ) : ℝ := if x ≤ m ∧ m < y then 1 else 0

private theorem prefix_sum {U E j : ℕ} (hUE : U ≤ E) :
    ∑ m ∈ Finset.range E, (if m < U then 1 else 0 : ℝ) * (m.choose j : ℝ) =
      (U.choose (j+1) : ℝ) := by
  have hfilter : (Finset.range E).filter (· < U) = Finset.range U := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter, hfilter]
  cases U with
  | zero => simp
  | succ U =>
    have hi := binomial_deficit U j 0
    simp only [Nat.choose_zero_right, mul_one, add_zero] at hi
    exact_mod_cast hi

private theorem interval_sum {L U E j : ℕ} (hLU : L ≤ U) (hUE : U ≤ E) :
    ∑ m ∈ Finset.range E, indicator L U m * (m.choose j : ℝ) =
      (U.choose (j+1) : ℝ) - (L.choose (j+1) : ℝ) := by
  calc
    _ = ∑ m ∈ Finset.range E,
        ((if m < U then 1 else 0 : ℝ)*(m.choose j : ℝ) -
         (if m < L then 1 else 0 : ℝ)*(m.choose j : ℝ)) := by
      apply Finset.sum_congr rfl
      intro m _
      unfold indicator
      by_cases hm : m < U
      · by_cases hl : m < L
        · simp [hm, hl, show ¬ L ≤ m by omega]
        · simp [hm, hl, show L ≤ m by omega]
      · have hl : ¬ m < L := by omega
        simp [hm, hl]
    _ = _ := by rw [Finset.sum_sub_distrib, prefix_sum hUE, prefix_sum (hLU.trans hUE)]

private def weights (a b c m : ℕ) : ℝ :=
  indicator 0 (a*b+a*c+b*c) m +
    indicator (a*b+a*c) (a+a*b+a*c) m +
    indicator (a*b+b*c) (b+a*b+b*c) m +
    indicator (a*c+b*c) (c+a*c+b*c) m

private theorem top_bounds (a b c : ℕ) :
    a*b+a*c+b*c ≤ upperDegree a b c ∧ a+a*b+a*c ≤ upperDegree a b c ∧
    b+a*b+b*c ≤ upperDegree a b c ∧ c+a*c+b*c ≤ upperDegree a b c := by
  simp [upperDegree, le_max_iff]

private theorem weights_bounds {a b c m : ℕ} (hm : m < upperDegree a b c) :
    1 ≤ weights a b c m ∧ weights a b c m ≤ 4 := by
  unfold weights indicator upperDegree at *
  have hm' : m < a*b+a*c+b*c ∨ m < a+a*b+a*c ∨ m < b+a*b+b*c ∨ m < c+a*c+b*c := by
    simpa only [lt_max_iff] using hm
  split <;> split <;> split <;> split <;> constructor <;> norm_num
  omega

private theorem assemble {a b c j : ℕ} (h : 0 < upperDegree a b c) :
    (coefficients a b c (j+1) : ℝ) = weighted (upperDegree a b c - 1) j (weights a b c) := by
  have ht := top_bounds a b c
  have hx : (a*b+a*c).choose (j+1) ≤ (a+a*b+a*c).choose (j+1) :=
    Nat.choose_le_choose _ (by omega)
  have hy : (a*b+b*c).choose (j+1) ≤ (b+a*b+b*c).choose (j+1) :=
    Nat.choose_le_choose _ (by omega)
  have hz : (a*c+b*c).choose (j+1) ≤ (c+a*c+b*c).choose (j+1) :=
    Nat.choose_le_choose _ (by omega)
  unfold weighted weights
  rw [Nat.sub_add_cancel (by omega : 1 ≤ upperDegree a b c)]
  simp only [add_mul, Finset.sum_add_distrib]
  rw [interval_sum (Nat.zero_le _) ht.1, interval_sum (by omega) ht.2.1,
    interval_sum (by omega) ht.2.2.1, interval_sum (by omega) ht.2.2.2]
  unfold coefficients
  simp only [← Nat.choose_eq_fast_choose, Nat.cast_add, Nat.cast_sub hx, Nat.cast_sub hy,
    Nat.cast_sub hz, Nat.choose_zero_succ, Nat.cast_zero, sub_zero]

/-- In the infinite range, the binomial formula has no strict rise after a drop. -/
theorem large_three_prime_no_valley {a b c j k : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : 301 ≤ upperDegree a b c)
    (hjk : j ≤ k) (drop : coefficients a b c (j+1) < coefficients a b c j) :
    coefficients a b c (k+1) ≤ coefficients a b c k := by
  cases j with
  | zero =>
    have h0 : coefficients a b c 0 = 1 := by simp [coefficients, ← Nat.choose_eq_fast_choose]
    have prod := Nat.mul_pos ha hb
    have h1 : 1 ≤ coefficients a b c 1 := by
      unfold coefficients
      simp only [← Nat.choose_eq_fast_choose, Nat.choose_one_right]
      omega
    have bad : coefficients a b c 1 < 1 := by
      change coefficients a b c 1 < coefficients a b c 0 at drop
      rwa [h0] at drop
    exact (not_lt_of_ge h1 bad).elim
  | succ j =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have bounds (m : ℕ) (hm : m ≤ upperDegree a b c - 1) :=
      weights_bounds (by omega : m < upperDegree a b c)
    have hc : ∀ t : ℕ, (coefficients a b c (t+1):ℝ) =
        weighted (upperDegree a b c-1) t (weights a b c) := fun _ => assemble (by omega)
    have hd : (coefficients a b c (j+1+1):ℝ) < coefficients a b c (j+1) := by exact_mod_cast drop
    rw [hc (j+1), hc j] at hd
    have hw := weighted_no_valley (by omega : 300 ≤ upperDegree a b c-1)
      (show j ≤ k by omega) (fun m hm => (bounds m hm).1) (fun m hm => (bounds m hm).2) hd
    rw [← hc (k+1), ← hc k] at hw
    exact_mod_cast hw

end ThreeFieldSupport

#print axioms ThreeFieldSupport.large_three_prime_no_valley
