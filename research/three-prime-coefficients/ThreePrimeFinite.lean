import Mathlib

namespace ThreeFieldSupport

/-- The explicit binomial sum, given sizes of the three sets of nonzero scalars. -/
def coefficients (a b c k : ℕ) : ℕ :=
  Nat.fast_choose (a*b+a*c+b*c) k +
    (Nat.fast_choose (a+a*b+a*c) k - Nat.fast_choose (a*b+a*c) k) +
    (Nat.fast_choose (b+a*b+b*c) k - Nat.fast_choose (a*b+b*c) k) +
    (Nat.fast_choose (c+a*c+b*c) k - Nat.fast_choose (a*c+b*c) k)

def upperDegree (a b c : ℕ) : ℕ :=
  max (a*b+a*c+b*c) (max (a+a*b+a*c) (max (b+a*b+b*c) (c+a*c+b*c)))

/-- A left-to-right scan allows equality on either side of the first drop. -/
def scan (f : ℕ → ℕ) : ℕ → ℕ → Bool → Bool
  | 0, _, _ => true
  | n+1, i, falling =>
    if f i < f (i+1) then !falling && scan f n (i+1) false
    else scan f n (i+1) (falling || decide (f (i+1) < f i))

theorem scan_sound (f : ℕ → ℕ) (n i : ℕ) (falling : Bool)
    (h : scan f n i falling = true) :
    (∀ j, i ≤ j → j < i+n → falling = true → f (j+1) ≤ f j) ∧
    (∀ j k, i ≤ j → j < k → k < i+n → f (j+1) < f j → f (k+1) ≤ f k) := by
  induction n generalizing i falling with
  | zero => constructor <;> intros <;> omega
  | succ n ih =>
    rw [scan] at h
    split at h
    · rename_i rise
      have hc := Bool.and_eq_true_iff.mp h
      have hf : falling = false := by cases falling <;> simp_all
      have rest := ih (i+1) false hc.2
      constructor
      · intro j hj hj' ht
        simp [hf] at ht
      · intro j k hj hjk hk drop
        have hj' : i+1 ≤ j := by
          rcases Nat.eq_or_lt_of_le hj with rfl|hlt
          · exact (Nat.not_lt_of_ge rise.le drop).elim
          · omega
        exact rest.2 j k hj' hjk (by omega) drop
    · rename_i noRise
      have rest := ih (i+1) (falling || decide (f (i+1) < f i)) h
      constructor
      · intro j hj hj' ht
        rcases Nat.eq_or_lt_of_le hj with rfl|hlt
        · exact Nat.le_of_not_gt noRise
        · exact rest.1 j (by omega) (by omega) (by simp [ht])
      · intro j k hj hjk hk drop
        rcases Nat.eq_or_lt_of_le hj with rfl|hlt
        · exact rest.1 k (by omega) (by omega) (by simp [drop])
        · exact rest.2 j k (by omega) hjk (by omega) drop

private def smallEligible (a b c : ℕ) : Bool :=
  decide (a+1).Prime && decide (b+1).Prime && decide (c+1).Prime &&
    decide (a < b ∧ b < c ∧ upperDegree a b c ≤ 300)

private def exhaustive : Bool :=
  (List.range 100).all fun a => (List.range 100).all fun b =>
    if a < b && a*b+(a+b)*(b+1) ≤ 300 then
      (List.range 100).all fun c =>
        !smallEligible a b c || scan (coefficients a b c) (upperDegree a b c) 0 false
    else true

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem exhaustive_verified : exhaustive = true := by decide

theorem finite_three_prime_unimodal (a b c : ℕ) (ha : (a+1).Prime) (hb : (b+1).Prime)
    (hc : (c+1).Prime) (hab : a < b) (hbc : b < c) (hdeg : upperDegree a b c ≤ 300) :
    ∀ j k, j < k → k < upperDegree a b c →
      coefficients a b c (j+1) < coefficients a b c j → coefficients a b c (k+1) ≤ coefficients a b c k := by
  have hbase : a*b+a*c+b*c ≤ 300 := (le_max_left _ _).trans hdeg
  have ha' : 1 ≤ a := by have := ha.two_le; omega
  have hb' : 2 ≤ b := by omega
  have bab : 2 ≤ a*b := by
    calc
      2 ≤ b := hb'
      _ = 1*b := (one_mul b).symm
      _ ≤ a*b := Nat.mul_le_mul_right b ha'
  have hab' : 3 ≤ a+b := by omega
  have hprod : 3*c ≤ (a+b)*c := Nat.mul_le_mul_right c hab'
  have hsplit : (a+b)*c = a*c+b*c := Nat.add_mul a b c
  have hc' : c < 100 := by omega
  have hlow : a*b+(a+b)*(b+1) ≤ 300 := by
    have := Nat.mul_le_mul_left (a+b) (show b+1≤c by omega)
    omega
  have checked := List.all_eq_true.mp exhaustive_verified a (List.mem_range.2 (by omega))
  have checkb := List.all_eq_true.mp checked b (List.mem_range.2 (by omega))
  simp only [hab, hlow] at checkb
  have checkc := List.all_eq_true.mp checkb c (List.mem_range.2 hc')
  simp [smallEligible, ha,hb,hc,hab,hbc,hdeg] at checkc
  intro j k hj hk hd
  exact (scan_sound _ _ _ _ checkc).2 j k (Nat.zero_le _) hj (by simpa using hk) hd

end ThreeFieldSupport

#print axioms ThreeFieldSupport.finite_three_prime_unimodal
