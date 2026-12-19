import Mathlib

open scoped BigOperators

namespace ThreeFieldSupport

/-- Choose `j` lower points and `l` higher points around the distinguished point `m`. -/
theorem binomial_deficit (M j l : ℕ) :
    ∑ m ∈ Finset.range (M+1), m.choose j * (M-m).choose l =
      (M+1).choose (j+1+l) := by
  induction M generalizing l with
  | zero =>
    cases j <;> cases l <;> simp [Nat.choose] <;> rw [Nat.choose_eq_zero_of_lt (by omega)]
  | succ M ih =>
    cases l with
    | zero =>
      simp only [Nat.choose_zero_right, mul_one, add_zero]
      rw [Finset.sum_range_succ, show ∑ m ∈ Finset.range (M+1), m.choose j = (M+1).choose (j+1) by
        simpa using ih 0]
      rw [add_comm]
      exact (Nat.choose_succ_succ (M+1) j).symm
    | succ l =>
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, Nat.choose_zero_succ, mul_zero, add_zero]
      calc
        ∑ m ∈ Finset.range (M+1), m.choose j * ((M+1)-m).choose (l+1) =
            ∑ m ∈ Finset.range (M+1),
              (m.choose j * (M-m).choose l + m.choose j * (M-m).choose (l+1)) := by
          apply Finset.sum_congr rfl
          intro m hm
          have eq : M+1-m = (M-m)+1 := by have := Finset.mem_range.mp hm; omega
          rw [eq, Nat.choose_succ_succ, Nat.mul_add]
        _ = _ := by
          rw [Finset.sum_add_distrib, ih l, ih (l+1)]
          exact (Nat.choose_succ_succ (M+1) (j+1+l)).symm

end ThreeFieldSupport

#print axioms ThreeFieldSupport.binomial_deficit
