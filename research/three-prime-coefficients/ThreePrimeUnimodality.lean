import RatherThreePrimes
import ThreePrimeAssemble

namespace ThreeFieldSupport

open scoped Classical

private theorem coefficients_zero_above {a b c k : ℕ} (h : upperDegree a b c < k) :
    coefficients a b c k = 0 := by
  unfold upperDegree at h
  unfold coefficients
  rw [← Nat.choose_eq_fast_choose]
  rw [Nat.choose_eq_zero_of_lt (show a*b+a*c+b*c < k by omega),
      Nat.choose_eq_zero_of_lt (show a+a*b+a*c < k by omega),
      Nat.choose_eq_zero_of_lt (show b+a*b+b*c < k by omega),
      Nat.choose_eq_zero_of_lt (show c+a*c+b*c < k by omega)]
  simp

private theorem no_valley {a b c : ℕ} (ha : (a+1).Prime) (hb : (b+1).Prime)
    (hc : (c+1).Prime) (hab : a < b) (hbc : b < c) {j k : ℕ} (hjk : j < k)
    (firstDrop : coefficients a b c (j+1) < coefficients a b c j) :
    coefficients a b c (k+1) ≤ coefficients a b c k := by
  by_cases large : 301 ≤ upperDegree a b c
  · have pa := ha.two_le
    have pb := hb.two_le
    exact large_three_prime_no_valley (by omega) (by omega) large hjk.le firstDrop
  · by_cases hk : k < upperDegree a b c
    · exact finite_three_prime_unimodal a b c ha hb hc hab hbc (by omega) j k hjk hk firstDrop
    · rw [coefficients_zero_above (by omega : upperDegree a b c < k+1)]
      exact Nat.zero_le _

private theorem has_mode (f : ℕ → ℕ) (d : ℕ)
    (h : ∀ j k, j < k → f (j+1) < f j → f (k+1) ≤ f k) :
    ∃ m : ℕ, m ≤ d ∧ MonotoneOn f (Set.Iic m) ∧ AntitoneOn f (Set.Icc m d) := by
  classical
  by_cases existsDrop : ∃ j, j < d ∧ f (j+1) < f j
  · let m := Nat.find existsDrop
    have hm : m < d ∧ f (m+1) < f m := Nat.find_spec existsDrop
    refine ⟨m,hm.1.le,?_,?_⟩
    · apply monotoneOn_of_le_succ (Set.ordConnected_Iic : (Set.Iic m).OrdConnected)
      intro j _ _ hj
      have hjm : j < m := by
        change j+1 ≤ _ at hj
        omega
      have nd : ¬ (j < d ∧ f (j+1) < f j) := Nat.find_min existsDrop hjm
      exact Nat.le_of_not_gt (fun hd => nd ⟨hjm.trans hm.1,hd⟩)
    · apply antitoneOn_of_succ_le (Set.ordConnected_Icc : (Set.Icc m d).OrdConnected)
      intro j _ hj _
      have hle : m ≤ j := hj.1
      rcases Nat.eq_or_lt_of_le hle with rfl | hlt
      · exact hm.2.le
      · exact h _ _ hlt hm.2
  · refine ⟨d,le_rfl,?_,?_⟩
    · apply monotoneOn_of_le_succ (Set.ordConnected_Iic : (Set.Iic d).OrdConnected)
      intro j _ _ hj
      have hjd : j < d := by
        change j+1 ≤ _ at hj
        omega
      exact Nat.le_of_not_gt (fun hd => existsDrop ⟨j,hjd,hd⟩)
    · intro x hx y hy hxy
      have eq : x = y := by have := hx.1; have := hy.2; omega
      rw [eq]

/-- Rather's unimodality assertion for an ordered triple of distinct prime factors. -/
theorem three_prime_unimodal (p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) :
    letI : NeZero (p*q*r) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero⟩
    let G := RatherConjectureOne.graph (p*q*r)
    let A := RatherConjectureOne.coefficient G
    ∃ m : ℕ, m ≤ G.indepNum ∧ MonotoneOn A (Set.Iic m) ∧ AntitoneOn A (Set.Icc m G.indepNum) := by
  dsimp only
  let : NeZero (p*q*r) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero⟩
  have p2 := hp.two_le
  have q2 := hq.two_le
  have r2 := hr.two_le
  have hpc : p.Coprime q := (Nat.coprime_primes hp hq).2 hpq.ne
  have hpr : p.Coprime r := (Nat.coprime_primes hp hr).2 (hpq.trans hqr).ne
  have hqc : q.Coprime r := (Nat.coprime_primes hq hr).2 hqr.ne
  have eq (k : ℕ) : RatherConjectureOne.coefficient (RatherConjectureOne.graph (p*q*r)) k =
      coefficients (p-1) (q-1) (r-1) k := by
    simpa only [coefficients, ← Nat.choose_eq_fast_choose] using three_prime_coefficient p q r hp hq hr hpc hpr hqc k
  apply has_mode
  intro j k hjk
  rw [eq,eq,eq,eq]
  apply no_valley _ _ _ (by omega : p-1 < q-1) (by omega : q-1 < r-1) hjk
  · simpa only [Nat.sub_add_cancel (by omega : 1 ≤ p)] using hp
  · simpa only [Nat.sub_add_cancel (by omega : 1 ≤ q)] using hq
  · simpa only [Nat.sub_add_cancel (by omega : 1 ≤ r)] using hr

end ThreeFieldSupport

#print axioms ThreeFieldSupport.three_prime_unimodal
