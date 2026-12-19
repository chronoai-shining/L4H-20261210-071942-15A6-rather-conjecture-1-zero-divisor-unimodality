import ThreeFieldResidues

namespace ThreeFieldSupport

open scoped Classical

private theorem prime_at_index (p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (i : Fin 3) : ((![p,q,r] : Fin 3 → ℕ) i).Prime := by
  fin_cases i
  · exact hp
  · exact hq
  · exact hr

set_option linter.style.haveILetI false in
/-- The exact frozen residue-graph coefficient when the modulus has three distinct prime factors. -/
theorem three_prime_coefficient (p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p.Coprime q) (hpr : p.Coprime r) (hqr : q.Coprime r) (k : ℕ) :
    letI : NeZero (p*q*r) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero⟩
    let a := p-1
    let b := q-1
    let c := r-1
    RatherConjectureOne.coefficient (RatherConjectureOne.graph (p*q*r)) k =
      (a*b+a*c+b*c).choose k +
        ((a+a*b+a*c).choose k - (a*b+a*c).choose k) +
        ((b+a*b+b*c).choose k - (a*b+b*c).choose k) +
        ((c+a*c+b*c).choose k - (a*c+b*c).choose k) := by
  dsimp only
  letI : NeZero (p*q*r) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero⟩
  letI : ∀ i : Fin 3, Fact ((![p,q,r] : Fin 3 → ℕ) i).Prime :=
    fun i => ⟨prime_at_index p q r hp hq hr i⟩
  letI : ∀ i : Fin 3, NeZero ((![p,q,r] : Fin 3 → ℕ) i) :=
    fun i => ⟨(prime_at_index p q r hp hq hr i).ne_zero⟩
  letI : ∀ i : Fin 3, Field (ZMod ((![p,q,r] : Fin 3 → ℕ) i)) := fun _ => inferInstance
  letI : ∀ i : Fin 3, Fintype (ZMod ((![p,q,r] : Fin 3 → ℕ) i)) := fun _ => inferInstance
  rw [transport_coefficient (threeCRT p q r hpq hpr hqr) k]
  have count := explicit_formula (F := fun i => ZMod ((![p,q,r] : Fin 3 → ℕ) i)) k
  have sizes (i : Fin 3) : Fintype.card (ZMod ((![p,q,r] : Fin 3 → ℕ) i)) =
      (![p,q,r] : Fin 3 → ℕ) i := ZMod.card _
  dsimp only at count
  simp only [sizes] at count
  exact count

end ThreeFieldSupport

#print axioms ThreeFieldSupport.three_prime_coefficient
