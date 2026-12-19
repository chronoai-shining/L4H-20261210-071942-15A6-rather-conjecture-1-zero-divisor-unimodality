import ThreeFieldExplicit

namespace ThreeFieldSupport

private abbrev moduli (p q r : ℕ) : Fin 3 → ℕ := ![p,q,r]
private abbrev factors (p q r : ℕ) (i : Fin 3) := ZMod (moduli p q r i)

private def collect (p q r : ℕ) : (∀ i, factors p q r i) ≃+* ((ZMod p × ZMod q) × ZMod r) where
  toFun v := ((v 0, v 1), v 2)
  invFun x := Fin.cons x.1.1 (Fin.cons x.1.2 (Fin.cons x.2 (fun i => False.elim (Nat.not_lt_zero _ i.isLt))))
  left_inv v := by
    funext i
    fin_cases i <;> rfl
  right_inv x := by
    cases x
    rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

noncomputable def threeCRT (p q r : ℕ) (hpq : p.Coprime q) (hpr : p.Coprime r)
    (hqr : q.Coprime r) : ZMod (p*q*r) ≃+* (∀ i, factors p q r i) :=
  (ZMod.chineseRemainder (Nat.coprime_mul_iff_left.2 ⟨hpr,hqr⟩)).trans
    ((RingEquiv.prodCongr (ZMod.chineseRemainder hpq) (RingEquiv.refl (ZMod r))).trans (collect p q r).symm)

def IsVertex {R : Type*} [MulZeroClass R] (x : R) : Prop :=
  x ≠ 0 ∧ ∃ y : R, y ≠ 0 ∧ x*y = 0

/-- Nonzero zero divisors are preserved by a ring equivalence. -/
theorem vertex_equiv {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) (x : R) :
    IsVertex (e x) ↔ IsVertex x := by
  constructor
  · rintro ⟨nx,y,ny,hmul⟩
    refine ⟨fun h => nx (by simp [h]), e.symm y, fun h => ny (by simpa using congrArg e h), ?_⟩
    have ht := congrArg e.symm hmul
    simpa using ht
  · rintro ⟨nx,y,ny,hmul⟩
    refine ⟨fun h => nx (by simpa using congrArg e.symm h), e y,
      fun h => ny (by simpa using congrArg e.symm h), ?_⟩
    simpa using congrArg e hmul

end ThreeFieldSupport

#print axioms ThreeFieldSupport.threeCRT
#print axioms ThreeFieldSupport.vertex_equiv
