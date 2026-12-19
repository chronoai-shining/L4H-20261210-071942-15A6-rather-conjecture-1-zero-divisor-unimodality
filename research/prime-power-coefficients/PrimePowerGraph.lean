import Target
import SplitGraphCounts

namespace PrimePowerIndependence

open Finset
open scoped Classical

variable {p e : ℕ} [Fact p.Prime] [NeZero (p^e)]

omit [Fact p.Prime] [NeZero (p^e)] in
private theorem val_pos {a : ZMod (p^e)} (ha : a ≠ 0) : 0 < a.val :=
  Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero a).mp ha)

theorem valuation_lt {a : ZMod (p^e)} (ha : a ≠ 0) : padicValNat p a.val < e := by
  by_contra! h
  have divisibility : p^e ∣ a.val :=
    (padicValNat_dvd_iff_le (val_pos ha).ne').2 h
  exact (not_le_of_gt (ZMod.val_lt a)) (Nat.le_of_dvd (val_pos ha) divisibility)

omit [NeZero (p^e)] in
theorem mul_zero_iff {a b : ZMod (p^e)} (ha : a ≠ 0) (hb : b ≠ 0) :
    a*b = 0 ↔ e ≤ padicValNat p a.val + padicValNat p b.val := by
  rw [← ZMod.val_eq_zero (a*b), ZMod.val_mul, ← Nat.dvd_iff_mod_eq_zero,
    padicValNat_dvd_iff_le (Nat.mul_ne_zero (val_pos ha).ne' (val_pos hb).ne'),
    padicValNat.mul (val_pos ha).ne' (val_pos hb).ne']

theorem vertex_iff {a : ZMod (p^e)} (ha : a ≠ 0) :
    (∃ b : ZMod (p^e), b ≠ 0 ∧ a*b = 0) ↔ p ∣ a.val := by
  constructor
  · rintro ⟨b, hb, hab⟩
    have below := valuation_lt (p := p) hb
    have above := (mul_zero_iff ha hb).1 hab
    have one : 1 ≤ padicValNat p a.val := by omega
    have hd : p^1 ∣ a.val := (padicValNat_dvd_iff_le (val_pos ha).ne').2 one
    simpa using hd
  · intro divisible
    have positiveE : 0 < e := Nat.zero_lt_of_lt (valuation_lt (p := p) ha)
    have pprime : p.Prime := Fact.out
    have hpow : p^e = p^(e-1)*p := by
      conv_lhs => rw [show e = (e-1)+1 by omega]
      rw [pow_succ]
    have lt : p^(e-1) < p^e := by
      rw [hpow]
      have grow := Nat.mul_lt_mul_of_pos_left pprime.one_lt (pow_pos pprime.pos (e-1))
      simpa using grow
    let b : ZMod (p^e) := (p^(e-1) : ℕ)
    have hbVal : b.val = p^(e-1) := by
      simp only [b, ZMod.val_natCast, Nat.mod_eq_of_lt lt]
    have hb : b ≠ 0 := by
      intro hz
      rw [hz, ZMod.val_zero] at hbVal
      exact (pow_ne_zero _ pprime.ne_zero) hbVal.symm
    refine ⟨b, hb, ?_⟩
    apply (mul_zero_iff ha hb).2
    rw [hbVal, padicValNat.prime_pow]
    have hdiv : p^1 ∣ a.val := by simpa using divisible
    have one := (padicValNat_dvd_iff_le (val_pos ha).ne').1 hdiv
    omega

omit [NeZero (p^e)] in
theorem graph_adjacency_iff (u v : RatherConjectureOne.Vertex (p^e)) :
    (RatherConjectureOne.graph (p^e)).Adj u v ↔
      u ≠ v ∧ e ≤ padicValNat p u.1.val + padicValNat p v.1.val := by
  change (u ≠ v ∧ u.1*v.1 = 0) ↔ _
  rw [mul_zero_iff u.2.1 v.2.1]

end PrimePowerIndependence

#print axioms PrimePowerIndependence.graph_adjacency_iff
#print axioms PrimePowerIndependence.vertex_iff
