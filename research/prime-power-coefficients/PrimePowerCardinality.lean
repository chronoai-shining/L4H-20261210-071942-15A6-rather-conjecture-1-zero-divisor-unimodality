import PrimePowerGraph
import PrimePowerFinite

namespace PrimePowerIndependence

open Finset
open scoped Classical

private noncomputable def divisibleResidues (n d : ℕ) [NeZero n] : Finset (ZMod n) :=
  univ.filter fun z => d ∣ z.val

private theorem card_divisible_residues (n d t : ℕ) [NeZero n] (hd : 0 < d)
    (product : n = d*t) : (divisibleResidues n d).card = t := by
  rw [← card_range t]
  refine card_bij (fun z _ => z.val / d) ?_ ?_ ?_
  · intro z _
    apply mem_range.2
    apply (Nat.div_lt_iff_lt_mul hd).2
    simpa [product, Nat.mul_comm] using ZMod.val_lt z
  · intro a ha b hb equal
    apply ZMod.val_injective n
    have ad := (mem_filter.mp ha).2
    have bd := (mem_filter.mp hb).2
    calc
      a.val = a.val / d * d := (Nat.div_mul_cancel ad).symm
      _ = b.val / d * d := by rw [equal]
      _ = b.val := Nat.div_mul_cancel bd
  · intro k hk
    have hlt : d*k < n := by
      rw [product]
      exact Nat.mul_lt_mul_of_pos_left (mem_range.mp hk) hd
    let z : ZMod n := (d*k : ℕ)
    have valz : z.val = d*k := by simp only [z, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    refine ⟨z, mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
    · rw [valz]
      exact dvd_mul_right _ _
    · rw [valz]
      exact Nat.mul_div_cancel_left k hd

variable {p e : ℕ} [Fact p.Prime] [NeZero (p^e)]

private noncomputable def layer (q : ℕ) : Finset (ZMod (p^e)) :=
  divisibleResidues (p^e) (p^q)

omit [Fact p.Prime] in
private theorem mem_layer {q : ℕ} {z : ZMod (p^e)} :
    z ∈ layer (p := p) (e := e) q ↔ p^q ∣ z.val := by
  simp [layer, divisibleResidues]

private theorem card_layer {q : ℕ} (hq : q ≤ e) :
    (layer (p := p) (e := e) q).card = p^(e-q) := by
  apply card_divisible_residues _ _ _ (pow_pos (Fact.out : p.Prime).pos _)
  rw [← pow_add, show q+(e-q)=e by omega]

private theorem card_layer_difference {a b : ℕ} (hab : a ≤ b) (hb : b ≤ e) :
    (layer (p := p) (e := e) a \ layer (p := p) (e := e) b).card =
      p^(e-a) - p^(e-b) := by
  have sub : layer (p := p) (e := e) b ⊆ layer (p := p) (e := e) a :=
    fun z hz => mem_layer.2 ((pow_dvd_pow p hab).trans (mem_layer.1 hz))
  rw [card_sdiff_of_subset sub, card_layer (hab.trans hb), card_layer hb]

private noncomputable instance vertexFintype : Fintype (RatherConjectureOne.Vertex (p^e)) :=
  Fintype.ofFinite _

private def valuation (x : RatherConjectureOne.Vertex (p^e)) : ℕ :=
  padicValNat p x.1.val

private theorem valuation_pos (x : RatherConjectureOne.Vertex (p^e)) : 0 < valuation x := by
  have divides : p^1 ∣ x.1.val := by simpa using (vertex_iff x.2.1).1 x.2.2
  have nonzero : x.1.val ≠ 0 := mt (ZMod.val_eq_zero x.1).mp x.2.1
  exact (padicValNat_dvd_iff_le nonzero).1 divides

private def valEmbedding : RatherConjectureOne.Vertex (p^e) ↪ ZMod (p^e) where
  toFun := Subtype.val
  inj' := Subtype.val_injective

private noncomputable def below (q : ℕ) : Finset (RatherConjectureOne.Vertex (p^e)) :=
  univ.filter (fun x => valuation x < q)

private theorem card_below {q : ℕ} (hq₁ : 1 ≤ q) (hq₂ : q ≤ e) :
    (below (p := p) (e := e) q).card = p^(e-1) - p^(e-q) := by
  rw [← card_layer_difference hq₁ hq₂, ← card_map (f := valEmbedding)]
  congr 1
  ext z
  simp only [mem_map, mem_sdiff, mem_layer]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hz : x.1.val ≠ 0 := mt (ZMod.val_eq_zero x.1).mp x.2.1
    have less := (mem_filter.mp hx).2
    refine ⟨?_, ?_⟩
    · change p^1 ∣ x.1.val
      simpa using (vertex_iff x.2.1).1 x.2.2
    · exact fun divides => (Nat.not_le_of_lt less) ((padicValNat_dvd_iff_le hz).1 divides)
  · rintro ⟨primeDivides, notDivides⟩
    have nz : z.val ≠ 0 := fun hz => notDivides (by rw [hz]; exact dvd_zero _)
    have hz : z ≠ 0 := mt (ZMod.val_eq_zero z).mpr nz
    let x : RatherConjectureOne.Vertex (p^e) :=
      ⟨z, hz, (vertex_iff hz).2 (by simpa using primeDivides)⟩
    refine ⟨x, mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩
    change padicValNat p z.val < q
    exact Nat.lt_of_not_ge (fun h => notDivides ((padicValNat_dvd_iff_le nz).2 h))

omit [Fact p.Prime] in
private theorem mem_below {q : ℕ} {x : RatherConjectureOne.Vertex (p^e)} :
    x ∈ below q ↔ valuation x < q := by
  simp [below]

private theorem fiber_weight {q : ℕ} (hq : 1 ≤ q) (hqe : q < e) :
    (univ.filter fun x : RatherConjectureOne.Vertex (p^e) => valuation x = q).card =
      (p-1)*p^(e-q-1) := by
  have equal :
      (univ.filter fun x : RatherConjectureOne.Vertex (p^e) => valuation x = q) =
        below (q+1) \ below q := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_below]
    omega
  rw [equal, card_sdiff_of_subset (fun x hx => mem_below.2 (by have := mem_below.1 hx; omega)),
    card_below (by omega : 1 ≤ q+1) (by omega : q+1 ≤ e), card_below hq hqe.le]
  have prime : p.Prime := Fact.out
  have h₁ : p^(e-q) ≤ p^(e-1) := Nat.pow_le_pow_right prime.pos (by omega)
  have id : p^(e-q) = p*p^(e-q-1) := by
    conv_lhs => rw [show e-q=(e-q-1)+1 by omega]
    rw [pow_succ']
  have h₂ : p^(e-(q+1)) ≤ p^(e-q) := Nat.pow_le_pow_right prime.pos (by omega)
  have h₃ : p^(e-1) - p^(e-(q+1)) - (p^(e-1) - p^(e-q)) =
      p^(e-q) - p^(e-(q+1)) := by omega
  rw [h₃, id, show e-(q+1)=e-q-1 by omega, Nat.sub_mul, one_mul]

omit [Fact p.Prime] in
private theorem target_count (G : SimpleGraph (RatherConjectureOne.Vertex (p^e))) (k : ℕ) :
    RatherConjectureOne.coefficient G k = (family G k).card := by
  unfold RatherConjectureOne.coefficient family
  congr 1
  ext S
  simp only [mem_filter, mem_powerset, mem_powersetCard, subset_univ, true_and,
    SimpleGraph.isIndepSet_iff, Set.Pairwise, Finset.mem_coe]
  constructor
  · rintro ⟨indep, size⟩
    refine ⟨size, ?_⟩
    intro u hu v hv
    by_cases equal : u = v
    · subst v
      exact G.loopless.irrefl u
    · exact indep hu hv equal
  · rintro ⟨size, indep⟩
    exact ⟨fun u hu v hv _ => indep u hu v hv, size⟩

theorem prime_power_coefficients (positive : 1 ≤ e) (k : ℕ) :
    RatherConjectureOne.coefficient (RatherConjectureOne.graph (p^e)) k = coefficient p e k := by
  classical
  let G := RatherConjectureOne.graph (p^e)
  let low : Finset (RatherConjectureOne.Vertex (p^e)) := below ((e+1)/2)
  let high : Finset (RatherConjectureOne.Vertex (p^e)) := univ \ low
  have inLow (x : RatherConjectureOne.Vertex (p^e)) : x ∈ low ↔ valuation x < (e+1)/2 :=
    mem_below
  have lowCard : low.card = lowSize p e := by
    rw [show low = below ((e+1)/2) by rfl, card_below (by omega) (by omega), lowSize,
      show e-(e+1)/2=e/2 by omega]
  have inHigh (x : RatherConjectureOne.Vertex (p^e)) : x ∈ high ↔ (e+1)/2 ≤ valuation x := by
    simp only [high, mem_sdiff, mem_univ, true_and, inLow, not_lt]
  rw [target_count]
  cases k with
  | zero =>
      change (family G 0).card = 1
      rw [show family G 0 = {∅} by ext S; simp [family]; rintro rfl u hu; simp at hu]
      simp
  | succ j =>
      have lowIndependent :
          ∀ x ∈ low, ∀ y ∈ low, ¬ G.Adj x y := by
        intro x hx y hy adjacent
        have vx := (inLow x).1 hx
        have vy := (inLow y).1 hy
        have hv := ((graph_adjacency_iff x y).1 adjacent).2
        change e ≤ valuation x + valuation y at hv
        omega
      have highClique : ∀ x ∉ low, ∀ y ∉ low, x ≠ y → G.Adj x y := by
        intro x hx y hy different
        apply (graph_adjacency_iff x y).2
        refine ⟨different, ?_⟩
        have vx : (e+1)/2 ≤ valuation x := Nat.le_of_not_gt (fun h => hx ((inLow x).2 h))
        have vy : (e+1)/2 ≤ valuation y := Nat.le_of_not_gt (fun h => hy ((inLow y).2 h))
        change e ≤ valuation x + valuation y
        omega
      have permittedAt (v : RatherConjectureOne.Vertex (p^e)) (hv : v ∈ high) :
          permitted G low v = below (e-valuation v) := by
        ext x
        rw [permitted, mem_filter, inLow, mem_below]
        have hval := (inHigh v).1 hv
        constructor
        · rintro ⟨hx, hnot⟩
          have distinct : v ≠ x := fun same => by subst x; omega
          have nsum : ¬ e ≤ valuation v + valuation x :=
            fun le => hnot ((graph_adjacency_iff v x).2 ⟨distinct, le⟩)
          omega
        · intro hx
          refine ⟨by omega, ?_⟩
          intro adj
          have above := ((graph_adjacency_iff v x).1 adj).2
          change e ≤ valuation v + valuation x at above
          omega
      have index (v : RatherConjectureOne.Vertex (p^e)) (hv : v ∈ high) :
          e - valuation v - 1 ∈ range (e/2) := by
        rw [mem_range]
        have lower := (inHigh v).1 hv
        have upper := valuation_lt (p := p) v.2.1
        change valuation v < e at upper
        omega
      change (family G (j+1)).card = coefficient p e (j+1)
      rw [split_count G low lowIndependent highClique j, lowCard, coefficient,
        ← Nat.choose_eq_fast_choose]
      congr 1
      calc
        _ = ∑ v ∈ high, (permitted G low v).card.choose j := by
          apply sum_congr _ (fun _ _ => rfl)
          ext v
          simp [high]
        _ = _ := by
          rw [← sum_fiberwise_of_maps_to index (fun v => (permitted G low v).card.choose j)]
          apply sum_congr rfl
          intro s hs
          have hs' := mem_range.1 hs
          let q := e-(s+1)
          have hq : 1 ≤ q := by dsimp [q]; omega
          have hqe : q < e := by dsimp [q]; omega
          have identify :
              high.filter (fun v => e-valuation v-1 = s) =
                (univ.filter fun v : RatherConjectureOne.Vertex (p^e) => valuation v = q) := by
            ext v
            have hi := valuation_lt (p := p) v.2.1
            change valuation v < e at hi
            simp only [mem_filter, inHigh, mem_univ, true_and, q]
            omega
          have paired : e-q-1 = s := by dsimp [q]; omega
          calc
            _ = ∑ v ∈ high.filter (fun v => e-valuation v-1=s),
                (rowSize p e (s+1)).choose j := by
              refine sum_congr rfl ?_
              intro v hv
              obtain ⟨highV, eq⟩ := mem_filter.1 hv
              have upper := valuation_lt (p := p) v.2.1
              change valuation v < e at upper
              have sub : e-valuation v = s+1 := by omega
              rw [permittedAt v highV, sub, card_below (by omega) (by omega), rowSize]
            _ = _ := by
              rw [sum_const, nsmul_eq_mul, identify, fiber_weight hq hqe, paired,
                rowWeight, show s+1-1=s by omega]
              simp

end PrimePowerIndependence

#print axioms PrimePowerIndependence.prime_power_coefficients
