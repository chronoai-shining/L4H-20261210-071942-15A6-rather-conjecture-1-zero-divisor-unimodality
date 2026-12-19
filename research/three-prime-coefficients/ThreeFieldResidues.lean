import ThreeFieldCRT
import Target

namespace ThreeFieldSupport

open scoped Classical

variable {n : ℕ} [NeZero n] {F : Fin 3 → Type*} [∀ i, Field (F i)] [∀ i, Fintype (F i)]

private def vertexEmbedding (e : ZMod n ≃+* (∀ i, F i)) :
    RatherConjectureOne.Vertex n ↪ (∀ i, F i) where
  toFun x := e x.1
  inj' := fun _ _ h => Subtype.ext (e.injective h)

private theorem vertices_map (e : ZMod n ≃+* (∀ i, F i)) :
    (Finset.univ.map (vertexEmbedding e)) = Finset.univ.filter IsVertex := by
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v,rfl⟩
    exact (vertex_equiv e v.val).2 v.property
  · intro h
    have hz : IsVertex (e.symm x) := (vertex_equiv e.symm x).2 h
    exact ⟨⟨e.symm x,hz⟩,e.apply_symm_apply x⟩

omit [NeZero n] [∀ i, Fintype (F i)] in

private theorem independent_map (e : ZMod n ≃+* (∀ i, F i))
    (S : Finset (RatherConjectureOne.Vertex n)) :
    (RatherConjectureOne.graph n).IsIndepSet (S : Set (RatherConjectureOne.Vertex n)) ↔
      ∀ x ∈ S.map (vertexEmbedding e), ∀ y ∈ S.map (vertexEmbedding e), x ≠ y → x*y ≠ 0 := by
  constructor
  · intro ind x hx y hy hne hmul
    obtain ⟨vx,hvx,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨vy,hvy,rfl⟩ := Finset.mem_map.mp hy
    have hvne : vx ≠ vy := fun eq => hne (congrArg (vertexEmbedding e) eq)
    apply ind hvx hvy hvne
    refine ⟨hvne,e.injective ?_⟩
    change e vx.val * e vy.val = 0 at hmul
    simpa only [map_mul, map_zero] using hmul
  · intro ind x hx y hy hne adj
    have hne' : vertexEmbedding e x ≠ vertexEmbedding e y := fun h => hne ((vertexEmbedding e).injective h)
    have hm := ind _ (Finset.mem_map_of_mem _ hx) _ (Finset.mem_map_of_mem _ hy) hne'
    apply hm
    change e x.val * e y.val = 0
    rw [← map_mul, adj.2, map_zero]

/-- The admitted coefficient is the support-family count under the ring equivalence. -/
theorem transport_coefficient (e : ZMod n ≃+* (∀ i, F i)) (k : ℕ) :
    RatherConjectureOne.coefficient (RatherConjectureOne.graph n) k =
      (family k : Finset (Finset (∀ i, F i))).card := by
  let pred : Finset (RatherConjectureOne.Vertex n) → Prop :=
    fun S => (RatherConjectureOne.graph n).IsIndepSet (S : Set (RatherConjectureOne.Vertex n))
  have hcard : RatherConjectureOne.coefficient (RatherConjectureOne.graph n) k =
      ((Finset.univ.powersetCard k).filter pred).card := by
    apply congrArg Finset.card
    ext S
    simp [Finset.mem_powersetCard, pred, and_comm]
  rw [hcard, ← Finset.card_map (Finset.mapEmbedding (vertexEmbedding e)).toEmbedding]
  apply congrArg Finset.card
  have hpow : (Finset.univ.filter (IsVertex : (∀ i, F i) → Prop)).powersetCard k =
      (Finset.univ.powersetCard k).map (Finset.mapEmbedding (vertexEmbedding e)).toEmbedding := by
    rw [← vertices_map e, Finset.powersetCard_map]
  ext T
  simp only [Finset.mem_map, Finset.mem_filter, mem_family]
  constructor
  · rintro ⟨S,⟨hS,hip⟩,rfl⟩
    have hmem : S.map (vertexEmbedding e) ∈ (Finset.univ.filter IsVertex).powersetCard k := by
      rw [hpow]
      exact Finset.mem_map.mpr ⟨S,hS,rfl⟩
    obtain ⟨hsub,hc⟩ := Finset.mem_powersetCard.mp hmem
    exact ⟨fun _ hx => (Finset.mem_filter.mp (hsub hx)).2,hc,(independent_map e S).1 hip⟩
  · rintro ⟨hsub,hc,hip⟩
    have hmem : T ∈ (Finset.univ.filter IsVertex).powersetCard k :=
      Finset.mem_powersetCard.mpr ⟨fun _ hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hsub _ hx⟩,hc⟩
    rw [hpow] at hmem
    obtain ⟨S,hS,rfl⟩ := Finset.mem_map.mp hmem
    exact ⟨S,⟨hS,(independent_map e S).2 hip⟩,rfl⟩

end ThreeFieldSupport

#print axioms ThreeFieldSupport.transport_coefficient
