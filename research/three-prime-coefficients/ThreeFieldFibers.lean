import ThreeFieldCount

namespace ThreeFieldSupport

open scoped BigOperators Classical

variable {F : Fin 3 → Type*} [∀ i, Field (F i)] [∀ i, Fintype (F i)]

noncomputable def exactSupport (T : Finset (Fin 3)) : Finset (∀ i, F i) :=
  Finset.univ.filter fun x => support x = T

private def coordinate (T : Finset (Fin 3)) (i : Fin 3) :=
  {v : F i // v ≠ 0 ↔ i ∈ T}

private noncomputable def coordinates (T : Finset (Fin 3)) :
    ↥(exactSupport T : Finset (∀ i, F i)) ≃ ∀ i, coordinate (F := F) T i where
  toFun x i := ⟨x.1 i, by
    have he : support x.1 = T := (Finset.mem_filter.mp x.2).2
    exact (mem_support x.1 i).symm.trans (congrArg (i ∈ ·) he).to_iff⟩
  invFun c := ⟨fun i => (c i).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    ext i
    rw [mem_support]
    exact (c i).2⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := funext fun _ => Subtype.ext rfl

private noncomputable instance coordinateFinite (T : Finset (Fin 3)) (i : Fin 3) :
    Fintype (coordinate (F := F) T i) := by
  unfold coordinate
  infer_instance

private theorem coordinate_card (T : Finset (Fin 3)) (i : Fin 3) :
    Fintype.card (coordinate (F := F) T i) =
      if i ∈ T then Fintype.card (F i) - 1 else 1 := by
  by_cases h : i ∈ T
  · rw [ite_eq_left h]
    have eq : coordinate (F := F) T i ≃ {v : F i // v ≠ 0} :=
      Equiv.subtypeEquivRight fun v => by simp [h]
    rw [Fintype.card_congr eq, Fintype.card_subtype_compl (fun v : F i => v = 0)]
    simp
  · rw [ite_eq_right h]
    have eq : coordinate (F := F) T i ≃ {v : F i // v = 0} :=
      Equiv.subtypeEquivRight fun v => by simp [h]
    rw [Fintype.card_congr eq]
    simp

theorem exactSupport_card (T : Finset (Fin 3)) :
    (exactSupport T : Finset (∀ i, F i)).card =
      ∏ i ∈ T, (Fintype.card (F i) - 1) := by
  rw [← Fintype.card_coe, Fintype.card_congr (coordinates T), Fintype.card_pi]
  simp_rw [coordinate_card]
  rw [← Finset.prod_filter]
  simp

private theorem disjoint_fibers (T U : Finset (Fin 3)) (h : T ≠ U) :
    Disjoint (exactSupport T : Finset (∀ i, F i)) (exactSupport U) := by
  apply Finset.disjoint_left.mpr
  intro v hv hw
  have ht := (Finset.mem_filter.mp hv).2
  have hu := (Finset.mem_filter.mp hw).2
  exact h (ht.symm.trans hu)

/-- Sum the support-fiber sizes over any prescribed set of supports. -/
theorem sum_supports (classes : Finset (Finset (Fin 3))) :
    ((Finset.univ : Finset (∀ i, F i)).filter fun v => support v ∈ classes).card =
      ∑ T ∈ classes, ∏ i ∈ T, (Fintype.card (F i) - 1) := by
  have partition : ((Finset.univ : Finset (∀ i, F i)).filter fun v => support v ∈ classes) =
      classes.biUnion exactSupport := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, exactSupport]
    exact ⟨fun h => ⟨_,h,rfl⟩, fun ⟨T,hT,hv⟩ => hv ▸ hT⟩
  rw [partition, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro T _
    exact exactSupport_card T
  · intro T _ U _ h
    exact disjoint_fibers T U h

end ThreeFieldSupport

#print axioms ThreeFieldSupport.exactSupport_card
#print axioms ThreeFieldSupport.sum_supports
