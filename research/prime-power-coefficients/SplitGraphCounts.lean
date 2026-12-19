import Mathlib

namespace PrimePowerIndependence

open Finset
open scoped Classical

variable {V : Type*} [Fintype V]

private def independent (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v

noncomputable def family (G : SimpleGraph V) (k : ℕ) : Finset (Finset V) :=
  (univ.powersetCard k).filter (independent G)

noncomputable def permitted (G : SimpleGraph V) (low : Finset V) (high : V) : Finset V :=
  low.filter fun v => ¬ G.Adj high v

private noncomputable def withHigh (G : SimpleGraph V) (low : Finset V) (j : ℕ) (v : V) :
    Finset (Finset V) :=
  ((permitted G low v).powersetCard j).image (insert v)

omit [Fintype V] in
private theorem mem_withHigh (G : SimpleGraph V) (low : Finset V) (j : ℕ)
    {v : V} {S : Finset V} (hv : v ∉ low) :
    S ∈ withHigh G low j v ↔ v ∈ S ∧ S.erase v ⊆ permitted G low v ∧ S.card = j + 1 := by
  simp only [withHigh, mem_image, mem_powersetCard]
  constructor
  · rintro ⟨T, ⟨sub, size⟩, rfl⟩
    have hnot : v ∉ T := fun hm => hv (mem_filter.mp (sub hm)).1
    simpa only [mem_insert_self, erase_insert hnot, card_insert_of_notMem hnot, size,
      true_and, and_true] using sub
  · rintro ⟨mem, sub, size⟩
    refine ⟨S.erase v, ⟨sub, ?_⟩, insert_erase mem⟩
    rw [card_erase_of_mem mem, size]
    omega

theorem split_count (G : SimpleGraph V) (low : Finset V)
    (hLow : independent G low)
    (hHigh : ∀ x ∉ low, ∀ y ∉ low, x ≠ y → G.Adj x y) (j : ℕ) :
    (family G (j + 1)).card =
      low.card.choose (j + 1) + ∑ v ∈ (univ \ low), (permitted G low v).card.choose j := by
  let high : Finset V := univ \ low
  have memHigh (v : V) : v ∈ high ↔ v ∉ low := by simp [high]
  have partition : family G (j+1) = low.powersetCard (j+1) ∪ high.biUnion (withHigh G low j) := by
    ext S
    simp only [family, mem_filter, mem_powersetCard, subset_univ, true_and, mem_union, mem_biUnion]
    constructor
    · rintro ⟨size, indep⟩
      by_cases sub : S ⊆ low
      · exact Or.inl ⟨sub, size⟩
      · obtain ⟨v, hvS, hvLow⟩ := not_subset.mp sub
        refine Or.inr ⟨v, (memHigh v).2 hvLow, (mem_withHigh G low j hvLow).2 ⟨hvS, ?_, size⟩⟩
        intro u hu
        obtain ⟨hne, huS⟩ := mem_erase.mp hu
        refine mem_filter.mpr ⟨?_, indep v hvS u huS⟩
        by_contra huLow
        exact indep v hvS u huS (hHigh v hvLow u huLow hne.symm)
    · rintro (⟨sub, size⟩ | ⟨v, hv, mem⟩)
      · exact ⟨size, fun u hu w hw => hLow u (sub hu) w (sub hw)⟩
      · obtain ⟨hvS, sub, size⟩ := (mem_withHigh G low j ((memHigh v).1 hv)).1 mem
        refine ⟨size, ?_⟩
        intro x hx y hy
        by_cases hxv : x = v
        · subst x
          by_cases hyv : y = v
          · subst y
            exact G.loopless.irrefl v
          · exact (mem_filter.mp (sub (mem_erase.mpr ⟨hyv, hy⟩))).2
        · by_cases hyv : y = v
          · subst y
            exact fun h => (mem_filter.mp (sub (mem_erase.mpr ⟨hxv, hx⟩))).2 (G.symm.symm x v h)
          · exact hLow x (mem_filter.mp (sub (mem_erase.mpr ⟨hxv, hx⟩))).1
              y (mem_filter.mp (sub (mem_erase.mpr ⟨hyv, hy⟩))).1
  rw [partition]
  have separate : Disjoint (low.powersetCard (j+1)) (high.biUnion (withHigh G low j)) := by
    refine disjoint_left.mpr ?_
    intro S hLowS hHighS
    obtain ⟨v, hv, hvs⟩ := mem_biUnion.mp hHighS
    have hnot := (memHigh v).1 hv
    exact hnot ((mem_powersetCard.mp hLowS).1 ((mem_withHigh G low j hnot).1 hvs).1)
  rw [card_union_of_disjoint separate, card_powersetCard, card_biUnion]
  · congr 1
    apply sum_congr rfl
    intro v hv
    unfold withHigh
    rw [card_image_of_injOn, card_powersetCard]
    intro S hS T hT equal
    have notS : v ∉ S := fun hm =>
      (memHigh v).1 hv (mem_filter.mp ((mem_powersetCard.mp hS).1 hm)).1
    have notT : v ∉ T := fun hm =>
      (memHigh v).1 hv (mem_filter.mp ((mem_powersetCard.mp hT).1 hm)).1
    simpa only [erase_insert notS, erase_insert notT] using congrArg (fun U => U.erase v) equal
  · intro v hv w hw hne
    apply disjoint_left.mpr
    intro S vS wS
    have hv' := (memHigh v).1 hv
    have hw' := (memHigh w).1 hw
    obtain ⟨_, sub, _⟩ := (mem_withHigh G low j hv').1 vS
    have hwS := ((mem_withHigh G low j hw').1 wS).1
    exact hw' (mem_filter.mp (sub (mem_erase.mpr ⟨hne.symm, hwS⟩))).1

end PrimePowerIndependence

#print axioms PrimePowerIndependence.split_count
