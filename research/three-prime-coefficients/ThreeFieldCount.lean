import ThreeFieldSupport

namespace ThreeFieldSupport

open scoped BigOperators Classical

variable {F : Fin 3 → Type*} [∀ i, Field (F i)] [∀ i, Fintype (F i)]

private def valid (x : ∀ i, F i) : Prop :=
  x ≠ 0 ∧ ∃ y : ∀ i, F i, y ≠ 0 ∧ x*y = 0

omit [∀ i, Fintype (F i)] in
private theorem valid_iff (x : ∀ i, F i) :
    valid x ↔ (support x).card = 1 ∨ (support x).card = 2 := by
  refine ⟨support_card_one_or_two x, ?_⟩
  intro h
  apply (zero_divisor_iff_support x).2
  refine ⟨Finset.card_pos.mp (by omega), ?_⟩
  intro all
  have hc : (support x).card = 3 := by rw [all]; decide
  omega

private noncomputable def validVertices : Finset (∀ i, F i) := Finset.univ.filter valid

noncomputable def doubletons : Finset (∀ i, F i) :=
  Finset.univ.filter fun x => (support x).card = 2

noncomputable def star (i : Fin 3) : Finset (∀ i, F i) :=
  validVertices.filter fun x => i ∈ support x

noncomputable def doubleStar (i : Fin 3) : Finset (∀ i, F i) :=
  doubletons.filter fun x => i ∈ support x

private def independent (S : Finset (∀ i, F i)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x*y ≠ 0

noncomputable def family (k : ℕ) : Finset (Finset (∀ i, F i)) :=
  (validVertices.powersetCard k).filter independent

private noncomputable def singletonsAt (k : ℕ) (i : Fin 3) : Finset (Finset (∀ i, F i)) :=
  (star i).powersetCard k \ (doubleStar i).powersetCard k

private theorem mem_validVertices (x : ∀ i, F i) : x ∈ validVertices ↔ valid x := by
  simp [validVertices]

theorem mem_family {k : ℕ} {S : Finset (∀ i, F i)} :
    S ∈ family k ↔
      (∀ x ∈ S, x ≠ 0 ∧ ∃ y : ∀ i, F i, y ≠ 0 ∧ x*y=0) ∧
      S.card = k ∧ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → x*y ≠ 0) := by
  simp only [family, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff,
    mem_validVertices, valid, independent, and_assoc]

theorem mem_doubletons (x : ∀ i, F i) : x ∈ doubletons ↔ (support x).card = 2 := by
  simp [doubletons]

private theorem mem_star (i : Fin 3) (x : ∀ i, F i) : x ∈ star i ↔ valid x ∧ i ∈ support x := by
  simp [star, mem_validVertices]

theorem mem_doubleStar (i : Fin 3) (x : ∀ i, F i) :
    x ∈ doubleStar i ↔ (support x).card = 2 ∧ i ∈ support x := by
  simp [doubleStar, mem_doubletons]

theorem mem_star_support (i : Fin 3) (x : ∀ i, F i) :
    x ∈ star i ↔ ((support x).card = 1 ∨ (support x).card = 2) ∧ i ∈ support x := by
  rw [mem_star, valid_iff]

private theorem doubleStar_subset (i : Fin 3) : (doubleStar i : Finset (∀ i, F i)) ⊆ star i := by
  intro x hx
  obtain ⟨hcard, hi⟩ := (mem_doubleStar i x).mp hx
  exact (mem_star i x).mpr ⟨(valid_iff x).2 (Or.inr hcard),hi⟩

private theorem mem_singletonsAt {k : ℕ} {i : Fin 3} {S : Finset (∀ i, F i)} :
    S ∈ singletonsAt k i ↔
      (∀ x ∈ S, valid x ∧ i ∈ support x) ∧ S.card = k ∧ ∃ x ∈ S, support x = {i} := by
  simp only [singletonsAt, Finset.mem_sdiff, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨sub,card⟩,notDouble⟩
    have all : ∀ x ∈ S, valid x ∧ i ∈ support x := fun x hx => (mem_star i x).1 (sub hx)
    have hnot : ¬ S ⊆ doubleStar i := fun h => notDouble ⟨h,card⟩
    obtain ⟨x,hx,hn⟩ := Finset.not_subset.mp hnot
    have hcard : (support x).card = 1 := by
      rcases (valid_iff x).1 (all x hx).1 with h | h
      · exact h
      · exact (hn ((mem_doubleStar i x).2 ⟨h,(all x hx).2⟩)).elim
    obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hcard
    have eq : i = j := by
      have hi := (all x hx).2
      simpa [hj] using hi
    exact ⟨all,card,x,hx,by rw [hj,eq]⟩
  · rintro ⟨all,card,x,hx,hs⟩
    refine ⟨⟨fun _ ht => (mem_star i _).2 (all _ ht),card⟩,?_⟩
    rintro ⟨sub,_⟩
    have htwo := ((mem_doubleStar i x).1 (sub hx)).1
    simp [hs] at htwo

private theorem family_partition (k : ℕ) : (family k : Finset (Finset (∀ i, F i))) =
    (doubletons.powersetCard k) ∪ Finset.univ.biUnion (singletonsAt k) := by
  ext S
  simp only [family, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_union,
    Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨sub,card⟩,h⟩
    have all : ∀ x ∈ S, valid x := fun x hx => (mem_validVertices x).1 (sub hx)
    rcases (independent_classification (S : Set (∀ i, F i)) all).1 h with two | one
    · exact Or.inl ⟨fun _ hx => (mem_doubletons _).2 (two _ hx),card⟩
    · obtain ⟨i,single,common⟩ := one
      exact Or.inr ⟨i,mem_singletonsAt.2 ⟨fun x hx => ⟨all x hx,common x hx⟩,card,single⟩⟩
  · rintro (⟨sub,card⟩ | ⟨i,h⟩)
    · have two : ∀ x ∈ S, (support x).card = 2 := fun x hx => (mem_doubletons x).1 (sub hx)
      have all : ∀ x ∈ S, valid x := fun x hx => (valid_iff x).2 (Or.inr (two x hx))
      exact ⟨⟨fun _ hx => (mem_validVertices _).2 (all _ hx),card⟩,
        (independent_classification (S : Set (∀ i, F i)) all).2 (Or.inl two)⟩
    · obtain ⟨all,card,single⟩ := mem_singletonsAt.1 h
      exact ⟨⟨fun _ hx => (mem_validVertices _).2 (all _ hx).1,card⟩,
        (independent_classification (S : Set (∀ i, F i)) (fun x hx => (all x hx).1)).2
          (Or.inr ⟨i,single,fun x hx => (all x hx).2⟩)⟩

theorem count_formula (k : ℕ) : (family k : Finset (Finset (∀ i, F i))).card =
    (doubletons : Finset (∀ i, F i)).card.choose k +
      ∑ i : Fin 3, ((star i : Finset (∀ i, F i)).card.choose k -
        (doubleStar i : Finset (∀ i, F i)).card.choose k) := by
  rw [family_partition]
  have separate : Disjoint (doubletons.powersetCard k : Finset (Finset (∀ i, F i)))
      (Finset.univ.biUnion (singletonsAt k)) := by
    apply Finset.disjoint_left.mpr
    intro S hd hm
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hm
    obtain ⟨_,_,x,hx,he⟩ := mem_singletonsAt.mp hi
    have htwo := (mem_doubletons x).1 ((Finset.mem_powersetCard.mp hd).1 hx)
    simp [he] at htwo
  rw [Finset.card_union_of_disjoint separate, Finset.card_powersetCard,
    Finset.card_biUnion]
  · apply congrArg ((doubletons : Finset (∀ i, F i)).card.choose k + ·)
    apply Finset.sum_congr rfl
    intro i _
    rw [singletonsAt, Finset.card_sdiff_of_subset, Finset.card_powersetCard, Finset.card_powersetCard]
    exact Finset.powersetCard_mono (doubleStar_subset i)
  · intro i _ j _ hne
    apply Finset.disjoint_left.mpr
    intro S hi hj
    obtain ⟨_,_,one⟩ := mem_singletonsAt.mp hi
    obtain ⟨all,_,_⟩ := mem_singletonsAt.mp hj
    exact hne (unique_singleton_index (S := (S : Set (∀ i, F i))) one (fun x hx => (all x hx).2))

end ThreeFieldSupport

#print axioms ThreeFieldSupport.count_formula
