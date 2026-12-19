import Mathlib

namespace ThreeFieldSupport

open scoped Classical

variable {F : Fin 3 → Type*} [∀ i, Field (F i)]

noncomputable def support (x : ∀ i, F i) : Finset (Fin 3) :=
  Finset.univ.filter (fun i => x i ≠ 0)

@[simp] theorem mem_support (x : ∀ i, F i) (i : Fin 3) :
    i ∈ support x ↔ x i ≠ 0 := by
  simp [support]

theorem support_nonempty_iff (x : ∀ i, F i) : (support x).Nonempty ↔ x ≠ 0 := by
  constructor
  · rintro ⟨i,hi⟩ h
    exact (mem_support x i).1 hi (congrFun h i)
  · intro h
    by_contra hne
    apply h
    funext i
    by_contra hi
    exact hne ⟨i,(mem_support x i).2 hi⟩

theorem mul_zero_iff_disjoint (x y : ∀ i, F i) :
    x * y = 0 ↔ Disjoint (support x) (support y) := by
  rw [Finset.disjoint_left]
  constructor
  · intro h i hx hy
    have zero := congrFun h i
    exact (mul_ne_zero ((mem_support x i).1 hx) ((mem_support y i).1 hy)) zero
  · intro h
    funext i
    change x i * y i = 0
    by_cases hx : x i = 0
    · simp [hx]
    · have hy : y i = 0 := by
        by_contra hne
        exact h ((mem_support x i).2 hx) ((mem_support y i).2 hne)
      simp [hy]

theorem zero_divisor_iff_support (x : ∀ i, F i) :
    (x ≠ 0 ∧ ∃ y : ∀ i, F i, y ≠ 0 ∧ x*y = 0) ↔
      (support x).Nonempty ∧ support x ≠ Finset.univ := by
  constructor
  · rintro ⟨hx,y,hy,hmul⟩
    refine ⟨(support_nonempty_iff x).2 hx, ?_⟩
    intro all
    obtain ⟨i,hi⟩ := (support_nonempty_iff y).2 hy
    exact Finset.disjoint_left.mp ((mul_zero_iff_disjoint x y).1 hmul)
      (by rw [all]; exact Finset.mem_univ i) hi
  · rintro ⟨hx,notAll⟩
    have existsZero : ∃ i : Fin 3, x i = 0 := by
      by_contra h
      apply notAll
      ext i
      simp only [mem_support, Finset.mem_univ, iff_true]
      exact fun hi => h ⟨i,hi⟩
    obtain ⟨i,hi⟩ := existsZero
    let y : ∀ i, F i := fun j => if i = j then 1 else 0
    refine ⟨(support_nonempty_iff x).1 hx, y, ?_, ?_⟩
    · intro he
      have hz := congrFun he i
      change (if i = i then (1 : F i) else 0) = 0 at hz
      simp at hz
    · funext j
      change x j * y j = 0
      by_cases h : i = j
      · subst j
        simp [hi]
      · simp [y,h]

theorem support_card_one_or_two (x : ∀ i, F i)
    (hx : x ≠ 0 ∧ ∃ y : ∀ i, F i, y ≠ 0 ∧ x*y = 0) :
    (support x).card = 1 ∨ (support x).card = 2 := by
  have ⟨hne,hprop⟩ := (zero_divisor_iff_support x).1 hx
  have hpos := Finset.card_pos.mpr hne
  have hlt : (support x).card < 3 := by
    simpa using Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _,hprop⟩)
  omega

private theorem doubletons_intersect {A B : Finset (Fin 3)} (ha : A.card = 2) (hb : B.card = 2) :
    ¬ Disjoint A B := by
  intro h
  have hbound : (A ∪ B).card ≤ 3 := by simpa using Finset.card_le_univ (A ∪ B)
  rw [Finset.card_union_of_disjoint h, ha,hb] at hbound
  omega

/-- An independent family either uses only doubleton supports or all supports contain its singleton index. -/
theorem independent_classification (S : Set (∀ i, F i))
    (valid : ∀ x ∈ S, x ≠ 0 ∧ ∃ y : ∀ i, F i, y ≠ 0 ∧ x*y = 0) :
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → x*y ≠ 0) ↔
      (∀ x ∈ S, (support x).card = 2) ∨
        (∃ i : Fin 3, (∃ x ∈ S, support x = {i}) ∧ ∀ y ∈ S, i ∈ support y) := by
  constructor
  · intro h
    by_cases singles : ∃ i : Fin 3, ∃ x ∈ S, support x = {i}
    · obtain ⟨i,x,hx,hi⟩ := singles
      refine Or.inr ⟨i,⟨x,hx,hi⟩,?_⟩
      intro y hy
      by_cases he : x = y
      · rw [← he, hi]
        exact Finset.mem_singleton_self _
      · by_contra hni
        exact h x hx y hy he ((mul_zero_iff_disjoint x y).2 (by
          rw [hi, Finset.disjoint_singleton_left]
          exact hni))
    · apply Or.inl
      intro x hx
      rcases support_card_one_or_two x (valid x hx) with h1 | h2
      · obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h1
        exact (singles ⟨i,x,hx,hi⟩).elim
      · exact h2
  · rintro (all | ⟨i,_,common⟩) x hx y hy _ hzero
    · exact doubletons_intersect (all x hx) (all y hy) ((mul_zero_iff_disjoint x y).1 hzero)
    · exact Finset.disjoint_left.mp ((mul_zero_iff_disjoint x y).1 hzero) (common x hx) (common y hy)

theorem unique_singleton_index {S : Set (∀ i, F i)} {i j : Fin 3}
    (hi : ∃ x ∈ S, support x = {i}) (hj : ∀ y ∈ S, j ∈ support y) : i = j := by
  rcases hi with ⟨x,hx,he⟩
  have mem := hj x hx
  rw [he,Finset.mem_singleton] at mem
  exact mem.symm

end ThreeFieldSupport

#print axioms ThreeFieldSupport.independent_classification
#print axioms ThreeFieldSupport.unique_singleton_index
