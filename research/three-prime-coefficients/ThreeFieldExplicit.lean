import ThreeFieldFibers

namespace ThreeFieldSupport

open scoped BigOperators Classical

variable {F : Fin 3 → Type*} [∀ i, Field (F i)] [∀ i, Fintype (F i)]

private def twoClasses : Finset (Finset (Fin 3)) := {{0,1},{0,2},{1,2}}
private def starClasses (i : Fin 3) : Finset (Finset (Fin 3)) := insert {i} (twoClasses.filter (i ∈ ·))
private def doubleStarClasses (i : Fin 3) : Finset (Finset (Fin 3)) := twoClasses.filter (i ∈ ·)

private theorem twoClasses_iff : ∀ T : Finset (Fin 3), T ∈ twoClasses ↔ T.card = 2 := by decide
private theorem starClasses_iff : ∀ (i : Fin 3) (T : Finset (Fin 3)), T ∈ starClasses i ↔
    (T.card = 1 ∨ T.card = 2) ∧ i ∈ T := by decide
private theorem doubleStarClasses_iff : ∀ (i : Fin 3) (T : Finset (Fin 3)), T ∈ doubleStarClasses i ↔
    T.card = 2 ∧ i ∈ T := by decide

private theorem doubletons_card : (doubletons : Finset (∀ i, F i)).card =
    ∑ T ∈ twoClasses, ∏ i ∈ T, (Fintype.card (F i) - 1) := by
  rw [← sum_supports]
  congr 1
  ext x
  simp [mem_doubletons, twoClasses_iff]

private theorem star_card (i : Fin 3) : (star i : Finset (∀ j, F j)).card =
    ∑ T ∈ starClasses i, ∏ j ∈ T, (Fintype.card (F j) - 1) := by
  rw [← sum_supports]
  congr 1
  ext x
  simp [mem_star_support, starClasses_iff]

private theorem doubleStar_card (i : Fin 3) : (doubleStar i : Finset (∀ j, F j)).card =
    ∑ T ∈ doubleStarClasses i, ∏ j ∈ T, (Fintype.card (F j) - 1) := by
  rw [← sum_supports]
  congr 1
  ext x
  simp [mem_doubleStar, doubleStarClasses_iff]

private theorem star0 : starClasses 0 = {{0},{0,1},{0,2}} := by decide
private theorem star1 : starClasses 1 = {{1},{0,1},{1,2}} := by decide
private theorem star2 : starClasses 2 = {{2},{0,2},{1,2}} := by decide
private theorem dbl0 : doubleStarClasses 0 = {{0,1},{0,2}} := by decide
private theorem dbl1 : doubleStarClasses 1 = {{0,1},{1,2}} := by decide
private theorem dbl2 : doubleStarClasses 2 = {{0,2},{1,2}} := by decide

/-- The independence coefficients for the product of three finite fields. -/
theorem explicit_formula (k : ℕ) :
    let a := Fintype.card (F (0 : Fin 3)) - 1
    let b := Fintype.card (F (1 : Fin 3)) - 1
    let c := Fintype.card (F (2 : Fin 3)) - 1
    (family k : Finset (Finset (∀ i, F i))).card =
      (a*b+a*c+b*c).choose k +
        ((a+a*b+a*c).choose k - (a*b+a*c).choose k) +
        ((b+a*b+b*c).choose k - (a*b+b*c).choose k) +
        ((c+a*c+b*c).choose k - (a*c+b*c).choose k) := by
  dsimp only
  rw [count_formula, doubletons_card, Fin.sum_univ_three]
  simp only [star_card, doubleStar_card, star0, star1, star2, dbl0, dbl1, dbl2, twoClasses]
  have h01_02 : ({0,1} : Finset (Fin 3)) ∉ ({{0,2}} : Finset (Finset (Fin 3))) := by decide
  have h01_12 : ({0,1} : Finset (Fin 3)) ∉ ({{1,2}} : Finset (Finset (Fin 3))) := by decide
  have h02_12 : ({0,2} : Finset (Fin 3)) ∉ ({{1,2}} : Finset (Finset (Fin 3))) := by decide
  have h01_last : ({0,1} : Finset (Fin 3)) ∉ ({{0,2},{1,2}} : Finset (Finset (Fin 3))) := by decide
  have hs0 : ({0} : Finset (Fin 3)) ∉ ({{0,1},{0,2}} : Finset (Finset (Fin 3))) := by decide
  have hs1 : ({1} : Finset (Fin 3)) ∉ ({{0,1},{1,2}} : Finset (Finset (Fin 3))) := by decide
  have hs2 : ({2} : Finset (Fin 3)) ∉ ({{0,2},{1,2}} : Finset (Finset (Fin 3))) := by decide
  simp only [Finset.sum_insert h01_02, Finset.sum_insert h01_12, Finset.sum_insert h02_12,
    Finset.sum_insert h01_last, Finset.sum_insert hs0, Finset.sum_insert hs1, Finset.sum_insert hs2,
    Finset.sum_singleton, Finset.prod_singleton,
    Finset.prod_insert (show (0 : Fin 3) ∉ ({1} : Finset (Fin 3)) by decide),
    Finset.prod_insert (show (0 : Fin 3) ∉ ({2} : Finset (Fin 3)) by decide),
    Finset.prod_insert (show (1 : Fin 3) ∉ ({2} : Finset (Fin 3)) by decide)]
  ac_rfl

end ThreeFieldSupport

#print axioms ThreeFieldSupport.explicit_formula
