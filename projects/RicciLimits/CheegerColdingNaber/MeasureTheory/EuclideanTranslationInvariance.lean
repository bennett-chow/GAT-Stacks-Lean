/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! Coordinate-axis invariance implies invariance under all Euclidean translations. -/
noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators
namespace MeasureTheory.Measure

/-- The same original measure invariant under every coordinate translation is
invariant under every vector translation. No product-measure identity is assumed. -/
theorem map_vector_translation_eq_of_coordinate_translations
    {ι Y : Type*} [Finite ι] [DecidableEq ι] [MeasurableSpace Y]
    (μ : Measure (EuclideanSpace ℝ ι × Y))
    (haxis : ∀ j : ι, ∀ t : ℝ,
      μ.map (fun x => (PiLp.single 2 j t + x.1, x.2)) = μ)
    (v : EuclideanSpace ℝ ι) :
    μ.map (fun x => (v + x.1, x.2)) = μ := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let T (a : EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι × Y) := (a + x.1, x.2)
  have hT (a : EuclideanSpace ℝ ι) : Measurable (T a) := by dsimp [T]; fun_prop
  have hadd (a b : EuclideanSpace ℝ ι) (ha : μ.map (T a) = μ)
      (hb : μ.map (T b) = μ) : μ.map (T (a + b)) = μ := by
    have he : T (a + b) = T a ∘ T b := by
      funext x
      simp only [T, Function.comp_apply, add_assoc]
    rw [he, ← Measure.map_map (hT a) (hT b), hb, ha]
  have hsum (s : Finset ι) : μ.map (T (∑ j ∈ s, PiLp.single 2 j (v j))) = μ := by
    induction s using Finset.induction_on with
    | empty =>
      simpa only [Finset.sum_empty, T, zero_add, Prod.mk.eta] using! (Measure.map_id (μ := μ))
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj]
      exact hadd _ _ (haxis j (v j)) ih
  have hv : (∑ j : ι, PiLp.single 2 j (v j)) = v := by
    apply (WithLp.equiv 2 _).injective
    funext j
    simp
  simpa only [hv] using hsum Finset.univ
end MeasureTheory.Measure
