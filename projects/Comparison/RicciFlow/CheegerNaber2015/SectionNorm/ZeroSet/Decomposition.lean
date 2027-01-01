import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

/-! Recovering a singular component from equality with a density on an energy-zero set. -/

open MeasureTheory Set

namespace MeasureTheory.Measure

/-- If a measure agrees with an absolutely continuous correction on F, and
F covers Z up to volume zero, restriction to Z identifies the singular mass
carried there and the correction there. -/
theorem restrict_eq_singularPart_add_restrict_of_ae_cover
    {X : Type*} [MeasurableSpace X] {ν μ B : Measure X} [ν.HaveLebesgueDecomposition μ]
    {Z F : Set X} (hZ : MeasurableSet Z) (hF : MeasurableSet F)
    (hs : ν.singularPart μ Zᶜ = 0) (hB : B ≪ μ) (hagree : ν.restrict F = B.restrict F)
    (hcover : μ (Z \ F) = 0) : ν.restrict Z = ν.singularPart μ + B.restrict Z := by
  have hσF : ν.singularPart μ F = 0 := by
    apply restrict_eq_zero.mp
    rw [← singularPart_restrict ν μ hF]
    apply singularPart_eq_zero_of_ac
    rw [hagree]
    exact absolutelyContinuous_restrict.trans hB
  have hσT : ν.singularPart μ (Z \ F)ᶜ = 0 := by
    have hsub : (Z \ F)ᶜ ⊆ Zᶜ ∪ F := by intro x hx; by_cases hxZ : x ∈ Z <;> grind
    exact measure_mono_null hsub (measure_union_null hs hσF)
  have hT : ν.restrict (Z \ F) = ν.singularPart μ := (singularPart_eq_restrict hσT hcover).symm
  have hBT : B.restrict (Z \ F) = 0 := restrict_eq_zero.mpr (hB hcover)
  have hZF : ν.restrict (Z ∩ F) = B.restrict (Z ∩ F) :=
    restrict_congr_mono inter_subset_right hagree
  have hpartition : Z = (Z ∩ F) ∪ (Z \ F) := by ext x; by_cases x ∈ F <;> simp_all
  have hdis : Disjoint (Z ∩ F) (Z \ F) := disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
  rw [hpartition, restrict_union hdis (hZ.diff hF), restrict_union hdis (hZ.diff hF),
    hZF, hT, hBT, add_zero, add_comm]

end MeasureTheory.Measure
