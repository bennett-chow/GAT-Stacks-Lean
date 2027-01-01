import Continuation.DiracFirstJet.Donor.ChartCoefficients
import Smoothability.Analysis.CompactCoefficientExtension

/-! Negative-chirality receiving proof adapted from the verified positive estimate.
The original negative operator, real chart maps and hypotheses are retained.
The same receiving compact coefficient extension is used throughout. -/
noncomputable section
namespace IndexTheory.Index.Spin4.ChartCoefficientExtension4
open Bundle Filter Set DifferentialGeometry
open ChartCoefficients4 Smoothability.CoefficientExtension
open scoped Manifold ContDiff Topology NNReal

private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
local notation "CoeffIndex" => Option (Fin (Module.finrank ℝ E4))

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x, MetricTangentCoframe g x)

/-- `none` indexes the genuine zeroth coefficient, and `some j` the genuine
principal coefficient. This finite family uses only the original chiral models. -/
def negativeCoefficientField (a b : M) : CoeffIndex → EuStd → (negativeSpinors →L[ℝ]
  positiveSpinors)
  | none => negativeZerothCoefficient A g q a b
  | some j => negativePrincipalCoefficient (C := C) g q a b j


theorem contDiffOn_negativeCoefficientField (R : SpinCFrameRegularity4 A g q)
    (a b : M) (k : CoeffIndex) :
    ContDiffOn ℝ ∞ (negativeCoefficientField A g q a b k) (chartCoefficientDomain (C := C) a b) :=
      by
  cases k with
  | none => exact contDiffOn_negativeZerothCoefficient A g q R a b
  | some j => exact contDiffOn_negativePrincipalCoefficient A g q R a b j

/-- All negative coefficients use the same actual chosen cutoff associated
only with the compact set and the exact chart intersection domain. -/
def extendedNegativeCoefficient (a b : M) {K : Set EuStd}
    (hK : IsCompact K) (hKΩ : K ⊆ chartCoefficientDomain (C := C) a b) (k : CoeffIndex) :
    EuStd → (negativeSpinors →L[ℝ] positiveSpinors) :=
  compactExtension hK (isOpen_chartCoefficientDomain a b) hKΩ (negativeCoefficientField A g q a b k)


theorem extendedNegativeCoefficient_properties (R : SpinCFrameRegularity4 A g q)
    (a b : M) {K : Set EuStd} (hK : IsCompact K)
    (hKΩ : K ⊆ chartCoefficientDomain (C := C) a b) (k : CoeffIndex) :
    ContDiff ℝ ∞ (extendedNegativeCoefficient A g q a b hK hKΩ k) ∧
      HasCompactSupport (extendedNegativeCoefficient A g q a b hK hKΩ k) ∧
      tsupport (extendedNegativeCoefficient A g q a b hK hKΩ k) ⊆ chartCoefficientDomain (C := C)
        a b :=
  ⟨contDiff_compactExtension hK _ hKΩ (contDiffOn_negativeCoefficientField A g q R a b k),
    hasCompactSupport_compactExtension hK _ hKΩ _, tsupport_compactExtension_subset hK _ hKΩ _⟩

/-- One actual accepted cutoff retains every negative coefficient germ. -/
theorem extendedNegativeCoefficients_agree_near (a b : M) {K : Set EuStd}
    (hK : IsCompact K) (hKΩ : K ⊆ chartCoefficientDomain (C := C) a b) :
    ∀ᶠ x in 𝓝ˢ K, ∀ k : CoeffIndex,
      extendedNegativeCoefficient A g q a b hK hKΩ k x = negativeCoefficientField A g q a b k x ∧
        fderiv ℝ (extendedNegativeCoefficient A g q a b hK hKΩ k) x =
          fderiv ℝ (negativeCoefficientField A g q a b k) x :=
  compactExtension_family_eventuallyEq hK (isOpen_chartCoefficientDomain a b) hKΩ
    (negativeCoefficientField A g q a b)

/-- The extended negative coefficients preserve the actual original Dirac
expression on a neighborhood of K, for every input function at once. -/
theorem extendedNegativeExpression_eq_chartExpression_near (a b : M) {K : Set EuStd}
    (hK : IsCompact K) (hKΩ : K ⊆ chartCoefficientDomain (C := C) a b) :
    ∀ᶠ y in 𝓝ˢ K, ∀ ψ : EuStd → negativeSpinors,
      (∑ j, extendedNegativeCoefficient A g q a b hK hKΩ (some j) y
        (fderiv ℝ ψ y (EuclideanSpace.single j 1))) +
          extendedNegativeCoefficient A g q a b hK hKΩ none y (ψ y) =
      WeakChartTranspose4.negativeChartExpression A g q a b (ψ ∘
        toEuclidean)
          (toEuclidean.symm y) := by
  filter_upwards [extendedNegativeCoefficients_agree_near A g q a b hK hKΩ,
    (isOpen_chartCoefficientDomain a b).mem_nhdsSet.mpr hKΩ] with y he hy
  intro ψ
  rw [negativeChartExpression_eq_coefficients A g q a b ψ hy]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    rw [(he (some j)).1]
    rfl
  · rw [(he none).1]
    rfl

end IndexTheory.Index.Spin4.ChartCoefficientExtension4
