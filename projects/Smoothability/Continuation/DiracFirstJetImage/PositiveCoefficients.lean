import Continuation.DiracFirstJet.Donor.ChartCoefficients
import Smoothability.Analysis.CompactCoefficientExtension

/-! Genuine compact extensions of the actual positive coefficients. The scalar cutoff is the
  accepted Integration choice; the original Dirac fields and germs are retained. -/
noncomputable section
namespace IndexTheory.Index.Spin4.ChartCoefficientExtension4
open Bundle Filter Set DifferentialGeometry
open ChartCoefficients4 Smoothability.CoefficientExtension
open scoped Manifold ContDiff Topology NNReal

private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance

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
def positiveCoefficientField (a b : M) : CoeffIndex → EuStd → (positiveSpinors →L[ℝ]
  negativeSpinors)
  | none => positiveZerothCoefficient A g q a b
  | some j => positivePrincipalCoefficient (C := C) g q a b j


theorem contDiffOn_positiveCoefficientField (R : SpinCFrameRegularity4 A g q)
    (a b : M) (k : CoeffIndex) :
    ContDiffOn ℝ ∞ (positiveCoefficientField A g q a b k) (chartCoefficientDomain (C := C) a b) :=
      by
  cases k with
  | none => exact contDiffOn_positiveZerothCoefficient A g q R a b
  | some j => exact contDiffOn_positivePrincipalCoefficient A g q R a b j

/-- All positive coefficients use the same actual chosen cutoff associated
only with the compact set and the exact chart intersection domain. -/
def extendedPositiveCoefficient (a b : M) {K : Set EuStd}
    (hK : IsCompact K) (hKΩ : K ⊆ chartCoefficientDomain (C := C) a b) (k : CoeffIndex) :
    EuStd → (positiveSpinors →L[ℝ] negativeSpinors) :=
  compactExtension hK (isOpen_chartCoefficientDomain a b) hKΩ (positiveCoefficientField A g q a b k)


theorem extendedPositiveCoefficient_properties (R : SpinCFrameRegularity4 A g q)
    (a b : M) {K : Set EuStd} (hK : IsCompact K)
    (hKΩ : K ⊆ chartCoefficientDomain (C := C) a b) (k : CoeffIndex) :
    ContDiff ℝ ∞ (extendedPositiveCoefficient A g q a b hK hKΩ k) ∧
      HasCompactSupport (extendedPositiveCoefficient A g q a b hK hKΩ k) ∧
      tsupport (extendedPositiveCoefficient A g q a b hK hKΩ k) ⊆ chartCoefficientDomain (C := C)
        a b :=
  ⟨contDiff_compactExtension hK _ hKΩ (contDiffOn_positiveCoefficientField A g q R a b k),
    hasCompactSupport_compactExtension hK _ hKΩ _, tsupport_compactExtension_subset hK _ hKΩ _⟩

/-- One actual accepted cutoff retains every positive coefficient germ. -/
theorem extendedPositiveCoefficients_agree_near (a b : M) {K : Set EuStd}
    (hK : IsCompact K) (hKΩ : K ⊆ chartCoefficientDomain (C := C) a b) :
    ∀ᶠ x in 𝓝ˢ K, ∀ k : CoeffIndex,
      extendedPositiveCoefficient A g q a b hK hKΩ k x = positiveCoefficientField A g q a b k x ∧
        fderiv ℝ (extendedPositiveCoefficient A g q a b hK hKΩ k) x =
          fderiv ℝ (positiveCoefficientField A g q a b k) x :=
  compactExtension_family_eventuallyEq hK (isOpen_chartCoefficientDomain a b) hKΩ
    (positiveCoefficientField A g q a b)

/-- The extended positive coefficients preserve the actual original Dirac
expression on a neighborhood of K, for every input function at once. -/
theorem extendedPositiveExpression_eq_chartExpression_near (a b : M) {K : Set EuStd}
    (hK : IsCompact K) (hKΩ : K ⊆ chartCoefficientDomain (C := C) a b) :
    ∀ᶠ y in 𝓝ˢ K, ∀ ψ : EuStd → positiveSpinors,
      (∑ j, extendedPositiveCoefficient A g q a b hK hKΩ (some j) y
        (fderiv ℝ ψ y (EuclideanSpace.single j 1))) +
          extendedPositiveCoefficient A g q a b hK hKΩ none y (ψ y) =
      WeakChartTranspose4.positiveChartExpression A g q a b (ψ ∘
        toEuclidean)
          (toEuclidean.symm y) := by
  filter_upwards [extendedPositiveCoefficients_agree_near A g q a b hK hKΩ,
    (isOpen_chartCoefficientDomain a b).mem_nhdsSet.mpr hKΩ] with y he hy
  intro ψ
  rw [positiveChartExpression_eq_coefficients A g q a b ψ hy]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    rw [(he (some j)).1]
    rfl
  · rw [(he none).1]
    rfl

end IndexTheory.Index.Spin4.ChartCoefficientExtension4
