import Continuation.DiracFirstJetImage.PositiveCoefficients
import Continuation.DiracNegativeFirstJetImage.NegativeCoefficients
import Mathlib.Topology.NhdsSet

/-! a common open neighborhood retains the same
already chosen chiral coefficient extensions and their actual derivatives. -/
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

/-- One open neighborhood works for both chiralities and all actual coefficients.
No new compact extension is selected. The neighborhood is chosen before any
unknown section or mollifier scale. -/
theorem exists_open_extendedCoefficients_agree (a b : M) {K : Set EuStd}
    (hK : IsCompact K) (hKΩ : K ⊆ chartCoefficientDomain (C := C) a b) :
    ∃ Ω : Set EuStd, IsOpen Ω ∧ K ⊆ Ω ∧
      Ω ⊆ chartCoefficientDomain (C := C) a b ∧
      (∀ x ∈ Ω, ∀ k : CoeffIndex,
        extendedPositiveCoefficient A g q a b hK hKΩ k x =
            positiveCoefficientField A g q a b k x ∧
          fderiv ℝ (extendedPositiveCoefficient A g q a b hK hKΩ k) x =
            fderiv ℝ (positiveCoefficientField A g q a b k) x) ∧
      (∀ x ∈ Ω, ∀ k : CoeffIndex,
        extendedNegativeCoefficient A g q a b hK hKΩ k x =
            negativeCoefficientField A g q a b k x ∧
          fderiv ℝ (extendedNegativeCoefficient A g q a b hK hKΩ k) x =
            fderiv ℝ (negativeCoefficientField A g q a b k) x) := by
  have he : ∀ᶠ x in 𝓝ˢ K,
      x ∈ chartCoefficientDomain (C := C) a b ∧
      (∀ k : CoeffIndex,
        extendedPositiveCoefficient A g q a b hK hKΩ k x =
            positiveCoefficientField A g q a b k x ∧
          fderiv ℝ (extendedPositiveCoefficient A g q a b hK hKΩ k) x =
            fderiv ℝ (positiveCoefficientField A g q a b k) x) ∧
      (∀ k : CoeffIndex,
        extendedNegativeCoefficient A g q a b hK hKΩ k x =
            negativeCoefficientField A g q a b k x ∧
          fderiv ℝ (extendedNegativeCoefficient A g q a b hK hKΩ k) x =
            fderiv ℝ (negativeCoefficientField A g q a b k) x) := by
    filter_upwards [(isOpen_chartCoefficientDomain (C := C) a b).mem_nhdsSet.mpr hKΩ,
      extendedPositiveCoefficients_agree_near A g q a b hK hKΩ,
      extendedNegativeCoefficients_agree_near A g q a b hK hKΩ] with x hx hp hn
    exact ⟨hx, hp, hn⟩
  obtain ⟨Ω, hΩ, hKO, hO⟩ := eventually_nhdsSet_iff_exists.mp he
  exact ⟨Ω, hΩ, hKO, fun x hx => (hO x hx).1,
    fun x hx => (hO x hx).2.1, fun x hx => (hO x hx).2.2⟩

end IndexTheory.Index.Spin4.ChartCoefficientExtension4
