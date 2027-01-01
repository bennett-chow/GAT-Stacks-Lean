import RicciFlow.CheegerNaber2015.SectionNorm.MeasureOrder
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Integration.LocallyFiniteJordanUniqueness
import DifferentialGeometry.Analysis.Elliptic.WeakLaplacian

/-! Sharp negative variation estimates for a represented distributional Laplacian. -/

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry
open Geometry.Operator Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A nonnegative locally integrable distributional lower-bound error bounds the
negative Jordan measure by its own density, even when the error is discontinuous. -/
theorem jordan_negative_le_withDensity_of_weak_bound
    (g : SmoothRiemannianMetric I M) {q b : M → ℝ} (hb0 : ∀ x, 0 ≤ b x)
    (hweak : IsLaplacianLEDistributionalOn g (fun x => -q x) b univ)
    {P N : Measure M} [P.Regular] [N.Regular] (hPN : P ⟂ₘ N)
    (hpair : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      (∫ x, q x * ΔG g φ x ∂riemannianVolumeMeasure I M g) = (∫ x, φ x ∂P) - ∫ x, φ x ∂N) :
    N ≤ (riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (b x)) := by
  let μ := riemannianVolumeMeasure I M g
  let ρ := μ.withDensity (fun x => ENNReal.ofReal (b x))
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  have hbi : LocallyIntegrable b μ := locallyIntegrableOn_univ.mp hweak.bound_locallyIntegrableOn
  let : IsFiniteMeasureOnCompacts ρ := ⟨fun K hK => by
    rw [show ρ = μ.withDensity (fun x => ENNReal.ofReal (b x)) from rfl,
      withDensity_apply _ hK.measurableSet,
      ← ofReal_integral_eq_lintegral_ofReal (hbi.integrableOn_isCompact hK)
        (Eventually.of_forall hb0)]
    exact ENNReal.ofReal_lt_top⟩
  let : IsFiniteMeasureOnCompacts (ρ + P) := ⟨fun K hK => by
    rw [Measure.add_apply]
    exact ENNReal.add_lt_top.mpr ⟨hK.measure_lt_top, hK.measure_lt_top⟩⟩
  apply Measure.le_of_le_add_of_mutuallySingular (ρ := P) _ hPN.symm
  change N ≤ ρ + P
  apply measure_le_of_integral_le_nonneg_smooth_compact (I := I)
  intro φ hφ hφ0
  rw [integral_add_measure (φ.contMDiff.continuous.integrable_of_hasCompactSupport hφ)
    (φ.contMDiff.continuous.integrable_of_hasCompactSupport hφ)]
  have hm : AEMeasurable (fun x => ENNReal.ofReal (b x)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable hbi.aestronglyMeasurable.aemeasurable
  rw [show ρ = μ.withDensity (fun x => ENNReal.ofReal (b x)) from rfl,
    integral_withDensity_eq_integral_toReal_smul₀ hm (Eventually.of_forall fun _ =>
      ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hb0 _), smul_eq_mul]
  have h := hweak.test_le φ hφ (subset_univ _) hφ0
  simp only [neg_mul, integral_neg, hpair φ hφ] at h
  linarith

end DifferentialGeometry
