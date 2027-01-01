/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.TentEnergy
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.CompactTest

/-! Exact mass and energy of the original radial cutoff and its zero-boundary Sobolev lift. -/

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped ENNReal Manifold ContDiff

namespace DifferentialGeometry
open Geometry.Operator Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Integral.Measure Integral.L2 Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The normalized mass of the cutoff is the integral of the unit quadratic profile. -/
theorem integral_quadraticBallCutoff_eq (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (o : M) {R : ℝ} (hR : 0 < R) :
    let μ := riemannianVolumeMeasure I M g
    (∫ x, quadraticBallCutoff g o R x ∂μ) = R ^ 2 * ∫ x in riemannianBallOf g o R,
      1 - ((riemannianEDistOf g o x).toReal / R) ^ 2 ∂μ := by
  intro μ
  obtain ⟨_, ho, _, _⟩ := quadraticBallCutoff_properties g hg o hR
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero ho, ← integral_const_mul]
  have hU : MeasurableSet (riemannianBallOf g o R) :=
    (isOpen_lt (continuous_riemannianEDist g o) continuous_const).measurableSet
  apply setIntegral_congr_fun hU
  intro x hx
  have hxr : (riemannianEDistOf g o x).toReal < R := ENNReal.toReal_lt_of_lt_ofReal hx
  simp only [quadraticBallCutoff, cappedSquaredDistance, min_eq_right hxr.le]
  field_simp

/-- Exact energy identity for the canonical H¹ representative. The boundary need only be
a metric sphere and can meet the cut locus. -/
theorem exists_scalarH10_quadraticBallCutoff_energy (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (o : M) {R : ℝ} (hR : 0 < R) :
    let μ := riemannianVolumeMeasure I M g
    let U := riemannianBallOf g o R
    let χ := quadraticBallCutoff g o R
    ∃ v : TensorH1Compl g 0 0, v ∈ scalarH10 g U ∧
      (tensorH1ScalarLpNoncompact g v : M → ℝ) =ᵐ[μ] χ ∧
      ‖tensorCovGradL2Compl g 0 0 v‖ ^ 2 =
        4 * (R ^ 2 * μ.real U - ∫ x, χ x ∂μ) := by
  intro μ U χ
  obtain ⟨hp, ho, hc, L, hl⟩ := quadraticBallCutoff_properties g hg o hR
  obtain ⟨v, hv⟩ := exists_tensorH1_of_compact_lipschitz g hl hc
  refine ⟨v, mem_scalarH10_of_nonnegative_compact_lipschitz g hl hc hp ho v hv, hv, ?_⟩
  have hU : MeasurableSet U :=
    (isOpen_lt (continuous_riemannianEDist g o) continuous_const).measurableSet
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hfin : μ U ≠ ⊤ := ((measure_mono (t := riemannianClosedBallOf g o R)
    (fun y hy => (show riemannianEDistOf g o y < ENNReal.ofReal R from hy).le)).trans_lt
      (hg.closedEBall_isCompact o R).measure_lt_top).ne
  have hi : Integrable χ μ := (Analysis.Sobolev.IntrinsicLp.intrinsic_lip_cont g hl
    ).integrable_of_hasCompactSupport hc
  rw [tensorH1_compact_lipschitz_self_energy g hl hc v hv,
    integral_congr_ae (ae_normGradSq_quadraticBallCutoff g hg o hR), integral_indicator hU]
  calc
    _ = ∫ x in U, 4 * (R ^ 2 - χ x) ∂μ := by
      apply setIntegral_congr_fun hU
      intro x hx
      simp only [χ, quadraticBallCutoff, cappedSquaredDistance,
        min_eq_right (ENNReal.toReal_lt_of_lt_ofReal hx).le]
      ring
    _ = _ := by
      have hci : IntegrableOn (fun _ : M => R ^ 2) U μ := integrableOn_const hfin
      rw [integral_const_mul, integral_sub hci hi.integrableOn,
        setIntegral_const, smul_eq_mul, setIntegral_eq_integral_of_forall_compl_eq_zero ho,
        mul_comm (μ.real U)]

end DifferentialGeometry
