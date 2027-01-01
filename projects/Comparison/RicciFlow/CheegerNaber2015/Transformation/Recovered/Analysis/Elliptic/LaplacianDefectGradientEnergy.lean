/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.BoundedSmoothBallHarmonicReplacement
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.HarmonicGradient
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Sobolev.TensorH1SmoothEnergy
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Operator.GradientEnergySupport
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Measure.BallProbability
import Mathlib.Tactic

/-! Local gradient energy from a bounded original function and its L1 Laplacian defect. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.Measure Integral.L2 Tensor0SBundle
open Geometry.Operator Geometry.Connection Geometry.Riemannian Geometry.Riemannian.VolumeComparison
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle I M)] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A quantitative finite-manifold estimate for a bounded original smooth
function with small L1 Laplacian defect. The harmonic replacement, its uniform
bound and its geometric gradient error are all constructed inside the proof. -/
theorem integral_gradient_le_laplacian_defect_and_large_radius
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o y : M) {r R q : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hq : 0 ≤ q)
    (hy : 8 * R ≤ (riemannianEDistOf g o y).toReal)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (36 * R))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (f : compactlySupportedSmoothFunctions I M) {A : ℝ} (hA : 0 ≤ A)
    (hbound : ∀ x, |f.val x| ≤ A) :
    (∫ x in riemannianBallOf g o r, normGradSqFun g f.val x
      ∂riemannianVolumeMeasure I M g) ≤
      4 * A * (∫ x in riemannianBallOf g o (4 * R), |laplacian (LeviCivita g) g f.val x|
        ∂riemannianVolumeMeasure I M g) +
      8 * chengYauEnergyConstant (Module.finrank ℝ E) * (R⁻¹ ^ 2 + q ^ 2) * A ^ 2 *
        (riemannianVolumeMeasure I M g).real (riemannianBallOf g o r) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hR : 0 < R := hr.trans_le hrR
  have hRic' : ricciBoundedBelowOn g (riemannianBallOf g o (9 * (4 * R)))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))) := by
    simpa only [show (9 : ℝ) * (4 * R) = 36 * R by ring] using hRic
  obtain ⟨u, b, _, hb, hrep, hbharm, hbabs, _, _, herrorI, herror⟩ :=
    exists_bounded_smooth_ball_harmonic_replacement g hg hn o y
      (show 0 < 4 * R by positivity) hq
      (by simpa only [show (2 : ℝ) * (4 * R) = 8 * R by ring] using hy)
      hRic' f hA hbound
  let U := riemannianBallOf g o r
  let V := riemannianBallOf g o (4 * R)
  let B := 4 * chengYauEnergyConstant (Module.finrank ℝ E) * (R⁻¹ ^ 2 + q ^ 2) * A ^ 2
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hV : IsOpen V := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hUV : U ⊆ V := riemannianBallOf_mono g o (by linarith)
  have hbI := (tensorH1_local_smooth_gradient_energy_le g u hV
    (hb.of_le (by simp)) hrep.symm).1
  have hfI : Integrable (normGradSqFun g f.val) μ :=
    (normGradSqFun_contMDiff g f.val.contMDiff).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_normGradSqFun g f.property)
  have hbpoint (x : M) (hx : x ∈ U) : normGradSqFun g b x ≤ B := by
    apply normGradSq_le_chengYau_of_harmonic_bound g hg o hR hq hA hb
      (c := 0) (by simpa only [sub_zero] using hbabs) hbharm
      (ricciBoundedBelowOn_mono (riemannianBallOf_mono g o (by linarith)) hRic)
    exact hx.le.trans (ENNReal.ofReal_le_ofReal hrR)
  have hbenergy : (∫ x in U, normGradSqFun g b x ∂μ) ≤ B * μ.real U := by
    have hvol : μ U ≠ ⊤ := (riemannianBall_volume_ne_zero_ne_top g hg o hr).2
    have hh := setIntegral_mono_on (hbI.mono_set hUV) (integrableOn_const hvol)
      hU.measurableSet hbpoint
    simpa only [integral_const, Measure.restrict_apply_univ, smul_eq_mul, measureReal_def,
      mul_comm] using hh
  have hpoint (x : M) (hx : x ∈ U) : normGradSqFun g f.val x ≤
      2 * normGradSqFun g (fun z => f.val z - b z) x + 2 * normGradSqFun g b x := by
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    have hdiff := gradFun_sub g (f.val.contMDiff.mdifferentiableAt (x := x) (by simp))
      ((hb.contMDiffAt (hV.mem_nhds (hUV hx))).mdifferentiableAt (by simp))
    have hnorm (v : TangentSpace I x) : g.inner x v v = ‖v‖ ^ 2 :=
      real_inner_self_eq_norm_sq v
    have ht : ‖gradFun g f.val x‖ ≤
        ‖gradFun g f.val x - gradFun g b x‖ + ‖gradFun g b x‖ := by
      simpa only [sub_add_cancel] using norm_add_le
        (gradFun g f.val x - gradFun g b x) (gradFun g b x)
    simp only [normGradSqFun_def, hdiff, hnorm]
    nlinarith [norm_nonneg (gradFun g f.val x),
      norm_nonneg (gradFun g f.val x - gradFun g b x), norm_nonneg (gradFun g b x),
      sq_nonneg (‖gradFun g f.val x - gradFun g b x‖ - ‖gradFun g b x‖)]
  have hsplit := setIntegral_mono_on hfI.integrableOn
    (((herrorI.mono_set hUV).const_mul 2).add ((hbI.mono_set hUV).const_mul 2))
    hU.measurableSet hpoint
  change (∫ x in U, normGradSqFun g f.val x ∂μ) ≤
    ∫ x in U, 2 * normGradSqFun g (fun z => f.val z - b z) x +
      2 * normGradSqFun g b x ∂μ at hsplit
  rw [integral_add ((herrorI.mono_set hUV).const_mul 2) ((hbI.mono_set hUV).const_mul 2),
    integral_const_mul, integral_const_mul] at hsplit
  have hsmall := setIntegral_mono_set herrorI
    (Eventually.of_forall (normGradSqFun_nonneg g (fun z => f.val z - b z)))
    (Eventually.of_forall hUV)
  have hh : (∫ x in U, normGradSqFun g f.val x ∂μ) ≤
      4 * A * (∫ x in V, |laplacian (LeviCivita g) g f.val x| ∂μ) + 2 * B * μ.real U := by
    nlinarith only [hsplit, hsmall, herror, hbenergy]
  exact hh.trans_eq (by dsimp only [B, U, V, μ]; ring)
end DifferentialGeometry
