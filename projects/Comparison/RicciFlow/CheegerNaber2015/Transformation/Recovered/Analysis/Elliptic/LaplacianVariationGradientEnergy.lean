/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.BoundedLipschitzMeasureReplacement
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Sobolev.GradientEnergyMeasurability
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.HarmonicGradient
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Sobolev.TensorH1SmoothEnergy
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Operator.GradientEnergySupport
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Measure.BallProbability
import Mathlib.Tactic

/-! Local gradient energy from bounded original Lipschitz data and Laplacian variation. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology NNReal ENNReal RealInnerProductSpace InnerProductSpace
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

/-- A quantitative finite-manifold estimate for bounded original Lipschitz data
whose distributional Laplacian is an actual signed measure. The variation is
restricted to the replacement ball; no smooth Laplacian density is assumed. -/
theorem integral_gradient_le_laplacian_variation_and_large_radius
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o y : M) {r R q : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hq : 0 ≤ q)
    (hy : 8 * R ≤ (riemannianEDistOf g o y).toReal)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (36 * R))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {f : M → ℝ} {L : ℝ≥0}
    (hf : ∀ x z, edist (f x) (f z) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x z)
    (hfc : HasCompactSupport f) {A : ℝ} (hA : 0 ≤ A) (hbound : ∀ x, |f x| ≤ A)
    (σ : SignedMeasure M) [IsFiniteMeasure σ.variation]
    (hσ : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      tsupport (φ : M → ℝ) ⊆ riemannianBallOf g o (4 * R) →
      (∫ x, f x * ΔG g φ x ∂riemannianVolumeMeasure I M g) = ∫ᵛ x, φ x ∂<•σ) :
    (∫ x in riemannianBallOf g o r, normGradSqFun g f x
      ∂riemannianVolumeMeasure I M g) ≤
      4 * A * σ.variation.real (riemannianBallOf g o (4 * R)) +
      8 * chengYauEnergyConstant (Module.finrank ℝ E) * (R⁻¹ ^ 2 + q ^ 2) * A ^ 2 *
        (riemannianVolumeMeasure I M g).real (riemannianBallOf g o r) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hR : 0 < R := hr.trans_le hrR
  have hRic' : ricciBoundedBelowOn g (riemannianBallOf g o (9 * (4 * R)))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))) := by
    simpa only [show (9 : ℝ) * (4 * R) = 36 * R by ring] using hRic
  obtain ⟨u₀, u, b, _, _, hb, hrep, hbharm, hbabs, _, _, herrorI, herror⟩ :=
    exists_bounded_ball_harmonic_replacement_of_lipschitz_measure g hg hn o y
      (show 0 < 4 * R by positivity) hq
      (by simpa only [show (2 : ℝ) * (4 * R) = 8 * R by ring] using hy)
      hRic' hf hfc hA hbound σ hσ
  let U := riemannianBallOf g o r
  let V := riemannianBallOf g o (4 * R)
  let B := 4 * chengYauEnergyConstant (Module.finrank ℝ E) * (R⁻¹ ^ 2 + q ^ 2) * A ^ 2
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hV : IsOpen V := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hUV : U ⊆ V := riemannianBallOf_mono g o (by linarith)
  have hbI := (tensorH1_local_smooth_gradient_energy_le g u hV
    (hb.of_le (by simp)) hrep.symm).1
  have hfI : IntegrableOn (normGradSqFun g f) U μ :=
    integrableOn_normGradSq_lipschitz_of_measure_ne_top g hf
      (riemannianBall_volume_ne_zero_ne_top g hg o hr).2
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
  let e := fun x => g.inner x (gradFun g b x - gradFun g f x)
    (gradFun g b x - gradFun g f x)
  have hpoint (x : M) : normGradSqFun g f x ≤ 2 * e x + 2 * normGradSqFun g b x := by
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    have hnorm (v : TangentSpace I x) : g.inner x v v = ‖v‖ ^ 2 :=
      real_inner_self_eq_norm_sq v
    have ht : ‖gradFun g f x‖ ≤
        ‖gradFun g b x - gradFun g f x‖ + ‖gradFun g b x‖ := by
      simpa only [sub_sub_cancel, add_comm] using norm_sub_le
        (gradFun g b x) (gradFun g b x - gradFun g f x)
    simp only [normGradSqFun_def, e, hnorm]
    nlinarith [norm_nonneg (gradFun g f x),
      norm_nonneg (gradFun g b x - gradFun g f x), norm_nonneg (gradFun g b x),
      sq_nonneg (‖gradFun g b x - gradFun g f x‖ - ‖gradFun g b x‖)]
  have hsplit := setIntegral_mono_on hfI
    (((herrorI.mono_set hUV).const_mul 2).add ((hbI.mono_set hUV).const_mul 2))
    hU.measurableSet (fun x _ => hpoint x)
  change (∫ x in U, normGradSqFun g f x ∂μ) ≤
    ∫ x in U, 2 * e x +
      2 * normGradSqFun g b x ∂μ at hsplit
  rw [integral_add ((herrorI.mono_set hUV).const_mul 2) ((hbI.mono_set hUV).const_mul 2),
    integral_const_mul, integral_const_mul] at hsplit
  have hsmall := setIntegral_mono_set herrorI
    (Eventually.of_forall fun x => metric_inner_self_nonneg g x _)
    (Eventually.of_forall hUV)
  have hh : (∫ x in U, normGradSqFun g f x ∂μ) ≤
      4 * A * σ.variation.real V + 2 * B * μ.real U := by
    nlinarith only [hsplit, hsmall, herror, hbenergy]
  exact hh.trans_eq (by dsimp only [B, U, V, μ]; ring)
end DifferentialGeometry
