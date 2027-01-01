/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientSegments
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.LocalVolumeRatio
import RicciFlow.CheegerNaber2015.Laplacian.MeasureTheory.MeanOscillation
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Local L1 Poincare inequalities for the actual Riemannian volume and gradient.
Source: Cheeger--Colding 1996, Theorem 2.11 and Remark 2.82, printed pp.198--205. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal ProbabilityTheory
namespace DifferentialGeometry
open Geometry.Operator Geometry.Riemannian Geometry.Riemannian.VolumeComparison Integral.Measure
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Local L1 Poincare with the actual conditional mean. Completeness and local
C1 regularity supply finite positive volume and all function integrability. -/
theorem lintegral_enorm_sub_ball_average_le_gradient
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {q r : ℝ} (hq : 0 ≤ q) (hr : 0 < r)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (3 * r))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 1 f (riemannianBallOf g o (3 * r))) :
    (∫⁻ x in riemannianBallOf g o r,
      ‖f x - ∫ y, f y ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o r]‖ₑ
        ∂riemannianVolumeMeasure I M g) ≤
      ENNReal.ofReal (4 * r * ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
        Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * r)))) *
      ∫⁻ y in riemannianBallOf g o (3 * r),
        ENNReal.ofReal (Real.sqrt (g.inner y (gradFun g f y) (gradFun g f y)))
        ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let : SigmaFinite μ := riemannianVolumeMeasure_sigmaFinite g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  let A := riemannianBallOf g o r
  let W := riemannianBallOf g o (3 * r)
  have hopen (s : ℝ) : IsOpen (riemannianBallOf g o s) :=
    isOpen_lt (Geometry.Riemannian.continuous_riemannianEDist g o) continuous_const
  have hA0 : μ A ≠ 0 := by
    apply (hopen r).measure_ne_zero μ
    refine ⟨o, ?_⟩
    change riemannianEDistOf g o o < ENNReal.ofReal r
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hr
  have hAK : A ⊆ riemannianClosedBallOf g o r := by
    intro x hx
    change riemannianEDistOf g o x < ENNReal.ofReal r at hx
    exact hx.le
  have hKW : riemannianClosedBallOf g o r ⊆ W := by
    intro x hx
    exact hx.trans_lt (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < 3 * r) |>.mpr
      (by linarith : r < 3 * r))
  have hAfin : μ A ≠ ⊤ :=
    ne_of_lt ((measure_mono hAK).trans_lt (hg.closedEBall_isCompact o r).measure_lt_top)
  have hfi : IntegrableOn f A μ :=
    ((hf.continuousOn.mono hKW).integrableOn_compact (hg.closedEBall_isCompact o r)).mono_set hAK
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : IsRiemannianManifold I M := ⟨fun _ _ => rfl⟩
  let : CompleteSpace M := hg.complete
  have hEnorm : IsMetricNorm (I := I) g :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
  have hpair := lintegral_pair_enorm_sub_le_gradient g hEnorm hn o hq hr
    (hopen r).measurableSet (hopen r).measurableSet (subset_refl A) (subset_refl A)
    (hopen (3 * r)) (subset_refl W) hRic hf
  have hmean := lintegral_enorm_sub_cond_le_pair_integral hA0 hAfin hfi
  apply hmean.trans ((mul_le_mul' le_rfl hpair).trans_eq ?_)
  let C := (2 : ℝ) ^ (Module.finrank ℝ E - 1) *
    Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * r))
  let V := μ A
  let F := ∫⁻ y in W, ENNReal.ofReal (Real.sqrt (g.inner y (gradFun g f y) (gradFun g f y))) ∂μ
  change V⁻¹ * (ENNReal.ofReal C * ENNReal.ofReal (2 * r) * (V + V) * F) =
    ENNReal.ofReal (4 * r * C) * F
  calc
    _ = (V⁻¹ * V) * (ENNReal.ofReal C * ENNReal.ofReal (2 * r) * 2 * F) := by ring
    _ = ENNReal.ofReal C * ENNReal.ofReal (2 * r) * 2 * F := by
      rw [ENNReal.inv_mul_cancel hA0 hAfin, one_mul]
    _ = _ := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ C),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ C * (2 * r))]
      congr 2
      ring


/-- Normalized local L1 Poincare. Its constant uses a model volume ratio,
so it is independent of the actual volume of the ball. -/
theorem lintegral_cond_enorm_sub_ball_average_le_gradient
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {q r : ℝ} (hq : 0 ≤ q) (hr : 0 < r)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (3 * r))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 1 f (riemannianBallOf g o (3 * r))) :
    (∫⁻ x, ‖f x - ∫ y, f y ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o r]‖ₑ
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o r]) ≤
      ENNReal.ofReal (4 * r * ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
        Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * r))) *
        (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (3 * r) /
          hyperbolicRadialVolume q (Module.finrank ℝ E - 1) r)) *
      ∫⁻ y, ENNReal.ofReal (Real.sqrt (g.inner y (gradFun g f y) (gradFun g f y)))
        ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o (3 * r)] := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  have hopen (s : ℝ) : IsOpen (riemannianBallOf g o s) :=
    isOpen_lt (Geometry.Riemannian.continuous_riemannianEDist g o) continuous_const
  have hpos {s : ℝ} (hs : 0 < s) : μ (riemannianBallOf g o s) ≠ 0 := by
    apply (hopen s).measure_ne_zero μ
    refine ⟨o, ?_⟩
    change riemannianEDistOf g o o < ENNReal.ofReal s
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hs
  have hfin (s : ℝ) : μ (riemannianBallOf g o s) ≠ ⊤ := by
    apply ne_of_lt ((measure_mono ?_).trans_lt (hg.closedEBall_isCompact o s).measure_lt_top)
    intro x hx
    change riemannianEDistOf g o x < ENNReal.ofReal s at hx
    exact hx.le
  have hm := riemannianBallOf_volume_le_hyperbolic_ratio g hg o hq hr
    (by linarith : r ≤ 3 * r) hRic
  have hP := lintegral_enorm_sub_ball_average_le_gradient g hg hn o hq hr hRic hf
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * r *
    ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
      Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * r))))]
  exact lintegral_cond_le_of_setLIntegral_le_of_mass_le
    (hpos hr) (hfin r) (hpos (by linarith : 0 < 3 * r)) (hfin (3 * r)) hm hP


/-- The real-integral normalized local L1 Poincare inequality. A compact
buffer for the gradient supplies integrability, with no global regularity. -/
theorem integral_cond_abs_sub_ball_average_le_gradient
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {q r ρ : ℝ}
    (hq : 0 ≤ q) (hr : 0 < r) (hρ : 3 * r < ρ)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (3 * r))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 1 f (riemannianBallOf g o ρ)) :
    (∫ x, |f x - ∫ y, f y ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o r]|
      ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o r]) ≤
      (4 * r * ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
        Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * r))) *
        (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (3 * r) /
          hyperbolicRadialVolume q (Module.finrank ℝ E - 1) r)) *
      ∫ y, Real.sqrt (g.inner y (gradFun g f y) (gradFun g f y))
        ∂(riemannianVolumeMeasure I M g)[|riemannianBallOf g o (3 * r)] := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hopen (s : ℝ) : IsOpen (riemannianBallOf g o s) :=
    isOpen_lt (Geometry.Riemannian.continuous_riemannianEDist g o) continuous_const
  have hsub {s : ℝ} (hs : s < ρ) :
      riemannianClosedBallOf g o s ⊆ riemannianBallOf g o ρ := by
    intro x hx
    exact hx.trans_lt (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < ρ) |>.mpr hs)
  have hAK (s : ℝ) : riemannianBallOf g o s ⊆ riemannianClosedBallOf g o s := by
    intro x hx
    change riemannianEDistOf g o x < ENNReal.ofReal s at hx
    exact hx.le
  let m := ∫ y, f y ∂μ[|riemannianBallOf g o r]
  have hi : Integrable (fun x => f x - m) μ[|riemannianBallOf g o r] := by
    have hc : ContinuousOn (fun x => f x - m) (riemannianClosedBallOf g o r) :=
      (hf.continuousOn.mono (hsub (by linarith : r < ρ))).sub continuousOn_const
    have hi := (hc.integrableOn_compact (hg.closedEBall_isCompact o r) (μ := μ)).mono_set (hAK r)
    simpa only [ProbabilityTheory.cond, Measure.restrict_apply_univ] using hi.to_average
  have hig : Integrable (fun x => Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x)))
      μ[|riemannianBallOf g o (3 * r)] := by
    have hc : ContinuousOn (fun x => Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x)))
        (riemannianClosedBallOf g o (3 * r)) := by
      intro x hx
      have hfx := hf.contMDiffAt ((hopen ρ).mem_nhds (hsub hρ hx))
      exact (Real.continuous_sqrt.continuousAt.comp
        (continuousAt_inner_gradFun g hfx hfx)).continuousWithinAt
    have hi := (hc.integrableOn_compact (hg.closedEBall_isCompact o (3 * r)) (μ := μ)).mono_set
      (hAK (3 * r))
    simpa only [ProbabilityTheory.cond, Measure.restrict_apply_univ] using hi.to_average
  have hp := lintegral_cond_enorm_sub_ball_average_le_gradient g hg hn o hq hr hRic
    (hf.mono (riemannianBallOf_mono g o hρ.le))
  let C := 4 * r * ((2 : ℝ) ^ (Module.finrank ℝ E - 1) *
    Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (2 * r))) *
    (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) (3 * r) /
      hyperbolicRadialVolume q (Module.finrank ℝ E - 1) r)
  have hC : 0 ≤ C := by
    have hnum := hyperbolicRadialVolume_pos (d := Module.finrank ℝ E - 1) hq
      (by linarith : 0 < 3 * r)
    have hden := hyperbolicRadialVolume_pos (d := Module.finrank ℝ E - 1) hq hr
    dsimp only [C]
    positivity
  change (∫⁻ x, ‖f x - m‖ₑ ∂μ[|riemannianBallOf g o r]) ≤ ENNReal.ofReal C *
    ∫⁻ x, ENNReal.ofReal (Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x)))
      ∂μ[|riemannianBallOf g o (3 * r)] at hp
  rw [← ofReal_integral_norm_eq_lintegral_enorm hi,
    ← ofReal_integral_eq_lintegral_ofReal hig (Filter.Eventually.of_forall
      (fun x => Real.sqrt_nonneg (g.inner x (gradFun g f x) (gradFun g f x)))),
    ← ENNReal.ofReal_mul hC] at hp
  have hright := mul_nonneg hC (integral_nonneg (μ := μ[|riemannianBallOf g o (3 * r)]) (fun x =>
    Real.sqrt_nonneg (g.inner x (gradFun g f x) (gradFun g f x))))
  simpa only [Real.norm_eq_abs] using (ENNReal.ofReal_le_ofReal_iff hright).mp hp
end DifferentialGeometry
