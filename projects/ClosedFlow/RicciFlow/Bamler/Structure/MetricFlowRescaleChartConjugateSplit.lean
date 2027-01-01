/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.MetricFlowRescaleChartHeatProof
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling
import RicciFlow.Bamler.Structure.LimitRowSlabLimitOnWindowSpatialModulusSplit

/-! # (c4-i) `ConjugateHeatParabolicScaleStatement` and the conjugate field (c4) (J378)

Bamler II, arXiv:2008.09298v2, Lemma 3.4 (parabolic rescaling) and Definition 9.11 (5) (regular
charts); used in Bamler III, arXiv:2009.03243v2, the reduction to `T_∞ > 1` (l.4471–4480).

J366 (`MetricFlowRescaleChartHeatProof.lean`) closed (c4) over (c4-i) and the proved (c4-ii)
`scaleMetricVolumeDensity`. This file proves (c4-i), `conjugateHeatParabolicScale`: under
`g ↦ κ⁻¹ g_{κ ·}` the Laplacian scales by `κ` (J366's
`laplacianAt_leviCivitaFamily_scaleMetric_comp_mul`), the trace term `tr_g ∂_t g` scales by `κ`
(`traceTimeDerivMetric_scaleMetric_comp_mul`: the chart Gram matrix of `κ⁻¹ g` is `κ⁻¹`
times that of `g`, its inverse `κ` times, and `deriv (s ↦ κ⁻¹ G(κ s)) = G'(κ ·)`), and the
time derivative scales by `κ` (chain rule); the constant `A` passes through by
`laplacian_const_smul`.

Hence (c4) `metricFlowRescaleChartConjugate` and (b2-i) `metricFlowRescaleChart` are proved, and
`noncollapsedSpacetimeStarCoverFinite_of_rescaleExists` gives (F) over Assumption 15.6 at `Δ = 4`
(`CanonicalSplittingRegularityFourStatement`) and (R1) only, with the proved (W)
`limitRowSlabLimitOnStarCover`.

No route through hstar (`NashRowStarCoverStatement'`), `NashTransferCoreStatement'`,
`NashRowOriginalRadius*`, `Lem_tdrrm`(g), SC / FX inputs or `Box*Closure` lemmas.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic (IsHeatOn)
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open Bamler Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal

namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

/-! ## (c4-i): classical conjugate heat solutions under parabolic rescaling -/

section ConjugateScale

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]

/-- **Trace of the time derivative of a parabolically rescaled family**: for `κ > 0`,
`tr_{κ⁻¹ g_{κ t}} ∂_t (κ⁻¹ g_{κ t}) = κ tr_{g} (∂_t g)` at time `κ t`. -/
theorem traceTimeDerivMetric_scaleMetric_comp_mul (g : ℝ → SmoothRiemannianMetric IM M)
    {κ : ℝ} (hκ : 0 < κ) (t : ℝ) (x : M) :
    traceTimeDerivMetric IM (fun τ => scaleMetric κ⁻¹ (inv_pos.mpr hκ) (g (κ * τ))) t x =
      κ * traceTimeDerivMetric IM g (κ * t) x := by
  set G : ℝ → Matrix (Fin (Module.finrank ℝ EM)) (Fin (Module.finrank ℝ EM)) ℝ := fun s =>
    DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := IM) (g s) x x with hG
  have hgram : ∀ s, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := IM)
      (scaleMetric κ⁻¹ (inv_pos.mpr hκ) (g (κ * s))) x x = κ⁻¹ • G (κ * s) := fun s =>
    chartGram_scale (I := IM) κ⁻¹ (inv_pos.mpr hκ) (g (κ * s)) x x
  have hinv : (κ⁻¹ • G (κ * t))⁻¹ = κ • (G (κ * t))⁻¹ := by
    by_cases hA : IsUnit (G (κ * t)).det
    · let : Invertible κ⁻¹ := invertibleOfNonzero (inv_ne_zero hκ.ne')
      rw [Matrix.inv_smul _ _ hA, invOf_eq_inv, inv_inv]
    · have hscaled : ¬IsUnit (κ⁻¹ • G (κ * t)).det := by
        simpa [Matrix.det_smul, isUnit_iff_ne_zero, hκ.ne'] using hA
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hscaled,
        Matrix.nonsing_inv_apply_not_isUnit _ hA, smul_zero]
  have hder : (Matrix.of fun i j => deriv (fun s =>
      DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := IM)
        (scaleMetric κ⁻¹ (inv_pos.mpr hκ) (g (κ * s))) x x i j) t) =
      Matrix.of fun i j => deriv (fun s => G s i j) (κ * t) := by
    ext i j
    simp only [Matrix.of_apply, hgram, Matrix.smul_apply, smul_eq_mul]
    rw [deriv_const_mul_field, deriv_comp_mul_left (f := fun s => G s i j), smul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul]
  rw [traceTimeDerivMetric_eq, traceTimeDerivMetric_eq, hgram, hinv, hder, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul]

/-- **(c4-i) in general form**: if `w` solves the conjugate heat equation of `g` on `[κ a, κ b]`,
then `(τ, y) ↦ A w(κ τ, y)` solves that of `τ ↦ κ⁻¹ g_{κ τ}` on `[a, b]`. -/
theorem isConjugateHeatOn_scaleMetric_comp_mul {g : ℝ → SmoothRiemannianMetric IM M}
    {w : ℝ → M → ℝ} {a b κ : ℝ} (A : ℝ) (hκ : 0 < κ)
    (h : IsConjugateHeatOn g (κ * a) (κ * b) w) :
    IsConjugateHeatOn (fun τ => scaleMetric κ⁻¹ (inv_pos.mpr hκ) (g (κ * τ))) a b
      (fun τ y => A * w (κ * τ) y) := by
  have hT : ContMDiff (𝓘(ℝ, ℝ).prod IM) (𝓘(ℝ, ℝ).prod IM) ∞
      (fun z : ℝ × M => (κ * z.1, z.2)) :=
    ((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have hA : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun r : ℝ => A * r) :=
    (contDiff_const.mul contDiff_id).contMDiff
  have hIoo : ∀ t ∈ Ioo a b, κ * t ∈ Ioo (κ * a) (κ * b) := fun t ht =>
    ⟨mul_lt_mul_of_pos_left ht.1 hκ, mul_lt_mul_of_pos_left ht.2 hκ⟩
  have hIcc : ∀ t ∈ Icc a b, κ * t ∈ Icc (κ * a) (κ * b) := fun t ht =>
    ⟨mul_le_mul_of_nonneg_left ht.1 hκ.le, mul_le_mul_of_nonneg_left ht.2 hκ.le⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hA.comp_contMDiffOn
      (h.jointSmooth.comp hT.contMDiffOn fun z hz => ⟨hIoo z.1 hz.1, trivial⟩)
  · exact continuousOn_const.mul
      (h.jointCont.comp hT.continuous.continuousOn fun z hz => ⟨hIcc z.1 hz.1, trivial⟩)
  · intro t ht
    exact hA.comp (h.sliceSmooth (κ * t) (hIcc t ht))
  · intro t ht x
    have ht' : t ∈ Ioo a b := ht
    have hs := h.sliceSmooth (κ * t) (hIcc t (Ioo_subset_Icc_self ht'))
    have hlin : HasDerivAt (fun s : ℝ => κ * s) κ t := by
      simpa using (hasDerivAt_id t).const_mul κ
    have h1 := ((h.equation (κ * t) (hIoo t ht') x).comp t hlin).const_mul A
    have hs' : ContMDiff IM 𝓘(ℝ, ℝ) ∞ (fun y => A * w (κ * t) y) := hA.comp hs
    have hlap := laplacianAt_leviCivitaFamily_scaleMetric_comp_mul g hκ t hs' x
    have hsm : laplacianAt (leviCivitaFamily g) (κ * t) (fun y => A * w (κ * t) y) x =
        A * sliceLaplacian g (κ * t) (w (κ * t)) x :=
      laplacian_const_smul _ _ A (fun y => hs.mdifferentiableAt (by simp))
        (gradientFun_mdiffAt (g (κ * t)) hs x)
    have htr := traceTimeDerivMetric_scaleMetric_comp_mul g hκ t x
    refine h1.congr_deriv ?_
    change _ = -laplacianAt (leviCivitaFamily fun τ => scaleMetric κ⁻¹ (inv_pos.mpr hκ)
      (g (κ * τ))) t (fun y => A * w (κ * t) y) x - _ * _ * _
    rw [hlap, hsm, htr]
    ring

end ConjugateScale

/-- **Child (c4-i) proved.** -/
theorem conjugateHeatParabolicScale : ConjugateHeatParabolicScaleStatement :=
  fun _ _ _ _ _ _ _ g _ _ _ _ A hκ h => isConjugateHeatOn_scaleMetric_comp_mul (g := g) A hκ h

/-- **Child (c4) of (b2-i) proved**: the conjugate heat field (5) of the scaled chart. -/
theorem metricFlowRescaleChartConjugate : MetricFlowRescaleChartConjugateStatement :=
  metricFlowRescaleChartConjugate_of_children conjugateHeatParabolicScale scaleMetricVolumeDensity

/-- **(b2-i) `MetricFlowRescaleChartStatement` proved.** -/
theorem metricFlowRescaleChart : MetricFlowRescaleChartStatement :=
  metricFlowRescaleChart_of_children ricciFlowParabolicRescale metricFlowRescaleChartHeat
    metricFlowRescaleChartConjugate

/-- **(F) over Assumption 15.6 at `Δ = 4` and (R1)** ((b2-i) and (W) proved). -/
theorem noncollapsedSpacetimeStarCoverFinite_of_rescaleExists
    (hcsr : CanonicalSplittingRegularityFourStatement)
    (hR1 : ∀ (n : ℕ) [NeZero n], NoncollapsedRFLimitRescaleExistsStatement n) :
    NoncollapsedSpacetimeStarCoverFiniteStatement :=
  noncollapsedSpacetimeStarCoverFinite_of_conjugateHeatScale hcsr limitRowSlabLimitOnStarCover hR1
    conjugateHeatParabolicScale

end RicciFlow.Bamler.Structure
