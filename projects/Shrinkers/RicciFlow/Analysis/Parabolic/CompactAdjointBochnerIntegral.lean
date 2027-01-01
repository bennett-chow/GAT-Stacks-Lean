/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.CompactAdjointBochner
import RicciFlow.Analysis.Integration.Measure.RiemannianSpacetimeCompactTests
import RicciFlow.Geometry.Operator.Hessian.NormContinuity
import RicciFlow.Geometry.Operator.Gradient.PairingRegularity
import RicciFlow.Geometry.Operator.HeatBochner
import RicciFlow.Geometry.Operator.IntrinsicHessian

/-! # Integrated compact-cutoff gradient-energy balances on Ricci flow -/

set_option autoImplicit false
noncomputable section
open Bundle Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] in
private theorem metric_tensor_continuous
    (g : ℝ → SmoothRiemannianMetric I M) (U : Set ℝ)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (U ×ˢ univ)) :
    tensor0SFamilyContinuousOnSet 2 U (fun t x => metricTensorField (g t) x) := by
  have hcoeff := chartGramMatrix_joint_contMDiffOn g U hg
  apply metricTensorCont_of_chartGram (I := I) (M := M) (K := U) g
  intro x i j
  have hincl : ContinuousOn
      (fun p : {t : ℝ // t ∈ U} × M => ((p.1 : ℝ), p.2))
      {p : {t : ℝ // t ∈ U} × M | p.2 ∈
        (trivializationAt E (TangentSpace I) x).baseSet} :=
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousOn
  have hgram : ContinuousOn
      (fun p : ℝ × M => chartGramMatrix (g p.1) x p.2 i j)
      (U ×ˢ (trivializationAt E (TangentSpace I) x).baseSet) :=
    (hcoeff x i j).continuousOn
  have hh := hgram.comp hincl (fun p hp => ⟨p.1.2, hp⟩)
  exact hh

/-- Compactly supported Bochner dissipation and both boundary errors are
spacetime integrable and satisfy the exact endpoint balance. The ambient
manifold and adjoint solution may be noncompact. No global energy or Hessian
integrability assumption is used. -/
theorem adjoint_heat_cutoff_gradient_energy_balance
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {U : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (U ×ˢ univ))
    (k u : ℝ → M → ℝ)
    (hk : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry k) (U ×ˢ univ))
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (U ×ˢ univ))
    (hheat : ∀ t ∈ U, ∀ y : M, HasDerivAt (fun r => k r y)
      (-laplacian (LeviCivita (g t)) (g t) (k t) y -
        (1 / 2) * traceTimeDerivMetric I g t y * k t y) t)
    (hforward : ∀ t ∈ U, ∀ y : M, HasDerivAt (fun r => u r y)
      (laplacian (LeviCivita (g t)) (g t) (u t) y) t)
    (hgdot : ∀ t ∈ U, ∀ (x : M) (X Y : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x X Y) (-2 * metricRicciAt (g t) x (vec2 X Y)) t)
    {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hχc : HasCompactSupport χ)
    {a b : ℝ} (hab : a ≤ b) (hKU : Icc a b ⊆ U) :
    let μ := riemannianSpacetimeMeasure q g a b
    let H := fun p : ℝ × M => χ p.2 *
      normSq0S (g p.1) p.2 2 (hessTensorAt (g p.1) (u p.1) p.2) * k p.1 p.2
    let R := fun p : ℝ × M =>
      (-normGradSqFun (g p.1) (u p.1) p.2 *
          laplacian (LeviCivita (g p.1)) (g p.1) χ p.2 -
        2 * (g p.1).inner p.2 (gradientFun (g p.1) χ p.2)
          (gradientFun (g p.1) (normGradSqFun (g p.1) (u p.1)) p.2)) * k p.1 p.2
    Integrable H μ ∧ Integrable R μ ∧
      (∫ x, χ x * normGradSqFun (g b) (u b) x * k b x ∂riemannianMeasureFamily g b) +
        2 * ∫ p, H p ∂μ =
      (∫ x, χ x * normGradSqFun (g a) (u a) x * k a x ∂riemannianMeasureFamily g a) +
        ∫ p, R p ∂μ := by
  intro μ H R
  have hcoeff := chartGramMatrix_joint_contMDiffOn g U hg
  have hG := gradSq_joint g hU hcoeff u hu
  have hgm := metric_tensor_continuous g U hg
  have hH := hessTensorAt_normSq_family_continuousOn g hU.uniqueDiffOn hg hgm u hu
  have hχt : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M => χ p.2) (U ×ˢ univ) := (hχ.comp contMDiff_snd).contMDiffOn
  have hΔ := RicciFlow.Geometry.Operator.contMDiffOn_laplacian_of_joint_metric_within_normed
    g hg (u := fun _ => χ) hχt
  have hpair := gradient_pairing_contMDiffOn_family g hg (fun _ => χ)
    (fun t => normGradSqFun (g t) (u t)) hχt hG
  have hHc : ContinuousOn H (U ×ˢ univ) := (hχt.continuousOn.mul hH).mul hk.continuousOn
  have hRc : ContinuousOn R (U ×ˢ univ) :=
    (((hG.continuousOn.neg.mul hΔ.continuousOn).sub
      (continuousOn_const.mul hpair.continuousOn)).mul hk.continuousOn)
  have hHzero : ∀ t ∈ U, ∀ x ∉ tsupport χ, H (t, x) = 0 := by
    intro t _ x hx
    simp only [H, image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have hRzero : ∀ t ∈ U, ∀ x ∉ tsupport χ, R (t, x) = 0 := by
    intro t _ x hx
    have hh := laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita (g t))
      (g t) (notMem_tsupport_iff_eventuallyEq.mp hx)
    simp only [R, hh.1, hh.2, map_zero, zero_apply, mul_zero, sub_self, zero_mul]
  have hHi : Integrable H μ := integrable_riemannianSpacetimeMeasure_of_compact_support
    q g hU hg hKU (hHc.mono (Set.prod_mono hKU Subset.rfl)) hχc
      (fun t ht => hHzero t (hKU ht))
  have hRi : Integrable R μ := integrable_riemannianSpacetimeMeasure_of_compact_support
    q g hU hg hKU (hRc.mono (Set.prod_mono hKU Subset.rfl)) hχc
      (fun t ht => hRzero t (hKU ht))
  refine ⟨hHi, hRi, ?_⟩
  have hF := integral_riemannianSpacetimeMeasure_eq_sub_of_hasDerivAt q g hU hg hab hKU
    (F := fun p => -2 * H p + R p)
    (((continuousOn_const.mul hHc).add hRc).mono (Set.prod_mono hKU Subset.rfl)) hχc
    (fun t ht x hx => by rw [hHzero t (hKU ht) x hx, hRzero t (hKU ht) x hx]; ring)
    (A := fun t => ∫ x, χ x * normGradSqFun (g t) (u t) x * k t x
      ∂riemannianMeasureFamily g t) (by
      intro t ht
      apply (adjoint_heat_cutoff_gradient_energy_hasDerivAt hU (hKU ht) g hcoeff k u
        hk hu (hheat t (hKU ht)) (hforward t (hKU ht)) (hgdot t (hKU ht)) hχ hχc).congr_deriv
      apply integral_congr_ae
      filter_upwards with x
      dsimp only [H, R]
      ring)
  change (∫ p, -2 * H p + R p ∂μ) = _ at hF
  rw [integral_add (hHi.const_mul (-2)) hRi, integral_const_mul] at hF
  linarith only [hF]
end DifferentialGeometry.Analysis.Parabolic
