/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.WeightedEnergy.BochnerMoving
import RicciFlow.Analysis.Parabolic.WeightedEnergy.WeightedCutoffContinuity
import RicciFlow.Geometry.Operator.HeatHessianNormContinuity
import RicciFlow.Analysis.Parabolic.Energy.TimeCutoff

/-! # Time-integrated compact Bochner Hessian energy -/
noncomputable section
open Bundle Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature RicciFlow.Geometry.Flow
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Parabolic
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A common bottom-vanishing time cutoff retains the top-face gradient energy
and integrated actual Hessian energy. The spatial cutoff is compact and locally
Lipschitz. Metric comparisons are local to its support, and all time-integral
finiteness follows from the original geometric and regularity data. -/
theorem compact_bochner_time_cutoff_integral_le
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {a b c d C L S : ℝ} (hflow : IsRicciFlowOn g (Icc a b))
    (hcd : c ≤ d) (hac : a < c) (hdb : d < b)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Ioo a b ×ˢ univ))
    (heq : ∀ r ∈ Ioo a b, ∀ x, HasDerivAt (fun s => u s x)
      (laplacian (LeviCivita (g r)) (g r) (u r) x) r)
    (w : M → ℝ)
    (hw : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target
      (w ∘ (extChartAt I α).symm)) (hwc : HasCompactSupport w)
    (hL : 0 < L)
    (hlower : ∀ r ∈ Icc c d, ∀ x ∈ tsupport w, ∀ v : TangentSpace I x,
      q.inner x v v ≤ C * (g r).inner x v v)
    (hupper : ∀ r ∈ Icc c d, ∀ x ∈ tsupport w, ∀ v : TangentSpace I x,
      (g r).inner x v v ≤ L * q.inner x v v)
    (hscalar : ∀ r ∈ Ioo c d, ∀ x ∈ tsupport w, -S ≤ metricScalarAt (g r) x)
    (η η' : ℝ → ℝ) (hη : ContinuousOn η (Icc c d))
    (hη' : ContinuousOn η' (Icc c d))
    (hdη : ∀ r ∈ Ioo c d, HasDerivAt η (η' r) r) (hbottom : η c = 0) :
    let F := fun r => ∫ x, w x ^ 2 * normGradSqFun (g r) (u r) x
      ∂riemannianVolumeMeasure I M (g r)
    let H2 := fun r => ∫ x, w x ^ 2 * chartHessFrobeniusSq (g r) (u r) x
      ∂riemannianVolumeMeasure I M (g r)
    let Err := fun r => ∫ x, normGradSqFun (g r) (u r) x *
      (g r).inner x (gradientFun (g r) w x) (gradientFun (g r) w x)
      ∂riemannianVolumeMeasure I M (g r)
    η d ^ 2 * F d + (∫ r in c..d, η r ^ 2 * H2 r) ≤
      ∫ r in c..d, η r ^ 2 * (4 * Err r + S * F r) + 2 * η r * η' r * F r := by
  let F := fun r => ∫ x, w x ^ 2 * normGradSqFun (g r) (u r) x
    ∂riemannianVolumeMeasure I M (g r)
  let H2 := fun r => ∫ x, w x ^ 2 * chartHessFrobeniusSq (g r) (u r) x
    ∂riemannianVolumeMeasure I M (g r)
  let Err := fun r => ∫ x, normGradSqFun (g r) (u r) x *
    (g r).inner x (gradientFun (g r) w x) (gradientFun (g r) w x)
    ∂riemannianVolumeMeasure I M (g r)
  have hsub : Icc c d ⊆ Ioo a b := fun r hr => ⟨hac.trans_le hr.1, hr.2.trans_lt hdb⟩
  have hg := hflow.metric_local_extension.contMDiffOn.mono
    (prod_mono_left Ioo_subset_Icc_self)
  have hclosed := hflow.metric_local_extension.mono (hsub.trans Ioo_subset_Icc_self)
  have hgrad :=
    (RicciFlow.Geometry.Operator.contMDiffOn_gradient_energy_of_joint_metric_within_normed
      g hg hu).continuousOn.mono (prod_mono_left hsub)
  have hhess := (RicciFlow.Geometry.Operator.continuousOn_heat_hessianFrobeniusSq
    g hflow u hu heq).mono (prod_mono_left hsub)
  have hc := Sobolev.continuous_of_chart_locallyLipschitz hw
  have hwjoint : ContinuousOn (fun p : ℝ × M => w p.2 ^ 2) (Icc c d ×ˢ univ) :=
    ((hc.comp continuous_snd).pow 2).continuousOn
  have hF : ContinuousOn F (Icc c d) :=
    Integration.Measure.continuousOn_integral_moving_volume_compact hclosed q
      (τ := id) continuousOn_id (fun _ h => h)
      (F := fun r x => w x ^ 2 * normGradSqFun (g r) (u r) x)
      ((hwjoint.mul hgrad).congr (fun _ _ => rfl)) hwc (fun r hr x hx => by
        simp only [image_eq_zero_of_notMem_tsupport hx, zero_pow (by decide : 2 ≠ 0), zero_mul])
  have hH : ContinuousOn H2 (Icc c d) :=
    Integration.Measure.continuousOn_integral_moving_volume_compact hclosed q
      (τ := id) continuousOn_id (fun _ h => h)
      (F := fun r x => w x ^ 2 * chartHessFrobeniusSq (g r) (u r) x)
      ((hwjoint.mul hhess).congr (fun _ _ => rfl)) hwc (fun r hr x hx => by
        simp only [image_eq_zero_of_notMem_tsupport hx, zero_pow (by decide : 2 ≠ 0), zero_mul])
  have hErr : ContinuousOn Err (Icc c d) :=
    continuousOn_compact_weighted_cutoff_energy q g hclosed hL hw hwc
      (fun r => normGradSqFun (g r) (u r)) hgrad hlower hupper
  have hstep (r : ℝ) (hr : r ∈ Ioo c d) :
      ∃ D : ℝ, HasDerivAt F D r ∧ D + H2 r ≤ 4 * Err r + S * F r := by
    have hri := hsub (Ioo_subset_Icc_self hr)
    obtain ⟨D, hd, hb⟩ := compact_bochner_energy_hasDerivAt_le
      g hflow u hu heq w hw hwc hri (hscalar r hr)
    refine ⟨D, hd, ?_⟩
    have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u r) :=
      hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun y => ⟨hri, mem_univ y⟩)
    have hh : (∫ x, w x ^ 2 * normSq0S (g r) x 2
        (hessianSec (metricCov (g r)) (metricCov_smooth (g r)) (u r) hs x)
        ∂riemannianVolumeMeasure I M (g r)) = H2 r := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      exact congrArg (fun z : ℝ => w x ^ 2 * z) (hessSec_normSq (g r) hs x)
    change D + (∫ x, w x ^ 2 * normSq0S (g r) x 2
      (hessianSec (metricCov (g r)) (metricCov_smooth (g r)) (u r) hs x)
      ∂riemannianVolumeMeasure I M (g r)) ≤ 4 * Err r + S * F r at hb
    rwa [hh] at hb
  exact energy_time_cutoff_integral_le (D := deriv F) hcd hF hη hη'
    (fun r hr => by obtain ⟨D, hd, _⟩ := hstep r hr; exact hd.differentiableAt.hasDerivAt)
    hdη hH.integrableOn_Icc ((hErr.const_mul 4).add (hF.const_mul S)).integrableOn_Icc
    (fun r hr => by obtain ⟨D, hd, hb⟩ := hstep r hr; rwa [hd.deriv]) hbottom

end RicciFlow.Analysis.Parabolic
