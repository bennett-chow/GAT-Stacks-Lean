/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.WeightedEnergy.BochnerTimeCutoff
import RicciFlow.Analysis.Parabolic.WeightedEnergy.CompactCutoffCost
import RicciFlow.Analysis.Parabolic.Energy.CutoffCost
import RicciFlow.Analysis.Integration.Measure.MovingCompactSetIntegral
import RicciFlow.Analysis.Parabolic.WeightedEnergy.WeightedCutoffContinuity
import RicciFlow.Geometry.Operator.HeatHessianNormContinuity
import RicciFlow.Analysis.Parabolic.Energy.TimeCutoff

/-! # Quantitative local Bochner Hessian energy -/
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

/-- The actual compact Hessian energy has explicit spatial and temporal cutoff
cost, using only the local gradient-square mass and scalar lower bound. -/
theorem compact_bochner_local_energy_le
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {a b c d C L S B D : ℝ} (hflow : IsRicciFlowOn g (Icc a b))
    (hcd : c ≤ d) (hac : a < c) (hdb : d < b)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Ioo a b ×ˢ univ))
    (heq : ∀ r ∈ Ioo a b, ∀ x, HasDerivAt (fun s => u s x)
      (laplacian (LeviCivita (g r)) (g r) (u r) x) r)
    (w : M → ℝ)
    (hw : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target
      (w ∘ (extChartAt I α).symm)) (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1)
    {K : Set M} (hK : IsCompact K) (hwK : tsupport w ⊆ K)
    (hL : 0 < L) (hS : 0 ≤ S) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hgradBound : ∀ r ∈ Icc c d, ∀ x ∈ tsupport w,
      (g r).inner x (gradientFun (g r) w x) (gradientFun (g r) w x) ≤ B)
    (hlower : ∀ r ∈ Icc c d, ∀ x ∈ tsupport w, ∀ v : TangentSpace I x,
      q.inner x v v ≤ C * (g r).inner x v v)
    (hupper : ∀ r ∈ Icc c d, ∀ x ∈ tsupport w, ∀ v : TangentSpace I x,
      (g r).inner x v v ≤ L * q.inner x v v)
    (hscalar : ∀ r ∈ Ioo c d, ∀ x ∈ tsupport w, -S ≤ metricScalarAt (g r) x)
    (η η' : ℝ → ℝ) (hη : ContinuousOn η (Icc c d))
    (hη' : ContinuousOn η' (Icc c d))
    (hdη : ∀ r ∈ Ioo c d, HasDerivAt η (η' r) r) (hbottom : η c = 0)
    (hη01 : ∀ r ∈ Icc c d, η r ∈ Icc 0 1)
    (hderiv : ∀ r ∈ Icc c d, η' r ≤ D) :
    let F := fun r => ∫ x, w x ^ 2 * normGradSqFun (g r) (u r) x
      ∂riemannianVolumeMeasure I M (g r)
    let H2 := fun r => ∫ x, w x ^ 2 * chartHessFrobeniusSq (g r) (u r) x
      ∂riemannianVolumeMeasure I M (g r)
    η d ^ 2 * F d + (∫ r in c..d, η r ^ 2 * H2 r) ≤
      (4 * B + S + 2 * D) * (∫ r in c..d, ∫ x in K, normGradSqFun (g r) (u r) x
        ∂riemannianVolumeMeasure I M (g r)) := by
  have hwc : HasCompactSupport w := hK.of_isClosed_subset (isClosed_tsupport w) hwK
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
  have hc := Sobolev.continuous_of_chart_locallyLipschitz hw
  have hwjoint : ContinuousOn (fun p : ℝ × M => w p.2 ^ 2) (Icc c d ×ˢ univ) :=
    ((hc.comp continuous_snd).pow 2).continuousOn
  have hF : ContinuousOn F (Icc c d) :=
    Integration.Measure.continuousOn_integral_moving_volume_compact hclosed q
      (τ := id) continuousOn_id (fun _ h => h)
      (F := fun r x => w x ^ 2 * normGradSqFun (g r) (u r) x)
      ((hwjoint.mul hgrad).congr (fun _ _ => rfl)) hwc (fun r hr x hx => by
        simp only [image_eq_zero_of_notMem_tsupport hx, zero_pow (by decide : 2 ≠ 0), zero_mul])
  have hErr : ContinuousOn Err (Icc c d) :=
    continuousOn_compact_weighted_cutoff_energy q g hclosed hL hw hwc
      (fun r => normGradSqFun (g r) (u r)) hgrad hlower hupper
  let Mass := fun r => ∫ x in K, normGradSqFun (g r) (u r) x
    ∂riemannianVolumeMeasure I M (g r)
  have hMass : ContinuousOn Mass (Icc c d) :=
    Integration.Measure.continuousOn_setIntegral_moving_volume_compact hclosed isCompact_Icc q hK
      (hgrad.mono (prod_mono_right (subset_univ _)))
  have hcost (r : ℝ) (hr : r ∈ Icc c d) : F r ≤ Mass r ∧ Err r ≤ B * Mass r := by
    have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u r) :=
      hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
        (fun y => ⟨hsub hr, mem_univ y⟩)
    have h := compact_cutoff_cost_le (g r) hK hB hw hw0 hw1 hwK
      (Real.continuous_sqrt.comp (normGradSqFun_contMDiff (g r) hs).continuous) (hgradBound r hr)
    simpa only [Function.comp_apply, Real.sq_sqrt (normGradSqFun_nonneg (g r) (u r) _)] using h.2.2
  have hF0 (r : ℝ) : 0 ≤ F r := integral_nonneg fun x =>
    mul_nonneg (sq_nonneg _) (normGradSqFun_nonneg (g r) (u r) x)
  have hErr0 (r : ℝ) : 0 ≤ Err r := integral_nonneg fun x =>
    mul_nonneg (normGradSqFun_nonneg (g r) (u r) x) (metric_inner_self_nonneg (g r) x _)
  have he := compact_bochner_time_cutoff_integral_le q g hflow hcd hac hdb
    u hu heq w hw hwc hL hlower hupper hscalar η η' hη hη' hdη hbottom
  have hbound := energy_time_cutoff_cost_le
    (F := F) (R := fun r => 2 * Err r + S / 2 * F r) (H := Mass)
    (B := 2 * B + S / 2) (D := D) (χ := η) (χ' := η')
    (c := d) ⟨hcd, le_rfl⟩ (by positivity) hD hF
    ((hErr.const_mul 2).add (hF.const_mul (S / 2))) hMass hη hη'
    (fun r _ => hF0 r) (fun r _ => add_nonneg
      (mul_nonneg (by norm_num) (hErr0 r))
      (mul_nonneg (div_nonneg hS (by norm_num)) (hF0 r)))
    (fun r _ => integral_nonneg fun x => normGradSqFun_nonneg (g r) (u r) x)
    (fun r hr => (hcost r hr).1) (fun r hr => ?_) hη01 hderiv
  · have hid : (fun r => η r ^ 2 * (2 * (2 * Err r + S / 2 * F r)) +
        2 * η r * η' r * F r) =
        (fun r => η r ^ 2 * (4 * Err r + S * F r) + 2 * η r * η' r * F r) := by
      funext r
      ring
    rw [hid] at hbound
    have heqCost : 2 * (2 * B + S / 2 + D) = 4 * B + S + 2 * D := by ring
    rw [heqCost] at hbound
    exact he.trans hbound
  · have h1 := (hcost r hr).1
    have h2 := (hcost r hr).2
    have h3 := mul_le_mul_of_nonneg_left h1 (div_nonneg hS (by norm_num : (0 : ℝ) ≤ 2))
    nlinarith only [h2, h3]

end RicciFlow.Analysis.Parabolic
