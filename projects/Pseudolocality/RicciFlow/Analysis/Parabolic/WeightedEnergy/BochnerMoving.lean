/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.WeightedEnergy.BochnerSpatial
import RicciFlow.Analysis.Integration.Measure.CompactFiniteVolumeVariation
import RicciFlow.Geometry.Operator.HeatBochner
import RicciFlow.Geometry.Operator.Family.WithinNormedRegularity
import RicciFlow.Geometry.Flow.RicciFlow.Interval
import DifferentialGeometry.Geometry.Flow.RicciFlow.Equations.VolumeDensity
import RicciFlow.Analysis.Manifold.ChartJetTimeDerivative

/-! # Moving-volume Bochner energy on Ricci flow -/
noncomputable section
open Bundle Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor.Coordinates RicciFlow.Geometry.Flow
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

/-- Exact compact moving-volume Bochner identity for the actual heat solution. -/
theorem compact_bochner_energy_hasDerivAt
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ}
    (hflow : IsRicciFlowOn g (Icc a b)) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Ioo a b ×ˢ univ))
    (heq : ∀ r ∈ Ioo a b, ∀ x, HasDerivAt (fun s => u s x)
      (laplacian (LeviCivita (g r)) (g r) (u r) x) r)
    (w : M → ℝ)
    (hw : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target
      (w ∘ (extChartAt I α).symm)) (hwc : HasCompactSupport w)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    let hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) :=
      hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
        (fun y => ⟨ht, mem_univ y⟩)
    let F := fun r => normGradSqFun (g r) (u r)
    let H2 := fun x => normSq0S (g t) x 2
      (hessianSec (metricCov (g t)) (metricCov_smooth (g t)) (u t) hs x)
    HasDerivAt (fun r => ∫ x, w x ^ 2 * F r x ∂riemannianVolumeMeasure I M (g r))
      (∫ x, w x ^ 2 * laplacian (LeviCivita (g t)) (g t) (F t) x -
        2 * (w x ^ 2 * H2 x) - metricScalarAt (g t) x * (w x ^ 2 * F t x)
        ∂riemannianVolumeMeasure I M (g t)) t := by
  let μ := riemannianVolumeMeasure I M (g t)
  let F := fun r => normGradSqFun (g r) (u r)
  let dF := fun r x => deriv (fun s => F s x) r
  have hg := hflow.metric_local_extension.contMDiffOn.mono
    (prod_mono_left Ioo_subset_Icc_self)
  have hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry F) (Ioo a b ×ˢ univ) :=
    RicciFlow.Geometry.Operator.contMDiffOn_gradient_energy_of_joint_metric_within_normed
      g hg hu
  have hdFc : ContinuousOn (Function.uncurry dF) (Ioo a b ×ˢ univ) :=
    (ChartedSpace.contMDiffOn_time_derivative isOpen_Ioo 0 (hF.of_le (by simp))).continuousOn
  have hdF (r : ℝ) (hr : r ∈ Ioo a b) (x : M) :
      HasDerivAt (fun s => F s x) (dF r x) r := by
    have h := (hF.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      (show (r, x) ∈ Ioo a b ×ˢ univ from ⟨hr, mem_univ x⟩))).comp r
      (contMDiff_id.prodMk contMDiff_const).contMDiffAt
    exact (h.contDiffAt.differentiableAt (by simp)).hasDerivAt
  have hc := Sobolev.continuous_of_chart_locallyLipschitz hw
  have hwjoint : ContinuousOn (fun z : ℝ × M => w z.2) (Ioo a b ×ˢ univ) :=
    (hc.comp continuous_snd).continuousOn
  have hraw := hasDerivAt_integral_riemannianVolume_compact_of_continuous_derivative
    g isOpen_Ioo hg (fun r x => w x ^ 2 * F r x) (fun r x => w x ^ 2 * dF r x)
    (((hwjoint.pow 2).mul hF.continuousOn).congr (fun _ _ => rfl))
    (((hwjoint.pow 2).mul hdFc).congr (fun _ _ => rfl))
    (fun r hr x => (hdF r hr x).const_mul (w x ^ 2)) hwc
    (fun r hr x hx => by simp only [image_eq_zero_of_notMem_tsupport hx,
      zero_pow (by decide : 2 ≠ 0), zero_mul]) ht
  have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) :=
    hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun y => ⟨ht, mem_univ y⟩)
  let H2 := fun x => normSq0S (g t) x 2
    (hessianSec (metricCov (g t)) (metricCov_smooth (g t)) (u t) hs x)
  convert hraw using 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  have hpde := fun y v z => (hflow.equation t ⟨ht.1.le, ht.2.le⟩ y v z).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)
  have hmetric (v z : TangentSpace I x) :
      HasDerivAt (fun r => (g r).inner x v z)
        (-2 * metricRicciAt (g t) x (vec2 v z)) t := by
    rw [metricRicciAt_apply_eq_ricciTensor]
    exact hpde x v z
  have hboch := heat_norm_gradient_evolution_ricci isOpen_Ioo ht g
    (hu.of_le (by simp)) hs x hmetric (heq t ht)
  change dF t x - laplacian (LeviCivita (g t)) (g t) (F t) x = -2 * H2 x at hboch
  change w x ^ 2 * laplacian (LeviCivita (g t)) (g t) (F t) x -
      2 * (w x ^ 2 * H2 x) - metricScalarAt (g t) x * (w x ^ 2 * F t x) =
      w x ^ 2 * dF t x + (1 / 2) * traceTimeDerivMetric I g t x * (w x ^ 2 * F t x)
  rw [traceTimeDerivMetric_eq_neg_two_scalar_of_ricciFlow g hpde x]
  have he := congrArg (fun z : ℝ => w x ^ 2 * z) hboch
  nlinarith only [he]

/-- The actual Ricci-flow heat equation gives compact Hessian dissipation.
Only the scalar lower bound on the fixed cutoff support is used; the heat
solution and the compact locally Lipschitz cutoff may both be signed. -/
theorem compact_bochner_energy_hasDerivAt_le
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ}
    (hflow : IsRicciFlowOn g (Icc a b)) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Ioo a b ×ˢ univ))
    (heq : ∀ r ∈ Ioo a b, ∀ x, HasDerivAt (fun s => u s x)
      (laplacian (LeviCivita (g r)) (g r) (u r) x) r)
    (w : M → ℝ)
    (hw : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target
      (w ∘ (extChartAt I α).symm)) (hwc : HasCompactSupport w)
    {t S : ℝ} (ht : t ∈ Ioo a b)
    (hscalar : ∀ x ∈ tsupport w, -S ≤ metricScalarAt (g t) x) :
    let hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) :=
      hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
        (fun y => ⟨ht, mem_univ y⟩)
    let H2 := fun x => normSq0S (g t) x 2
      (hessianSec (metricCov (g t)) (metricCov_smooth (g t)) (u t) hs x)
    ∃ D : ℝ, HasDerivAt
      (fun r => ∫ x, w x ^ 2 * normGradSqFun (g r) (u r) x
        ∂riemannianVolumeMeasure I M (g r)) D t ∧
      D + (∫ x, w x ^ 2 * H2 x ∂riemannianVolumeMeasure I M (g t)) ≤
      4 * (∫ x, normGradSqFun (g t) (u t) x *
        (g t).inner x (gradientFun (g t) w x) (gradientFun (g t) w x)
        ∂riemannianVolumeMeasure I M (g t)) +
      S * ∫ x, w x ^ 2 * normGradSqFun (g t) (u t) x
        ∂riemannianVolumeMeasure I M (g t) := by
  let μ := riemannianVolumeMeasure I M (g t)
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g t)
  let F := fun r => normGradSqFun (g r) (u r)
  have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) :=
    hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun y => ⟨ht, mem_univ y⟩)
  let H2 := fun x => normSq0S (g t) x 2
    (hessianSec (metricCov (g t)) (metricCov_smooth (g t)) (u t) hs x)
  have hraw := compact_bochner_energy_hasDerivAt g hflow u hu heq w hw hwc ht
  refine ⟨_, hraw, ?_⟩
  have hsp := compact_bochner_spatial_le (g t) ⟨u t, hs⟩ w hw hwc
  have hc := Sobolev.continuous_of_chart_locallyLipschitz hw
  have hw2c : HasCompactSupport (fun x => w x ^ 2) :=
    hwc.comp_left (g := fun z : ℝ => z ^ 2) (by simp)
  have hFs : Continuous (F t) := (normGradSqFun_contMDiff (g t) hs).continuous
  have hm : Integrable (fun x => w x ^ 2 * F t x) μ :=
    ((hc.pow 2).mul hFs).integrable_of_hasCompactSupport hw2c.mul_right
  have hsc : Continuous (fun x => metricScalarAt (g t) x) := (metricScalar_smooth (g t)).continuous
  have hvi : Integrable (fun x => metricScalarAt (g t) x * (w x ^ 2 * F t x)) μ :=
    (hsc.mul ((hc.pow 2).mul hFs)).integrable_of_hasCompactSupport hw2c.mul_right.mul_left
  have hl : Integrable (fun x => w x ^ 2 * laplacian (LeviCivita (g t)) (g t) (F t) x) μ :=
    hsp.1
  have hh : Integrable (fun x => w x ^ 2 * H2 x) μ := hsp.2.1
  have hdiff : Integrable (fun x => w x ^ 2 * laplacian (LeviCivita (g t)) (g t) (F t) x -
      2 * (w x ^ 2 * H2 x)) μ := hl.sub (hh.const_mul 2)
  have hb : (∫ x, w x ^ 2 * laplacian (LeviCivita (g t)) (g t) (F t) x -
        2 * (w x ^ 2 * H2 x) - metricScalarAt (g t) x * (w x ^ 2 * F t x) ∂μ) ≤
      (∫ x, w x ^ 2 * laplacian (LeviCivita (g t)) (g t) (F t) x -
        2 * (w x ^ 2 * H2 x) + S * (w x ^ 2 * F t x) ∂μ) := by
    apply integral_mono (hdiff.sub hvi)
      (hdiff.add (hm.const_mul S))
    intro x
    dsimp only [Pi.sub_apply, Pi.add_apply]
    by_cases hx : x ∈ tsupport w
    · have hb := mul_le_mul_of_nonneg_right (hscalar x hx)
        (mul_nonneg (sq_nonneg (w x)) (normGradSqFun_nonneg (g t) (u t) x))
      change -S * (w x ^ 2 * F t x) ≤ metricScalarAt (g t) x * (w x ^ 2 * F t x) at hb
      linarith only [hb]
    · simp only [image_eq_zero_of_notMem_tsupport hx, zero_pow (by decide : 2 ≠ 0),
        zero_mul, mul_zero, sub_zero, add_zero, le_refl]
  rw [integral_add hdiff (hm.const_mul S),
    integral_sub hl (hh.const_mul 2), integral_const_mul, integral_const_mul] at hb
  have hsp' := hsp.2.2.2
  change (∫ x, w x ^ 2 * laplacian (LeviCivita (g t)) (g t) (F t) x ∂μ) ≤
    (∫ x, w x ^ 2 * H2 x ∂μ) +
      4 * ∫ x, F t x * (g t).inner x (gradientFun (g t) w x) (gradientFun (g t) w x) ∂μ at hsp'
  change (∫ x, w x ^ 2 * laplacian (LeviCivita (g t)) (g t) (F t) x -
    2 * (w x ^ 2 * H2 x) - metricScalarAt (g t) x * (w x ^ 2 * F t x) ∂μ) +
    (∫ x, w x ^ 2 * H2 x ∂μ) ≤ _
  linarith only [hb, hsp']

end RicciFlow.Analysis.Parabolic
