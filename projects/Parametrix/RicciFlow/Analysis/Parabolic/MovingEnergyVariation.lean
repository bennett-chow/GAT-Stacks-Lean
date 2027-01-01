/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.TimeSpatialDerivative
import RicciFlow.Geometry.Operator.Gradient.MetricTimeVariation
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Green.Identities
import DifferentialGeometry.Analysis.Integration.Measure.Family.LocalVariation
import DifferentialGeometry.Geometry.Metric.Family.Regularity.DifferentialOperator
import DifferentialGeometry.Geometry.Operator.GradientPairingRegularity
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification

/-! # Actual energy variation for a general smoothly moving closed manifold -/

set_option autoImplicit false
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
namespace RicciFlow.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The genuine volume rate of a moving metric. -/
def metricVolumeRate (g : ℝ → SmoothRiemannianMetric I M) (t : ℝ) (x : M) : ℝ :=
  (1 / 2) * traceTimeDerivMetric (I := I) g t x

/-- The genuine metric and volume contribution to squared-gradient variation. -/
def dirichletMetricError (g : ℝ → SmoothRiemannianMetric I M)
    (u : ℝ → M → ℝ) (t : ℝ) (x : M) : ℝ :=
  metricVolumeRate g t x * normGradSqFun (g t) (u t) x -
    deriv (fun s => (g s).inner x) t (gradientFun (g t) (u t) x)
      (gradientFun (g t) (u t) x)

omit [CompactSpace M] in
private theorem continuous_gradient_pair (g : SmoothRiemannianMetric I M)
    {f h : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) :
    Continuous (fun x => g.inner x (gradientFun g f x) (gradientFun g h x)) := by
  have hp := contMDiffOn_inner_gradient_prod_of_isOpen (IP := 𝓘(ℝ, ℝ))
    (f := fun _ : ℝ => f) (h := fun _ : ℝ => h) g isOpen_univ
    (hf.comp contMDiff_snd).contMDiffOn (hh.comp contMDiff_snd).contMDiffOn
  exact ((contMDiffOn_univ.mp hp).comp
    (contMDiff_const (c := (0 : ℝ)) |>.prodMk contMDiff_id)).continuous

variable {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
  (hg : MetricFamilySmoothOn D g)
  {u : ℝ → M → ℝ} {ut : M → ℝ} {t : ℝ} (ht : t ∈ D.regular)
  (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
    (Function.uncurry u) (D.regular ×ˢ univ))
  (hut : ContMDiff I 𝓘(ℝ, ℝ) ∞ ut)
  (htime : ∀ x, HasDerivAt (fun s => u s x) (ut x) t)

include hg ht hu hut htime

omit [CompactSpace M] in
/-- The actual scalar metric error is continuous, hence integrable on the
closed manifold. Its definition uses the actual metric derivative. -/
theorem continuous_dirichletMetricError : Continuous (dirichletMetricError g u t) := by
  have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) :=
    hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun x => ⟨ht, mem_univ x⟩)
  have hgram := chartGramMatrix_joint_contMDiffOn g D.regular
    (fun p hp => (hg.metricCLMSmoothAt (D.regular_isOpen.mem_nhds hp.1)).contMDiffWithinAt)
  have hgrad := gradSq_joint (I := I) g D.regular_isOpen hgram u hu
  have hd := (RicciFlow.Geometry.Manifold.contMDiffOn_time_deriv
    (u := fun s x => (g s).inner x (gradientFun (g s) (u s) x)
      (gradientFun (g s) (u s) x)) D.regular_isOpen hgrad).comp_contMDiff
      (contMDiff_const.prodMk contMDiff_id)
      (fun x => ⟨ht, mem_univ x⟩)
  have hpair := continuous_gradient_pair (g t) hut hs
  have htrace := (continuousOn_traceTimeDerivMetric_of_chartGram_contMDiffOn
    D.regular_isOpen hgram).comp (continuous_const.prodMk continuous_id).continuousOn
      (s := univ) (fun x _ => ⟨ht, mem_univ x⟩)
  have htr : Continuous (metricVolumeRate g t) :=
    continuous_const.mul (continuousOn_univ.mp htrace)
  have hc := (htr.mul (normGradSqFun_continuous (g t) hs)).add
    (hd.continuous.sub (hpair.const_mul 2))
  apply hc.congr
  intro x
  have hv := RicciFlow.Geometry.Operator.hasDerivAt_gradient_energy_of_metric_variation
    g u ut (deriv (fun s => (g s).inner x) t) (hg.hasDerivAt_inner ht x)
    (RicciFlow.Geometry.Manifold.hasDerivAt_spatial_differential
      D.regular_isOpen ht hu hut htime x)
  change _ + (deriv (fun s => (g s).inner x (gradientFun (g s) (u s) x)
    (gradientFun (g s) (u s) x)) t - 2 * _) = _
  rw [hv.deriv]
  change _ = metricVolumeRate g t x * normGradSqFun (g t) (u t) x - _
  dsimp only [Pi.mul_apply]
  ring

/-- Exact Dirichlet variation: the Laplacian term plus the actual moving
metric error. This holds for an arbitrary smooth metric family. -/
theorem hasDerivAt_integral_gradient_energy :
    HasDerivAt (fun s => ∫ x, normGradSqFun (g s) (u s) x
      ∂riemannianVolumeMeasure (I := I) (M := M) (g s))
      (-2 * (∫ x, ut x * laplacian (LeviCivita (g t)) (g t) (u t) x
        ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) +
        ∫ x, dirichletMetricError g u t x ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) t := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) (g t)
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g t)
  have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) :=
    hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun x => ⟨ht, mem_univ x⟩)
  have hgram := chartGramMatrix_joint_contMDiffOn g D.regular
    (fun p hp => (hg.metricCLMSmoothAt (D.regular_isOpen.mem_nhds hp.1)).contMDiffWithinAt)
  have hgrad := gradSq_joint (I := I) g D.regular_isOpen hgram u hu
  have hf := first_var_joint
    (f := fun s x => (g s).inner x (gradientFun (g s) (u s) x)
      (gradientFun (g s) (u s) x)) D.regular_isOpen ht hgram hgrad
  change HasDerivAt (fun s => ∫ x, normGradSqFun (g s) (u s) x
    ∂riemannianVolumeMeasure (I := I) (M := M) (g s)) _ t at hf
  refine hf.congr_deriv ?_
  have hi := (continuous_dirichletMetricError hg ht hu hut htime).integrable_of_hasCompactSupport
    (μ := μ)
    (HasCompactSupport.of_compactSpace _)
  have hp := (continuous_gradient_pair (g t) hut hs).integrable_of_hasCompactSupport
    (μ := μ) (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ x, 2 * (g t).inner x (gradientFun (g t) ut x)
        (gradientFun (g t) (u t) x) + dirichletMetricError g u t x ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with x
      have hv := RicciFlow.Geometry.Operator.hasDerivAt_gradient_energy_of_metric_variation
        g u ut (deriv (fun s => (g s).inner x) t) (hg.hasDerivAt_inner ht x)
        (RicciFlow.Geometry.Manifold.hasDerivAt_spatial_differential
          D.regular_isOpen ht hu hut htime x)
      rw [hv.deriv]
      unfold dirichletMetricError metricVolumeRate
      change _ = _ + ((1 / 2) * _ * (g t).inner x (gradientFun (g t) (u t) x)
        (gradientFun (g t) (u t) x) - _)
      ring
    _ = 2 * (∫ x, (g t).inner x (gradientFun (g t) ut x)
        (gradientFun (g t) (u t) x) ∂μ) + ∫ x, dirichletMetricError g u t x ∂μ := by
      rw [integral_add (hp.const_mul 2) hi, integral_const_mul]
    _ = _ := by
      have hgreen := green_first_integral_inner_grad_eq_neg_integral_smul_laplacian
        (g t) hut hs (HasCompactSupport.of_compactSpace _)
      change (∫ x, (g t).inner x (gradientFun (g t) ut x)
        (gradientFun (g t) (u t) x) ∂μ) = -∫ x, ut x * ΔG (g t) ⟨u t, hs⟩ x ∂μ at hgreen
      rw [hgreen]
      simp_rw [laplacian_levi_eq (g t) hs]
      ring

end RicciFlow.Analysis.Parabolic
