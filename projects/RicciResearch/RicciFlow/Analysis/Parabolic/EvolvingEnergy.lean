/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Measure.Family.LocalVariation
import DifferentialGeometry.Geometry.Coordinates.Calculus.FixedBaseDerivative
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquaredTime
import DifferentialGeometry.Geometry.Operator.LaplacianRegularity
import DifferentialGeometry.Geometry.Metric.Family.TimeDerivative
import DifferentialGeometry.Analysis.Parabolic.Energy.Continuity
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Green.Energy

/-!
# Actual energy variation under a smooth evolving metric

The L2 and Dirichlet-energy derivatives include the metric-velocity trace
and the inverse-metric contribution, with a reusable quadratic remainder bound.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Filter MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Analysis.Parabolic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {D : RealTimeInterval}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
private theorem metric_joint_smooth
    {g : ℝ → SmoothRiemannianMetric I M} (hg : MetricFamilySmoothOn D g) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (D.regular ×ˢ univ) := by
  intro p hp
  exact (hg.metricCLMSmoothAt (D.regular_isOpen.mem_nhds hp.1)).contMDiffWithinAt

/-- The actual metric and volume contribution to gradient-energy variation. -/
def metricEnergyRemainder (g : ℝ → SmoothRiemannianMetric I M)
    (u : ℝ → M → ℝ) (t : ℝ) (x : M) : ℝ :=
  -deriv (fun s => (g s).inner x) t
      (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x) +
    (1 / 2) * traceTimeDerivMetric (I := I) g t x * normGradSqFun (g t) (u t) x

omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
private theorem continuous_metricVelocity_gradient
    {g : ℝ → SmoothRiemannianMetric I M} (hg : MetricFamilySmoothOn D g)
    {u : ℝ → M → ℝ} {t : ℝ} (ht : t ∈ D.regular)
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t)) :
    Continuous (fun x : M => deriv (fun s => (g s).inner x) t
      (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x)) := by
  have hd : Continuous (fun x : M =>
      (⟨x, deriv (fun s => (g s).inner x) t⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) :=
    hg.contMDiffOn_inner_time_deriv.continuousOn.comp_continuous
      (continuous_const.prodMk continuous_id) (fun x => ⟨ht, mem_univ x⟩)
  have hv := (gradientFun_smooth (g t) hu).continuous
  have hpair := hd.clm_bundle_apply₂ (F₁ := E) (F₂ := E) hv hv
  have hscalar : Continuous (fun x : M => deriv (fun s => (g s).inner x) t
      (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hx := hpair.continuousAt (x := x)
    rw [FiberBundle.continuousAt_totalSpace] at hx
    exact hx.2
  exact hscalar

omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- Continuity of the actual metric-velocity trace at a regular time. -/
theorem continuous_traceTimeDerivMetric
    {g : ℝ → SmoothRiemannianMetric I M} (hg : MetricFamilySmoothOn D g)
    {t : ℝ} (ht : t ∈ D.regular) :
    Continuous (fun x : M => traceTimeDerivMetric (I := I) g t x) := by
  have hmet := metric_joint_smooth hg
  have hgram := chartGramMatrix_joint_contMDiffOn (I := I) (IP := 𝓘(ℝ, ℝ))
    g D.regular hmet
  have htrace : ContinuousOn (fun p : ℝ × M => traceTimeDerivMetric (I := I) g p.1 p.2)
      (D.regular ×ˢ univ) :=
    continuousOn_traceTimeDerivMetric_of_chartGram_contMDiffOn (g := g)
      D.regular_isOpen hgram
  exact htrace.comp_continuous (f := fun x : M => (t, x))
    (continuous_const.prodMk continuous_id)
    (fun x => ⟨ht, mem_univ x⟩)

omit [T2Space M] [CompactSpace M] in
/-- The actual moving-metric energy remainder is continuous in space. -/
theorem continuous_metricEnergyRemainder
    {g : ℝ → SmoothRiemannianMetric I M} (hg : MetricFamilySmoothOn D g)
    {u : ℝ → M → ℝ} {t : ℝ} (ht : t ∈ D.regular)
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t)) :
    Continuous (metricEnergyRemainder g u t) := by
  exact (continuous_metricVelocity_gradient hg ht hu).neg.add
    ((continuous_const.mul (continuous_traceTimeDerivMetric hg ht)).mul
      (normGradSqFun_continuous (g t) hu))

omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- A quadratic metric-velocity bound and volume-rate bound control the actual remainder. -/
theorem metricEnergyRemainder_le
    (g : ℝ → SmoothRiemannianMetric I M) (u : ℝ → M → ℝ) {t C K : ℝ}
    (hmetric : ∀ x : M, ∀ v : TangentSpace I x,
      |deriv (fun s => (g s).inner x) t v v| ≤ C * (g t).inner x v v)
    (htrace : ∀ x, (1 / 2) * traceTimeDerivMetric (I := I) g t x ≤ K) (x : M) :
    metricEnergyRemainder g u t x ≤ (C + K) * normGradSqFun (g t) (u t) x := by
  have hm := (abs_le.mp (hmetric x (gradientFun (g t) (u t) x))).1
  have ht := mul_le_mul_of_nonneg_right (htrace x)
    (metric_inner_self_nonneg (g t) x (gradientFun (g t) (u t) x))
  change -deriv (fun s => (g s).inner x) t
    (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x) +
    (1 / 2) * traceTimeDerivMetric (I := I) g t x *
      (g t).inner x (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x) ≤
    (C + K) * (g t).inner x (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x)
  nlinarith

/-- First variation of the actual Dirichlet energy for an arbitrary smooth metric family. -/
theorem hasDerivAt_dirichletEnergy
    {g : ℝ → SmoothRiemannianMetric I M} (hg : MetricFamilySmoothOn D g)
    {u : ℝ → M → ℝ} {ut : M → ℝ} {t : ℝ} (ht : t ∈ D.regular)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (D.regular ×ˢ univ))
    (hut : ContMDiff I 𝓘(ℝ, ℝ) ∞ ut)
    (htime : ∀ x, HasDerivAt (fun s => u s x) (ut x) t) :
    HasDerivAt
      (fun s => ∫ x, normGradSqFun (g s) (u s) x ∂riemannianVolumeMeasure I M (g s))
      (-2 * (∫ x, ut x * laplacian (LeviCivita (g t)) (g t) (u t) x
        ∂riemannianVolumeMeasure I M (g t)) +
        ∫ x, metricEnergyRemainder g u t x ∂riemannianVolumeMeasure I M (g t)) t := by
  have hslice (s : ℝ) (hs : s ∈ D.regular) :
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (u s) := by
    intro x
    exact (hu.contMDiffAt
      ((D.regular_isOpen.prod isOpen_univ).mem_nhds ⟨hs, mem_univ x⟩)).comp x
        (contMDiffAt_const.prodMk contMDiffAt_id)
  have hswap := DifferentialGeometry.fixedBaseOnRegularity_of_timeDerivWithin
    (I := I) (timeSet := D.regular) (regularSet := {t}) (u := (univ : Set M))
    (F := u) (Ft := fun _ => ut)
    (by intro s hs; rcases mem_singleton_iff.mp hs with rfl; exact ht)
    (by intro s hs; rcases mem_singleton_iff.mp hs with rfl
        exact D.regular_isOpen.mem_nhds ht)
    (by
      intro s hs x _
      rcases mem_singleton_iff.mp hs with rfl
      exact (hu.contMDiffAt
        ((D.regular_isOpen.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)).of_le
          (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
    (fun s hs x _ => (hslice s hs).mdifferentiable (by simp) x)
    (fun _ _ x _ => hut.mdifferentiable (by simp) x)
    (by intro s hs x; rcases mem_singleton_iff.mp hs with rfl
        exact (htime x).hasDerivWithinAt)
  have hgram := chartGramMatrix_joint_contMDiffOn g D.regular (metric_joint_smooth hg)
  have hgrad := gradSq_joint g D.regular_isOpen hgram u hu
  have hfirst := first_var_joint (g_fam := g)
    (f := fun s x => normGradSqFun (g s) (u s) x) D.regular_isOpen ht hgram hgrad
  let μ := riemannianVolumeMeasure I M (g t)
  let P := fun x => (g t).inner x (gradientFun (g t) ut x) (gradientFun (g t) (u t) x)
  have hp : Continuous P := by
    exact (contMDiff_g_inner_of_smooth_sections (g t)
      (gradG (g t) ⟨ut, hut⟩) (gradG (g t) ⟨u t, hslice t ht⟩)).continuous
  have hiP : Integrable P μ :=
    hp.integrable_of_hasCompactSupport_riemannianVolumeMeasure (g t)
      (HasCompactSupport.of_compactSpace _)
  have hiR : Integrable (metricEnergyRemainder g u t) μ :=
    Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure (g t)
      (continuous_metricEnergyRemainder hg ht (hslice t ht))
      (HasCompactSupport.of_compactSpace _)
  have hpoint (x : M) :
      deriv (fun s => normGradSqFun (g s) (u s) x) t +
        (1 / 2) * traceTimeDerivMetric (I := I) g t x * normGradSqFun (g t) (u t) x =
      2 * P x + metricEnergyRemainder g u t x := by
    let A : Tensor0SSpace 2 I x :=
      (((continuousMultilinearCurryFin1 ℝ E ℝ).symm.toContinuousLinearMap).comp
        (deriv (fun s => (g s).inner x) t)).uncurryLeft
    have hA (v : Fin 2 → TangentSpace I x) :
        A v = deriv (fun s => (g s).inner x) t (v 0) (v 1) := by
      rfl
    have hmetric (v w : TangentSpace I x) : HasDerivAt
        (fun s => (g s).inner x v w) (-2 * ((-(1 / 2 : ℝ)) • A) (vec2 v w)) t := by
      convert hg.hasDerivAt_inner ht x v w using 1
      change -2 * (-(1 / 2 : ℝ) * A (vec2 v w)) = _
      rw [hA]
      change -2 * (-(1 / 2 : ℝ) * deriv (fun s => (g s).inner x) t v w) = _
      ring
    have hdf (v : TangentSpace I x) :
        HasDerivAt (fun s => mvfderiv (I := I) (u s) x v) (mvfderiv (I := I) ut x v) t :=
      (hswap t (mem_singleton t) x (mem_univ x) v).hasDerivAt
        (D.regular_isOpen.mem_nhds ht)
    have hn := normGradSq_time g u ut ((-(1 / 2 : ℝ)) • A) hmetric hdf
    have hn' : HasDerivAt (fun s => normGradSqFun (g s) (u s) x) _ t := hn
    rw [hn'.deriv]
    change 2 * (-(1 / 2 : ℝ) * A _) + 2 * P x + _ = _
    rw [hA]
    change 2 * (-(1 / 2 : ℝ) * deriv (fun s => (g s).inner x) t
      (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x)) + 2 * P x + _ = _
    dsimp only [metricEnergyRemainder]
    ring
  refine hfirst.congr_deriv ?_
  change (∫ x, deriv (fun s => normGradSqFun (g s) (u s) x) t +
    (1 / 2) * traceTimeDerivMetric (I := I) g t x * normGradSqFun (g t) (u t) x ∂μ) = _
  rw [show (fun x => deriv (fun s => normGradSqFun (g s) (u s) x) t +
    (1 / 2) * traceTimeDerivMetric (I := I) g t x * normGradSqFun (g t) (u t) x) =
    (fun x => 2 * P x + metricEnergyRemainder g u t x) from funext hpoint,
    integral_add (hiP.const_mul 2) hiR, integral_const_mul]
  have hgreen := green_first_integral_inner_grad_eq_neg_integral_smul_laplacian
    (g t) hut (hslice t ht) (HasCompactSupport.of_compactSpace _)
  change (∫ x, P x ∂μ) = -(∫ x, ut x * ΔG (g t) ⟨u t, hslice t ht⟩ x ∂μ) at hgreen
  rw [hgreen]
  simp_rw [laplacian_levi_eq (g t) (hslice t ht)]
  ring

/-- The actual L2 energy identity with the moving Riemannian volume. -/
theorem hasDerivAt_sqEnergy_of_heat_potential
    {g : ℝ → SmoothRiemannianMetric I M} (hg : MetricFamilySmoothOn D g)
    {u V : ℝ → M → ℝ} {t : ℝ} (ht : t ∈ D.regular)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (D.regular ×ˢ univ))
    (hV : Continuous (V t))
    (hpde : ∀ x, HasDerivAt (fun s => u s x)
      (laplacian (LeviCivita (g t)) (g t) (u t) x + V t x * u t x) t) :
    HasDerivAt (fun s => ∫ x, (u s x) ^ 2 ∂riemannianVolumeMeasure I M (g s))
      (-2 * (∫ x, normGradSqFun (g t) (u t) x ∂riemannianVolumeMeasure I M (g t)) +
        ∫ x, (2 * V t x + (1 / 2) * traceTimeDerivMetric (I := I) g t x) *
          (u t x) ^ 2 ∂riemannianVolumeMeasure I M (g t)) t := by
  have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) := by
    intro x
    exact (hu.contMDiffAt
      ((D.regular_isOpen.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)).comp x
        (contMDiffAt_const.prodMk contMDiffAt_id)
  let L := laplacian (LeviCivita (g t)) (g t) (u t)
  let μ := riemannianVolumeMeasure I M (g t)
  have hL := (contMDiff_laplacian_leviCivita (g t) hs).continuous
  have hgram := chartGramMatrix_joint_contMDiffOn g D.regular (metric_joint_smooth hg)
  have htc := continuous_traceTimeDerivMetric hg ht
  have hiL : Integrable (fun x => -L x * u t x) μ :=
    (hL.neg.mul hs.continuous).integrable_of_hasCompactSupport_riemannianVolumeMeasure
      (g t) (HasCompactSupport.of_compactSpace _)
  have hiV : Integrable (fun x =>
      (2 * V t x + (1 / 2) * traceTimeDerivMetric (I := I) g t x) * (u t x) ^ 2) μ :=
    Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure (g t)
      (((continuous_const.mul hV).add (continuous_const.mul htc)).mul (hs.continuous.pow 2))
      (HasCompactSupport.of_compactSpace _)
  have hv := first_var_joint (g_fam := g) (f := fun s x => (u s x) ^ 2)
    D.regular_isOpen ht hgram (hu.pow 2)
  refine hv.congr_deriv ?_
  change (∫ x, deriv (fun s => (u s x) ^ 2) t +
    (1 / 2) * traceTimeDerivMetric (I := I) g t x * (u t x) ^ 2 ∂μ) = _
  calc
    _ = ∫ x, -2 * (-L x * u t x) +
        (2 * V t x + (1 / 2) * traceTimeDerivMetric (I := I) g t x) * (u t x) ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [((hpde x).fun_pow 2).deriv]
      dsimp only [L]
      ring
    _ = _ := by
      rw [integral_add (hiL.const_mul (-2)) hiV, integral_const_mul,
        ← integral_normGradSqFun_eq_integral_neg_laplacian_mul (g t) hs
          (HasCompactSupport.of_compactSpace _)]

/-- The actual gradient-energy identity for a heat equation with an either-sign potential. -/
theorem hasDerivAt_dirichletEnergy_of_heat_potential
    {g : ℝ → SmoothRiemannianMetric I M} (hg : MetricFamilySmoothOn D g)
    {u V : ℝ → M → ℝ} {t : ℝ} (ht : t ∈ D.regular)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (D.regular ×ˢ univ))
    (hV : ContMDiff I 𝓘(ℝ, ℝ) ∞ (V t))
    (hpde : ∀ x, HasDerivAt (fun s => u s x)
      (laplacian (LeviCivita (g t)) (g t) (u t) x + V t x * u t x) t) :
    HasDerivAt
      (fun s => ∫ x, normGradSqFun (g s) (u s) x ∂riemannianVolumeMeasure I M (g s))
      (-2 * (∫ x, (laplacian (LeviCivita (g t)) (g t) (u t) x) ^ 2
        ∂riemannianVolumeMeasure I M (g t)) +
        2 * (∫ x, -laplacian (LeviCivita (g t)) (g t) (u t) x * (V t x * u t x)
          ∂riemannianVolumeMeasure I M (g t)) +
        ∫ x, metricEnergyRemainder g u t x ∂riemannianVolumeMeasure I M (g t)) t := by
  have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) := by
    intro x
    exact (hu.contMDiffAt
      ((D.regular_isOpen.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)).comp x
        (contMDiffAt_const.prodMk contMDiffAt_id)
  let L := laplacian (LeviCivita (g t)) (g t) (u t)
  let μ := riemannianVolumeMeasure I M (g t)
  have hL := contMDiff_laplacian_leviCivita (g t) hs
  have hut := hL.add (hV.mul hs)
  have hiL : Integrable (fun x => (L x) ^ 2) μ :=
    (hL.continuous.pow 2).integrable_of_hasCompactSupport_riemannianVolumeMeasure
      (g t) (HasCompactSupport.of_compactSpace _)
  have hiV : Integrable (fun x => V t x * u t x * L x) μ :=
    Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure (g t)
      ((hV.continuous.mul hs.continuous).mul hL.continuous)
      (HasCompactSupport.of_compactSpace _)
  have hsplit : (∫ x, (L x + V t x * u t x) * L x ∂μ) =
      (∫ x, (L x) ^ 2 ∂μ) + ∫ x, V t x * u t x * L x ∂μ := by
    calc
      _ = ∫ x, (L x) ^ 2 + V t x * u t x * L x ∂μ :=
        integral_congr_ae (Eventually.of_forall fun x => by ring)
      _ = _ := integral_add hiL hiV
  refine (hasDerivAt_dirichletEnergy hg ht hu hut hpde).congr_deriv ?_
  change -2 * (∫ x, (L x + V t x * u t x) * L x ∂μ) + _ = _
  rw [hsplit]
  have heq : (∫ x, -L x * (V t x * u t x) ∂μ) = -(∫ x, V t x * u t x * L x ∂μ) := by
    rw [← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  rw [heq]
  ring

end DifferentialGeometry.Analysis.Parabolic
