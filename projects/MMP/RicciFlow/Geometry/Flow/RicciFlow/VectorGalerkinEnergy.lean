/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.VectorMassVariation
import RicciFlow.Geometry.Measure.VectorAdjointForm
import DifferentialGeometry.Geometry.Metric.Family.Stationary
import Mathlib.Analysis.ODE.Gronwall

/-!
# Physical energy for the reversed vector Galerkin equation

The actual moving-mass derivative cancels the Ricci term of the finite adjoint
form. Compact support supplies all spatial integral domains. A scalar lower
bound then gives a Gronwall estimate with no finite-core coercivity constant.
The evolution is a supplied finite weak solution; no PDE limit is asserted.
-/

noncomputable section
open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Metric
private theorem compact_vector_energy_domains
    (g : SmoothRiemannianMetric I M)
    (U : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hU : HasCompactSupport (U : ∀ x, TangentSpace I x)) :
    Integrable (fun x => (MetricFiberData.hom (tangentMetricData g x).metric
      (tangentMetricData g x).metric).inner ((LeviCivita g).toFun U x).toLinearMap
        ((LeviCivita g).toFun U x).toLinearMap) (riemannianVolumeMeasure I M g) ∧
    Integrable (fun x => ricciTensor g x (U x) (U x)) (riemannianVolumeMeasure I M g) ∧
    Integrable (fun x => metricScalarAt g x * g.inner x (U x) (U x))
      (riemannianVolumeMeasure I M g) := by
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hg := metricFamilySmoothOn_stationary g (RealTimeInterval.univ 0)
  have he : Continuous (fun x => (MetricFiberData.hom (tangentMetricData g x).metric
      (tangentMetricData g x).metric).inner ((LeviCivita g).toFun U x).toLinearMap
        ((LeviCivita g).toFun U x).toLinearMap) := by
    rw [← continuousOn_univ]
    exact (hg.covariantEnergyPair_jointContMDiffOn U U).continuousOn.comp
      (f := fun x : M => (x, (0 : ℝ)))
      (continuous_id.prodMk continuous_const).continuousOn
      (fun x _ => ⟨mem_univ x, by simp [RealTimeInterval.univ]⟩)
  have hr : Continuous (fun x => ricciTensor g x (U x) (U x)) := by
    rw [← continuousOn_univ]
    exact (hg.ricciPair_continuousOn U U).comp
      (f := fun x : M => ((0 : ℝ), x))
      (continuous_const.prodMk continuous_id).continuousOn
      (fun x _ => ⟨by simp [RealTimeInterval.univ], mem_univ x⟩)
  have hR : Continuous (fun x => metricScalarAt g x) := by
    rw [← continuousOn_univ]
    exact hg.metricScalar_continuousOn.comp
      (f := fun x : M => ((0 : ℝ), x))
      (continuous_const.prodMk continuous_id).continuousOn
      (fun x _ => ⟨by simp [RealTimeInterval.univ], mem_univ x⟩)
  have hc : ∀ x ∉ tsupport (U : ∀ y, TangentSpace I y),
      (LeviCivita g).toFun U x = 0 := by
    intro x hx
    have h := (LeviCivita g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (U.contMDiff.mdifferentiable (by simp) x) (mdifferentiableAt_zeroSection ..)
      univ_mem (notMem_tsupport_iff_eventuallyEq.mp hx)
    change (LeviCivita g) U x = (LeviCivita g) 0 x at h
    simpa using h
  refine ⟨he.integrable_of_hasCompactSupport ?_,
    hr.integrable_of_hasCompactSupport ?_,
    (hR.mul (contMDiff_metric_inner g U U).continuous).integrable_of_hasCompactSupport ?_⟩
  · exact HasCompactSupport.intro hU fun x hx => by
      rw [hc x hx]
      simp [MetricFiberData.inner]
  · exact HasCompactSupport.intro hU fun x hx => by
      have hz : U x = (0 : TangentSpace I x) := image_eq_zero_of_notMem_tsupport hx
      rw [hz, (ricciTensor g x).map_zero₂]
  · exact HasCompactSupport.intro hU fun x hx => by
      have hz : U x = (0 : TangentSpace I x) := image_eq_zero_of_notMem_tsupport hx
      change metricScalarAt g x * g.inner x (U x) (U x) = 0
      rw [hz, (g.inner x).map_zero₂, mul_zero]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]
/-- The reversed finite adjoint equation has the physical energy balance, with both domains. -/
theorem reversed_vectorGalerkin_energy_balance
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x))
    {c τ : ℝ} (ht : c - τ ∈ D.regular)
    {γ : ℝ → V} {w : V} {A : Set ℝ} (hγ : HasDerivWithinAt γ w A τ)
    (hweak : ∀ v : V, vectorGalerkinMass (S.family.metric (c - τ)) J hJ w v +
      vectorAdjointForm (S.family.metric (c - τ)) J hJ (γ τ) v = 0) :
    let g := S.family.metric (c - τ)
    let U := J (γ τ)
    let e := fun x => (MetricFiberData.hom (tangentMetricData g x).metric
      (tangentMetricData g x).metric).inner ((LeviCivita g).toFun U x).toLinearMap
        ((LeviCivita g).toFun U x).toLinearMap
    Integrable e (riemannianVolumeMeasure I M g) ∧
    Integrable (fun x => metricScalarAt g x * g.inner x (U x) (U x))
      (riemannianVolumeMeasure I M g) ∧
    HasDerivWithinAt (fun s => vectorGalerkinMass (S.family.metric (c - s)) J hJ
      (γ s) (γ s))
      (-2 * (∫ x, e x ∂riemannianVolumeMeasure I M g) -
        ∫ x, metricScalarAt g x * g.inner x (U x) (U x)
          ∂riemannianVolumeMeasure I M g) A τ := by
  dsimp only
  obtain ⟨he, hr, hq⟩ := compact_vector_energy_domains
    (S.family.metric (c - τ)) (J (γ τ)) (hJ (γ τ))
  refine ⟨he, hq, ?_⟩
  have hd := hasDerivWithinAt_reversed_vectorGalerkinMass S hS J hJ ht hγ
  apply hd.congr_deriv
  have ha := hweak (γ τ)
  have hsum := integral_add (he.add hr) hq
  simp only [Pi.add_apply] at hsum
  rw [vectorAdjointForm_apply, hsum, integral_add he hr] at ha
  rw [integral_add (hr.const_mul 2) hq, integral_const_mul]
  linarith

/-- A scalar lower bound gives a physical mass estimate independent of the finite core. -/
theorem reversed_vectorGalerkin_mass_bound
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x))
    {c T K : ℝ} (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (γ : ℝ → V) (hγcont : ContinuousOn γ (Icc (0 : ℝ) T))
    (hsol : ∀ t ∈ Ico (0 : ℝ) T, ∃ w : V,
      HasDerivWithinAt γ w (Ici (0 : ℝ)) t ∧
      ∀ v : V, vectorGalerkinMass (S.family.metric (c - t)) J hJ w v +
        vectorAdjointForm (S.family.metric (c - t)) J hJ (γ t) v = 0)
    (hscalar : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      -K ≤ metricScalarAt (S.family.metric (c - t)) x) :
    ∀ t ∈ Icc (0 : ℝ) T,
      vectorGalerkinMass (S.family.metric (c - t)) J hJ (γ t) (γ t) ≤
        vectorGalerkinMass (S.family.metric c) J hJ (γ 0) (γ 0) *
          Real.exp (K * t) := by
  let Y : ℝ → ℝ := fun t =>
    vectorGalerkinMass (S.family.metric (c - t)) J hJ (γ t) (γ t)
  let e : ℝ → M → ℝ := fun t x => (MetricFiberData.hom
    (tangentMetricData (S.family.metric (c - t)) x).metric
    (tangentMetricData (S.family.metric (c - t)) x).metric).inner
      ((LeviCivita (S.family.metric (c - t))).toFun (J (γ t)) x).toLinearMap
      ((LeviCivita (S.family.metric (c - t))).toFun (J (γ t)) x).toLinearMap
  let q : ℝ → M → ℝ := fun t x =>
    (S.family.metric (c - t)).inner x (J (γ t) x) (J (γ t) x)
  let Y' : ℝ → ℝ := fun t =>
    -2 * (∫ x, e t x ∂riemannianVolumeMeasure I M (S.family.metric (c - t))) -
      ∫ x, metricScalarAt (S.family.metric (c - t)) x * q t x
        ∂riemannianVolumeMeasure I M (S.family.metric (c - t))
  have hYcont : ContinuousOn Y (Icc (0 : ℝ) T) := by
    have hm := vectorGalerkinMass_continuousOn (G := S.family)
      hS.smoothMetric (K := D.regular) Subset.rfl J hJ
    have hrev := hm.comp (f := fun t : ℝ => c - t)
      (continuous_const.sub continuous_id).continuousOn hreg
    exact (hrev.clm_apply hγcont).clm_apply hγcont
  have hYder : ∀ t ∈ Ico (0 : ℝ) T, HasDerivWithinAt Y (Y' t) (Ici t) t := by
    intro t ht
    obtain ⟨w, hw, hweak⟩ := hsol t ht
    have hb := reversed_vectorGalerkin_energy_balance S hS J hJ
      (hreg t ⟨ht.1, ht.2.le⟩) hw hweak
    exact hb.2.2.mono (fun y hy => ht.1.trans hy)
  have hYbound : ∀ t ∈ Ico (0 : ℝ) T, Y' t ≤ K * Y t := by
    intro t ht
    obtain ⟨w, hw, hweak⟩ := hsol t ht
    have hb := reversed_vectorGalerkin_energy_balance S hS J hJ
      (hreg t ⟨ht.1, ht.2.le⟩) hw hweak
    let g := S.family.metric (c - t)
    let μ := riemannianVolumeMeasure I M g
    have hq : Integrable (q t) μ := by
      let : IsFiniteMeasureOnCompacts μ :=
        riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
      apply Continuous.integrable_of_hasCompactSupport
        (contMDiff_metric_inner g (J (γ t)) (J (γ t))).continuous
      exact HasCompactSupport.intro (hJ (γ t)) fun x hx => by
        have hz : J (γ t) x = (0 : TangentSpace I x) := image_eq_zero_of_notMem_tsupport hx
        rw [hz, (g.inner x).map_zero₂]
    have hi : -K * (∫ x, q t x ∂μ) ≤
        ∫ x, metricScalarAt g x * q t x ∂μ := by
      rw [← integral_const_mul]
      exact integral_mono (hq.const_mul (-K)) hb.2.1
        (fun x => mul_le_mul_of_nonneg_right (hscalar t ht x)
          (metric_inner_self_nonneg g x (J (γ t) x)))
    have he : 0 ≤ ∫ x, e t x ∂μ := integral_nonneg fun x =>
      (MetricFiberData.hom (tangentMetricData g x).metric
        (tangentMetricData g x).metric).inner_nonneg _
    change -2 * (∫ x, e t x ∂μ) -
      (∫ x, metricScalarAt g x * q t x ∂μ) ≤ K * (∫ x, q t x ∂μ)
    linarith
  have hslope : ∀ t ∈ Ico (0 : ℝ) T, ∀ b, Y' t < b →
      ∃ᶠ z in 𝓝[>] t, (z - t)⁻¹ * (Y z - Y t) < b := by
    intro t ht b hb
    refine ((hYder t ht).liminf_right_slope_le hb).mono ?_
    intro z hz
    rwa [slope_def_field, div_eq_inv_mul] at hz
  have hg := le_gronwallBound_of_liminf_deriv_right_le
    (a := 0) (b := T) (δ := Y 0) (K := K) (ε := 0)
    hYcont hslope (le_refl (Y 0))
    (fun t ht => by simpa only [add_zero] using hYbound t ht)
  intro t ht
  simpa only [gronwallBound_ε0, sub_zero, Y] using hg t ht

end DifferentialGeometry.PDE.RicciFlow
end
