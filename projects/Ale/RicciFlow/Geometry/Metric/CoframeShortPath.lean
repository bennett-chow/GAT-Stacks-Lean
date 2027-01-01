/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.CoframeMetric
import DifferentialGeometry.Geometry.Metric.Distance.Basic
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.MFDerivAlongCurve
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Short paths measured by the actual smooth coframe

The intrinsic distance for the coframe metric produces a global C1 path whose
actual coframe speed has the same length. No minimizing geodesic, completeness,
compactness or boundaryless assumption is needed.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
  {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- A smooth coframe evaluates the actual velocity of a C1 curve continuously. -/
theorem continuous_coframe_velocity
    (omega : ∀ x : M, TangentSpace I x ≃L[ℝ] L)
    (homega : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] L)) ∞
      (fun x => (⟨x, (omega x).toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] L)
        (fun x => TangentSpace I x →L[ℝ] L))))
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) :
    Continuous (fun t => omega (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1)) := by
  have htan := Geometry.Riemannian.MFDerivAlongCurve.continuous_tangentMap_unitLift le_rfl hγ
  change Continuous (fun t =>
    (⟨γ t, mfderiv 𝓘(ℝ, ℝ) I γ t 1⟩ : TangentBundle I M)) at htan
  have hh : Continuous (fun t =>
      (⟨γ t, omega (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1)⟩ : TotalSpace L (fun _ : M => L))) :=
    (homega.continuous.comp hγ.continuous).clm_bundle_apply
      (E₁ := TangentSpace I) (E₂ := fun _ : M => L)
      (ϕ := fun t => (omega (γ t)).toContinuousLinearMap) htan
  exact continuous_iff_continuousAt.mpr fun t =>
    ((FiberBundle.continuousAt_totalSpace L _).mp (hh.continuousAt (x := t))).2

/-- Distance strictly below D gives a C1 path with actual coframe-speed integral
strictly below D, using the original coefficient norm and endpoints 0 and 1. -/
theorem SmoothRiemannianMetric.exists_short_coframe_path
    (omega : ∀ x : M, TangentSpace I x ≃L[ℝ] L)
    (homega : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] L)) ∞
      (fun x => (⟨x, (omega x).toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] L)
        (fun x => TangentSpace I x →L[ℝ] L))))
    {x y : M} {D : ℝ}
    (hxy : riemannianEDistOf (SmoothRiemannianMetric.ofCoframe omega homega) x y <
      ENNReal.ofReal D) :
    ∃ γ : ℝ → M, γ 0 = x ∧ γ 1 = y ∧ ContMDiff 𝓘(ℝ, ℝ) I 1 γ ∧
      Continuous (fun t => ‖omega (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1)‖) ∧
      IntervalIntegrable (fun t => ‖omega (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1)‖) volume 0 1 ∧
      (∫ t in (0 : ℝ)..1, ‖omega (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1)‖) < D := by
  let g := SmoothRiemannianMetric.ofCoframe omega homega
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  change Manifold.riemannianEDist I x y < ENNReal.ofReal D at hxy
  obtain ⟨γ, hγ0, hγ1, hγ, hlen, _, _⟩ :=
    Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hxy zero_lt_one
  have hv := (continuous_coframe_velocity omega homega hγ).norm
  refine ⟨γ, hγ0, hγ1, hγ, hv, hv.intervalIntegrable 0 1, ?_⟩
  have hn (z : M) (v : TangentSpace I z) :
      ‖v‖ₑ = ENNReal.ofReal ‖omega z v‖ := by
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    change ENNReal.ofReal (Real.sqrt (g.inner z v v)) = _
    rw [SmoothRiemannianMetric.ofCoframe_inner, real_inner_self_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg _)]
  have hi : IntegrableOn (fun t => ‖omega (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1)‖) (Icc 0 1) :=
    hv.continuousOn.integrableOn_compact isCompact_Icc
  have he : Manifold.pathELength I γ 0 1 =
      ENNReal.ofReal (∫ t in (0 : ℝ)..1, ‖omega (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1)‖) := by
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc,
      intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
      ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => norm_nonneg _)]
    exact lintegral_congr fun t => hn _ _
  rw [he] at hlen
  exact (ENNReal.ofReal_lt_ofReal_iff'.mp hlen).1

end DifferentialGeometry
