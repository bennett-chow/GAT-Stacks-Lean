/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.EndpointRegularity
import DifferentialGeometry.Geometry.Metric.Family.QuadraticBounds
import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling
import DifferentialGeometry.Geometry.Metric.Distance.Finiteness

/-! # One reference-distance comparison on an actual compact metric slab -/
set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry
open scoped ContDiff Topology Manifold ENNReal
namespace RicciFlow.Geometry.Metric.Family
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- Local smooth extension gives continuity of the actual metric quadratic form
on the time subtype and the original tangent bundle. -/
theorem LocallySmoothOn.continuous_metricTimeBundleQuad
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} (hg : LocallySmoothOn g J) :
    Continuous (metricTimeBundleQuad g J) := by
  let F : J × TangentBundle I M → ℝ × M := fun p => (p.1.1, p.2.proj)
  have hF : Continuous F :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      ((FiberBundle.continuous_proj E (TangentSpace I)).comp continuous_snd)
  have hc := continuousOn_univ.mp
    (hg.contMDiffOn.continuousOn.comp hF.continuousOn (fun p _ => ⟨p.1.2, mem_univ _⟩))
  have hpair : Continuous (fun p : J × TangentBundle I M =>
      (⟨p.2.proj, (g p.1.1).inner p.2.proj p.2.2 p.2.2⟩ : TotalSpace ℝ (Bundle.Trivial M ℝ))) :=
    hc.clm_bundle_apply₂ (F₁ := E) (F₂ := E) continuous_snd continuous_snd
  apply continuous_iff_continuousAt.mpr
  intro p
  have hp := hpair.continuousAt (x := p)
  rw [FiberBundle.continuousAt_totalSpace] at hp
  exact hp.2

variable [T2Space M] [CompactSpace M] [PreconnectedSpace M]

/-- A single finite constant compares the actual reference squared distance to
every actual slice squared distance, including all compact-time endpoints. -/
theorem LocallySmoothOn.exists_reference_sq_distance_bound
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (hg : LocallySmoothOn g J) (hJ : IsCompact J) (q : SmoothRiemannianMetric I M) :
    ∃ C > 0, ∀ t ∈ J, ∀ x y : M,
      (riemannianEDistOf q x y).toReal ^ 2 ≤
        C * (riemannianEDistOf (g t) x y).toReal ^ 2 := by
  obtain ⟨c, hc, hlow⟩ := metric_lower_on_compact_time g hJ isCompact_univ q
    hg.continuous_metricTimeBundleQuad
  refine ⟨c⁻¹, inv_pos.mpr hc, fun t ht x y => ?_⟩
  have hquad (z : M) (v : TangentSpace I z) : q.inner z v v ≤ c⁻¹ * (g t).inner z v v := by
    have h := mul_le_mul_of_nonneg_left (hlow t ht z (mem_univ _) v) (inv_nonneg.mpr hc.le)
    simpa only [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] using h
  have he := edistOf_le_of_quad (g t) q (inv_pos.mpr hc) hquad x y
  have hr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (riemannianEDistOf_ne_top (g t) x y)) he
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hr
  have hs := pow_le_pow_left₀ ENNReal.toReal_nonneg hr 2
  rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hc.le)] at hs
  exact hs

/-- A squared-distance comparison changes only the fixed width of a Gaussian. -/
theorem exp_gaussian_le_of_sq_distance_bound {S R C c h : ℝ}
    (hC : 0 < C) (hc : 0 < c) (hh : 0 < h) (hSR : R ≤ C * S) :
    Real.exp (-S / (c * h)) ≤ Real.exp (-R / ((c * C) * h)) := by
  apply Real.exp_le_exp.mpr
  apply (div_le_div_iff₀ (mul_pos hc hh) (mul_pos (mul_pos hc hC) hh)).mpr
  nlinarith [mul_le_mul_of_nonneg_right hSR (mul_pos hc hh).le]

end RicciFlow.Geometry.Metric.Family
