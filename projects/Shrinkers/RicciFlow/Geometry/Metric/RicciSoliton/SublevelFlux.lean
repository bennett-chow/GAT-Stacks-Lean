/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.SublevelRegularity
import RicciFlow.Analysis.Manifold.SublevelGreen
import RicciFlow.MeasureTheory.Integral.SublevelDeficit
import RicciFlow.Analysis.Calculus.LocalAbsoluteContinuity

/-! # The actual shrinker sublevel flux equation

A ramp Green identity proves an integrated flux equation at every height.
Nullity of levels above half the dimension and differentiation of the
weighted deficit then recover the differential equation across critical heights.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open scoped ContDiff Manifold Topology ENNReal

namespace DifferentialGeometry.Geometry
variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 1))) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every level strictly above half the dimension has zero ambient volume,
including critical levels. No connectedness or properness is needed. -/
theorem normalizedGradientRicciSoliton_volume_level_eq_zero_of_half_dim_lt
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hsol : normalizedGradientRicciSoliton g f) {s : ℝ}
    (hs : ((n + 1 : ℕ) : ℝ) / 2 < s) :
    riemannianVolumeMeasure (I := I) (M := M) g {x | f x = s} = 0 := by
  have h := normalizedGradientRicciSoliton_map_volume_above_half_dim_absolutelyContinuous
    hsol (measure_singleton s)
  rw [Measure.map_apply f.contMDiff.continuous.measurable (measurableSet_singleton s),
    Measure.restrict_apply ((measurableSet_singleton s).preimage
      f.contMDiff.continuous.measurable)] at h
  have he : (f ⁻¹' {s}) ∩ {x | ((n + 1 : ℕ) : ℝ) / 2 < f x} = {x | f x = s} := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq]
    exact ⟨And.left, fun hx => ⟨hx, hx ▸ hs⟩⟩
  rwa [he] at h

variable [ConnectedSpace M]

/-- The integrated flux equation holds at every height. Its primitive terms
are actual positive-part deficits, not caller-supplied antiderivatives. -/
theorem normalizedGradientRicciSoliton_sublevel_integrated_flux
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hsol : normalizedGradientRicciSoliton g f) (s : ℝ) :
    s * (riemannianVolumeMeasure (I := I) (M := M) g).real {x | f x < s} -
        (∫ x in {x | f x < s}, metricScalarAt g x
          ∂riemannianVolumeMeasure (I := I) (M := M) g) =
      (((n + 1 : ℕ) : ℝ) / 2 + 1) *
        (∫ x, max (s - f x) 0 ∂riemannianVolumeMeasure (I := I) (M := M) g) -
      (∫ x, max (s - f x) 0 * metricScalarAt g x
        ∂riemannianVolumeMeasure (I := I) (M := M) g) := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let a : ℝ := ((n + 1 : ℕ) : ℝ) / 2
  let U := {x : M | f x < s}
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) := ⟨by simp⟩
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hc := normalizedGradientRicciSoliton_isCompact_sublevel_of_isProperMap hsol
    (normalizedGradientRicciSoliton_potential_isProperMap hsol) s
  have hsub : U ⊆ {x | f x ≤ s} := fun x hx => (show f x < s from hx).le
  have hi (h : M → ℝ) (hh : Continuous h) : IntegrableOn h U μ :=
    (hh.continuousOn.integrableOn_compact hc).mono_set hsub
  have hA := hi (fun x => s - f x) (continuous_const.sub f.contMDiff.continuous)
  have hB := hi (fun x => (s - f x) * metricScalarAt g x)
    ((continuous_const.sub f.contMDiff.continuous).mul (metricScalar_smooth g).continuous)
  have hR := hi (metricScalarAt g) (metricScalar_smooth g).continuous
  have hC := hi (fun _ => s) continuous_const
  have hg := Integral.DivergenceTheorem.integral_sublevel_deficit_laplacian_sub_normGradSq_eq_zero
    g f s hc
  change (∫ x in U, (s - f x) * ΔG g f x - normGradSqFun g f x ∂μ) = 0 at hg
  have he (x : M) : (s - f x) * ΔG g f x - normGradSqFun g f x =
      (a + 1) * (s - f x) - (s - f x) * metricScalarAt g x - s + metricScalarAt g x := by
    have ht := gradientRicciSoliton_trace hsol.2.1 x
    rw [mul_one, finrank_euclideanSpace_fin] at ht
    have hn := hsol.2.2 x
    have hlap : ΔG g f x = a - metricScalarAt g x := eq_sub_of_add_eq' ht
    have hnorm : normGradSqFun g f x = f x - metricScalarAt g x := eq_sub_of_add_eq' hn
    rw [hlap, hnorm]
    ring
  simp_rw [he] at hg
  have eA := integral_add (((hA.const_mul (a + 1)).sub hB).sub hC) hR
  have eB := integral_sub ((hA.const_mul (a + 1)).sub hB) hC
  have eC := integral_sub (hA.const_mul (a + 1)) hB
  simp only [Pi.sub_apply] at eA eB eC
  rw [eA, eB, eC, integral_const_mul,
    integral_const, measureReal_restrict_apply_univ, smul_eq_mul] at hg
  have hJ := integral_sublevel_deficit_eq_setIntegral f.contMDiff.continuous.measurable
    (fun _ : M => (1 : ℝ)) s (μ := μ)
  simp only [mul_one] at hJ
  rw [hJ, integral_sublevel_deficit_eq_setIntegral f.contMDiff.continuous.measurable]
  change s * μ.real U - (∫ x in U, metricScalarAt g x ∂μ) =
    (a + 1) * (∫ x in U, s - f x ∂μ) - (∫ x in U, (s - f x) * metricScalarAt g x ∂μ)
  linarith

private theorem hasDerivAt_shrinker_deficit
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hsol : normalizedGradientRicciSoliton g f) {w : M → ℝ} (hw : Continuous w)
    {s : ℝ} (hs : ((n + 1 : ℕ) : ℝ) / 2 < s) :
    HasDerivAt
      (fun t => ∫ x, max (t - f x) 0 * w x ∂riemannianVolumeMeasure (I := I) (M := M) g)
      (∫ x in {x | f x < s}, w x ∂riemannianVolumeMeasure (I := I) (M := M) g) s := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) := ⟨by simp⟩
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hc := normalizedGradientRicciSoliton_isCompact_sublevel_of_isProperMap hsol
    (normalizedGradientRicciSoliton_potential_isProperMap hsol) (s + 1)
  apply hasDerivAt_integral_sublevel_deficit_of_local_integrability
    f.contMDiff.continuous.measurable (show s < s + 1 by linarith)
  · exact hw.continuousOn.integrableOn_compact hc
  · have hh : Continuous (fun x => max (s - f x) 0 * w x) :=
      ((continuous_const.sub f.contMDiff.continuous).max continuous_const).mul hw
    exact hh.continuousOn.integrableOn_compact hc
  · exact normalizedGradientRicciSoliton_volume_level_eq_zero_of_half_dim_lt hsol hs

/-- The actual volume and scalar-mass functions satisfy the shrinker flux
identity almost everywhere above half the dimension. Absolute continuity and
the geometric primitive are proved inputs, not assumptions in this theorem. -/
theorem normalizedGradientRicciSoliton_ae_sublevel_flux
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hsol : normalizedGradientRicciSoliton g f) :
    let V : ℝ → ℝ := fun s =>
      (riemannianVolumeMeasure (I := I) (M := M) g).real {x | f x < s}
    let S : ℝ → ℝ := fun s => ∫ x in {x | f x < s}, metricScalarAt g x
      ∂riemannianVolumeMeasure (I := I) (M := M) g
    ∀ᵐ s, ((n + 1 : ℕ) : ℝ) / 2 < s →
      s * deriv V s - deriv S s = ((n + 1 : ℕ) : ℝ) / 2 * V s - S s := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let a : ℝ := ((n + 1 : ℕ) : ℝ) / 2
  let V : ℝ → ℝ := fun s => μ.real {x | f x < s}
  let S : ℝ → ℝ := fun s => ∫ x in {x | f x < s}, metricScalarAt g x ∂μ
  have hV : ∀ᵐ s, s ∈ Ioi a → DifferentiableAt ℝ V s := by
    apply ae_differentiableAt_of_locally_absolutelyContinuous
    intro t ht
    have ht' : a < t := ht
    refine ⟨(a + t) / 2, t + 1, by linarith, by linarith, ?_⟩
    exact normalizedGradientRicciSoliton_absolutelyContinuous_sublevelVolume hsol
      (show a < (a + t) / 2 by linarith) (by linarith)
  have hS : ∀ᵐ s, s ∈ Ioi a → DifferentiableAt ℝ S s := by
    apply ae_differentiableAt_of_locally_absolutelyContinuous
    intro t ht
    have ht' : a < t := ht
    refine ⟨(a + t) / 2, t + 1, by linarith, by linarith, ?_⟩
    exact normalizedGradientRicciSoliton_absolutelyContinuous_sublevelScalarMass hsol
      (show a < (a + t) / 2 by linarith) (by linarith)
  filter_upwards [hV, hS] with s hvs hss hs
  have hJ := hasDerivAt_shrinker_deficit hsol (w := fun _ => (1 : ℝ)) continuous_const hs
  simp only [mul_one, integral_const, measureReal_restrict_apply_univ, smul_eq_mul] at hJ
  have hR := hasDerivAt_shrinker_deficit hsol (metricScalar_smooth g).continuous hs
  have hr := (hJ.const_mul (a + 1)).sub hR
  have hl := ((hasDerivAt_id s).mul (hvs hs).hasDerivAt).sub (hss hs).hasDerivAt
  have hr' : HasDerivAt (fun t => t * V t - S t) ((a + 1) * V s - S s) s := by
    apply hr.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (normalizedGradientRicciSoliton_sublevel_integrated_flux hsol)
  have he := hl.unique hr'
  change s * deriv V s - deriv S s = a * V s - S s
  dsimp only [id_eq] at he
  linarith

end DifferentialGeometry.Geometry
