/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLocalSolitonCanonicalFlow
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Operations
import DifferentialGeometry.Geometry.Operator.Restriction
import DifferentialGeometry.Geometry.Operator.NormGradSqScaling

/-! # Potential conversion on the same local canonical flow chart

Transport the prescribed potential and smooth scalar tests by the actual moving
chart. The map, inverse, time collar and metric are those of LocalGradientPatch.
-/

set_option autoImplicit false

noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology

namespace RicciFlow.VolumeDichotomy.LocalSoliton

open DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

omit [T2Space M] [I.Boundaryless] in
theorem gradientFun_eq_gradFun (g : SmoothRiemannianMetric I M) (u : M → ℝ) (x : M) :
    gradientFun g u x = gradFun g u x := by
  unfold gradientFun gradFun mvfderiv
  rfl

omit [I.Boundaryless] in
private theorem normGradSq_restrict
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    (u : C^∞⟮I, M; ℝ⟯) (x : U) :
    normGradSqFun (g.restrictOpen U) (fun y : U => u (y : M)) x =
      normGradSqFun g u (x : M) := by
  have hg := gradFun_restrictOpen g U u x (u.contMDiff.mdifferentiableAt (by simp))
  rw [mfderiv_subtype_val_apply] at hg
  rw [normGradSqFun_def, normGradSqFun_def, SmoothRiemannianMetric.restrictOpen_inner, hg]

omit [I.Boundaryless] in
private theorem normGradSq_pullback
    (g : SmoothRiemannianMetric I M) (Φ : Diffeomorph I I M M ∞)
    (u : C^∞⟮I, M; ℝ⟯) (x : M) :
    normGradSqFun (Diffeomorph.pullbackMetric g Φ) (u ∘ (Φ : M → M)) x =
      normGradSqFun g u (Φ x) := by
  have hg := gradientFun_pullbackCross g Φ u x
    (u.contMDiff.mdifferentiableAt (by simp))
  rw [Diffeomorph.pullbackMetricCross_eq_pullbackMetric] at hg
  rw [normGradSqFun_def, normGradSqFun_def]
  change (Diffeomorph.pullbackMetric g Φ).inner x
      (gradientFun (Diffeomorph.pullbackMetric g Φ) (u ∘ (Φ : M → M)) x)
      (gradientFun (Diffeomorph.pullbackMetric g Φ) (u ∘ (Φ : M → M)) x) = _
  rw [hg, Diffeomorph.pullbackMetric_inner]
  rw [← Φ.mfderivToContinuousLinearEquiv_coe (by simp) (x := x)]
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
    gradientFun_eq_gradFun]

namespace LocalGradientPatch

variable {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯} {p : M}
  (P : LocalGradientPatch g f p)

/-- Scalar conversion uses the same moving chart as the metric. -/
def pullScalar (u : C^∞⟮I, M; ℝ⟯) (t : ℝ) : C^∞⟮I, P.U; ℝ⟯ :=
  ⟨fun x => u (P.flow t x), u.contMDiff.comp
    ((P.flow t).contMDiff.comp (contMDiff_subtype_val (I := I) (U := P.U)))⟩

/-- The prescribed shrinker potential in moving coordinates. -/
def potential (t : ℝ) : C^∞⟮I, P.U; ℝ⟯ := P.pullScalar f t

@[simp] theorem potential_apply (t : ℝ) (x : P.U) :
    P.potential t x = f (P.flow t x) := rfl

theorem pullScalar_joint (u : C^∞⟮I, M; ℝ⟯) {t : ℝ} (ht : t < 0) (x : P.U) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × P.U => P.pullScalar u q.1 q.2) (t, x) := by
  have hp : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun q : ℝ × P.U => (q.1, (q.2 : M))) :=
    contMDiff_fst.prodMk ((contMDiff_subtype_val (I := I) (U := P.U)).comp contMDiff_snd)
  exact u.contMDiff.contMDiffAt.comp (t, x)
    ((P.flow_joint ht (x : M)).comp (t, x) hp.contMDiffAt)

/-- This equality keeps the original metric and the actual flow map literally. -/
theorem ambientMetric_eq_pullback_scaled {t : ℝ} (ht : t < 0) :
    negativeTimeMetricFamily P.X P.smoothX P.completeX g t =
      Diffeomorph.pullbackMetric (scaleMetric (-t) (neg_pos.mpr ht) g) (P.flow t) := by
  rw [negativeTimeMetricFamily_eq P.X P.smoothX P.completeX g ht, negativeTimeMetric]
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  simp only [scaleMetric_inner, Diffeomorph.pullbackMetric_inner]
  rfl

/-- Every moving slice carries the same soliton potential with parameter 1/(-t). -/
theorem potential_soliton (hsol : gradientRicciSoliton g f 1)
    {t : ℝ} (ht : t < 0) :
    gradientRicciSoliton (P.metric t) (P.potential t) (1 / (-t)) := by
  let F : C^∞⟮I, M; ℝ⟯ := f.comp (P.flow t).toContMDiffMap
  have hs := gradientRicciSoliton_pullbackCross
    (gradientRicciSoliton_scaleMetric hsol (-t) (neg_pos.mpr ht)) (P.flow t)
  rw [Diffeomorph.pullbackMetricCross_eq_pullbackMetric,
    ← P.ambientMetric_eq_pullback_scaled ht] at hs
  intro x v w
  change ricciTensor ((negativeTimeMetricFamily P.X P.smoothX P.completeX g t).restrictOpen P.U)
      x v w + hessFun
        ((negativeTimeMetricFamily P.X P.smoothX P.completeX g t).restrictOpen P.U)
        (fun y : P.U => F (y : M)) x v w =
      (1 / (-t) / 2) *
        ((negativeTimeMetricFamily P.X P.smoothX P.completeX g t).restrictOpen P.U).inner
          x v w
  rw [DifferentialGeometry.Geometry.Curvature.ricciTensor_restrictOpen,
    hessFun_restrictOpen _ P.U F, SmoothRiemannianMetric.restrictOpen_inner]
  simpa only [mfderiv_subtype_val_apply, F] using
    hs (x : M) (mfderiv I I (Subtype.val : P.U → M) x v)
      (mfderiv I I (Subtype.val : P.U → M) x w)

/-- Gradient energy conversion for any prescribed smooth scalar. -/
theorem pullScalar_normGradSq (u : C^∞⟮I, M; ℝ⟯) {t : ℝ} (ht : t < 0) (x : P.U) :
    normGradSqFun (P.metric t) (P.pullScalar u t) x =
      (-t)⁻¹ * normGradSqFun g u (P.flow t x) := by
  let U : C^∞⟮I, M; ℝ⟯ := u.comp (P.flow t).toContMDiffMap
  change normGradSqFun
      ((negativeTimeMetricFamily P.X P.smoothX P.completeX g t).restrictOpen P.U)
      (fun y : P.U => U (y : M)) x = _
  rw [normGradSq_restrict _ P.U U x, P.ambientMetric_eq_pullback_scaled ht]
  change normGradSqFun (Diffeomorph.pullbackMetric
    (scaleMetric (-t) (neg_pos.mpr ht) g) (P.flow t))
      (u ∘ (P.flow t : M → M)) (x : M) = _
  rw [normGradSq_pullback, normGradSqFun_scaleMetric]

/-- The time correction for fixed-coordinate scalar tests on the same collar. -/
theorem pullScalar_hasDerivAt (u : C^∞⟮I, M; ℝ⟯)
    {t : ℝ} (ht : t ∈ Metric.ball (-1 : ℝ) P.δ) (x : P.U) :
    HasDerivAt (fun s => P.pullScalar u s x)
      ((-t)⁻¹ * g.inner (P.flow t x)
        (gradFun g u (P.flow t x)) (gradFun g f (P.flow t x))) t := by
  have hγ := hasDerivAt_df_comp_integralCurve (u : M → ℝ) u.contMDiff P.X
    (curveAt_integralCurve P.X P.completeX (x : M)) (negativeTimeParameter t)
  have h := hγ.comp t (negativeTimeParameter_hasDerivAt (P.time_negative t ht))
  have heq : P.X (P.flow t x) = gradFun g f (P.flow t x) :=
    (P.gradient_agreement t ht x).eq_of_nhds
  have hi := inner_gradFun g (u : M → ℝ) (P.flow t x) (gradFun g f (P.flow t x))
  change HasDerivAt _
    (NormedSpace.fromTangentSpace (u (P.flow t x))
      ((mfderiv I 𝓘(ℝ) (u : M → ℝ) (P.flow t x)) (P.X (P.flow t x))) * (-t)⁻¹) t at h
  rw [heq, ← hi] at h
  have h' := h.congr_deriv (mul_comm _ _)
  exact h'.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun _ => rfl))

/-- The transported potential has its canonical evolution on the fixed product. -/
theorem potential_hasDerivAt {t : ℝ} (ht : t ∈ Metric.ball (-1 : ℝ) P.δ) (x : P.U) :
    HasDerivAt (fun s => P.potential s x) (normGradSqFun (P.metric t) (P.potential t) x) t := by
  have h := P.pullScalar_hasDerivAt f ht x
  have hn := P.pullScalar_normGradSq f (P.time_negative t ht) x
  rw [normGradSqFun_def] at hn
  exact h.congr_deriv hn.symm

end LocalGradientPatch
end RicciFlow.VolumeDichotomy.LocalSoliton
