/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLocalSolitonPotentialCoordinates
import DifferentialGeometry.Geometry.Operator.Laplacian.Pullback
import DifferentialGeometry.Geometry.Operator.WeightedLaplacian
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification

/-! # Scalar operator conversion on the fixed local soliton collar

Convert Laplacians, gradient pairings and scalar time corrections using the
same moving chart, inverse and metric. Heat comparisons remain separate inputs.
-/

set_option autoImplicit false

noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology

namespace RicciFlow.VolumeDichotomy.LocalSoliton

open DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

omit [T2Space M] in
private theorem laplacian_scaled
    (g : SmoothRiemannianMetric I M) (c : ℝ) (hc : 0 < c)
    (u : C^∞⟮I, M; ℝ⟯) (x : M) :
    laplacian (LeviCivita (scaleMetric c hc g)) (scaleMetric c hc g) u x =
      c⁻¹ * laplacian (LeviCivita g) g u x := by
  have hcov : LeviCivita (scaleMetric c hc g) = LeviCivita g := by
    rw [LeviCivita_eq_leviCivitaConnectionOfMetric,
      LeviCivita_eq_leviCivitaConnectionOfMetric]
    exact lcConn_scaleMetric c hc g
  rw [hcov]
  exact laplacian_scaleMetric c hc (LeviCivita g) g
    ((gradFun_contMDiff_total_section g u.contMDiff).mdifferentiableAt (by simp))

omit [I.Boundaryless] in
private theorem gradientPair_restrict
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    (u v : C^∞⟮I, M; ℝ⟯) (x : U) :
    (g.restrictOpen U).inner x
        (gradFun (g.restrictOpen U) (fun y : U => u (y : M)) x)
        (gradFun (g.restrictOpen U) (fun y : U => v (y : M)) x) =
      g.inner (x : M) (gradFun g u (x : M)) (gradFun g v (x : M)) := by
  have hu := gradFun_restrictOpen g U u x (u.contMDiff.mdifferentiableAt (by simp))
  have hv := gradFun_restrictOpen g U v x (v.contMDiff.mdifferentiableAt (by simp))
  rw [mfderiv_subtype_val_apply] at hu hv
  rw [SmoothRiemannianMetric.restrictOpen_inner, hu, hv]

omit [T2Space M] [I.Boundaryless] in
private theorem gradientPair_scaled
    (g : SmoothRiemannianMetric I M) (c : ℝ) (hc : 0 < c)
    (u v : M → ℝ) (x : M) :
    (scaleMetric c hc g).inner x (gradientFun (scaleMetric c hc g) u x)
        (gradientFun (scaleMetric c hc g) v x) =
      c⁻¹ * g.inner x (gradientFun g u x) (gradientFun g v x) := by
  rw [gradientFun_scale, gradientFun_scale, scaleMetric_inner]
  simp only [map_smul, smul_apply, smul_eq_mul]
  field_simp [ne_of_gt hc]

omit [I.Boundaryless] in
private theorem gradientPair_pullback
    (g : SmoothRiemannianMetric I M) (Φ : Diffeomorph I I M M ∞)
    (u v : C^∞⟮I, M; ℝ⟯) (x : M) :
    (Diffeomorph.pullbackMetric g Φ).inner x
        (gradientFun (Diffeomorph.pullbackMetric g Φ) (u ∘ (Φ : M → M)) x)
        (gradientFun (Diffeomorph.pullbackMetric g Φ) (v ∘ (Φ : M → M)) x) =
      g.inner (Φ x) (gradientFun g u (Φ x)) (gradientFun g v (Φ x)) := by
  have hu := gradientFun_pullbackCross g Φ u x (u.contMDiff.mdifferentiableAt (by simp))
  have hv := gradientFun_pullbackCross g Φ v x (v.contMDiff.mdifferentiableAt (by simp))
  rw [Diffeomorph.pullbackMetricCross_eq_pullbackMetric] at hu hv
  rw [hu, hv, Diffeomorph.pullbackMetric_inner]
  rw [← Φ.mfderivToContinuousLinearEquiv_coe (by simp) (x := x)]
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]

namespace LocalGradientPatch
variable {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯} {p : M}
  (P : LocalGradientPatch g f p)

/-- The Laplacian conversion is valid without completeness of either metric. -/
theorem pullScalar_laplacian (u : C^∞⟮I, M; ℝ⟯) {t : ℝ} (ht : t < 0) (x : P.U) :
    laplacian (LeviCivita (P.metric t)) (P.metric t) (P.pullScalar u t) x =
      (-t)⁻¹ * laplacian (LeviCivita g) g u (P.flow t x) := by
  let U : C^∞⟮I, M; ℝ⟯ := u.comp (P.flow t).toContMDiffMap
  change laplacian
      (LeviCivita ((negativeTimeMetricFamily P.X P.smoothX P.completeX g t).restrictOpen P.U))
      ((negativeTimeMetricFamily P.X P.smoothX P.completeX g t).restrictOpen P.U)
      (fun y : P.U => U (y : M)) x = _
  rw [laplacian_restrictOpen _ P.U U U.contMDiff x, P.ambientMetric_eq_pullback_scaled ht]
  have hp := laplacian_pullbackCross (scaleMetric (-t) (neg_pos.mpr ht) g) (P.flow t)
    (x := (x : M)) (f := (u : M → ℝ)) (u.contMDiff.contMDiffAt.of_le (by decide))
  rw [Diffeomorph.pullbackMetricCross_eq_pullbackMetric] at hp
  change laplacian
    (LeviCivita (Diffeomorph.pullbackMetric (scaleMetric (-t) (neg_pos.mpr ht) g) (P.flow t)))
    (Diffeomorph.pullbackMetric (scaleMetric (-t) (neg_pos.mpr ht) g) (P.flow t))
    (u ∘ (P.flow t : M → M)) (x : M) = _
  rw [hp, laplacian_scaled]

/-- Pairings of transported gradients use the same exact scale factor. -/
theorem pullScalar_gradientPair (u v : C^∞⟮I, M; ℝ⟯)
    {t : ℝ} (ht : t < 0) (x : P.U) :
    (P.metric t).inner x (gradFun (P.metric t) (P.pullScalar u t) x)
        (gradFun (P.metric t) (P.pullScalar v t) x) =
      (-t)⁻¹ * g.inner (P.flow t x) (gradFun g u (P.flow t x))
        (gradFun g v (P.flow t x)) := by
  let U : C^∞⟮I, M; ℝ⟯ := u.comp (P.flow t).toContMDiffMap
  let V : C^∞⟮I, M; ℝ⟯ := v.comp (P.flow t).toContMDiffMap
  change ((negativeTimeMetricFamily P.X P.smoothX P.completeX g t).restrictOpen P.U).inner x
    (gradFun ((negativeTimeMetricFamily P.X P.smoothX P.completeX g t).restrictOpen P.U)
      (fun y : P.U => U (y : M)) x)
    (gradFun ((negativeTimeMetricFamily P.X P.smoothX P.completeX g t).restrictOpen P.U)
      (fun y : P.U => V (y : M)) x) = _
  rw [gradientPair_restrict _ P.U U V x, P.ambientMetric_eq_pullback_scaled ht]
  change (Diffeomorph.pullbackMetric (scaleMetric (-t) (neg_pos.mpr ht) g) (P.flow t)).inner
    (x : M)
    (gradientFun (Diffeomorph.pullbackMetric (scaleMetric (-t) (neg_pos.mpr ht) g) (P.flow t))
      (u ∘ (P.flow t : M → M)) (x : M))
    (gradientFun (Diffeomorph.pullbackMetric (scaleMetric (-t) (neg_pos.mpr ht) g) (P.flow t))
      (v ∘ (P.flow t : M → M)) (x : M)) = _
  rw [gradientPair_pullback, gradientPair_scaled]
  simp only [gradientFun_eq_gradFun]

/-- The drift Laplacian conversion for the prescribed shrinker potential. -/
theorem pullScalar_weightedLaplacian (u : C^∞⟮I, M; ℝ⟯)
    {t : ℝ} (ht : t < 0) (x : P.U) :
    weightedLaplacian (P.metric t) (P.potential t) (P.pullScalar u t) x =
      (-t)⁻¹ * weightedLaplacian g f u (P.flow t x) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hU : (⟨(P.pullScalar u t : P.U → ℝ), (P.pullScalar u t).contMDiff⟩ :
      C^∞⟮I, P.U; ℝ⟯) = P.pullScalar u t := by
    apply Subtype.ext
    rfl
  have hu : (⟨(u : M → ℝ), u.contMDiff⟩ : C^∞⟮I, M; ℝ⟯) = u := by
    apply Subtype.ext
    rfl
  have hleft := laplacian_levi_eq (P.metric t) (P.pullScalar u t).contMDiff x
  have hright := laplacian_levi_eq g u.contMDiff (P.flow t x)
  rw [hU] at hleft
  rw [hu] at hright
  rw [weightedLaplacian_apply, weightedLaplacian_apply, ← hleft, ← hright]
  change laplacian (LeviCivita (P.metric t)) (P.metric t) (P.pullScalar u t) x -
      (P.metric t).inner x (gradFun (P.metric t) (P.pullScalar f t) x)
        (gradFun (P.metric t) (P.pullScalar u t) x) =
    (-t)⁻¹ * (laplacian (LeviCivita g) g u (P.flow t x) -
      g.inner (P.flow t x) (gradFun g f (P.flow t x)) (gradFun g u (P.flow t x)))
  rw [P.pullScalar_laplacian u ht x, P.pullScalar_gradientPair f u ht x]
  ring

/-- Static tests acquire the exact transported-potential gradient correction. -/
theorem pullScalar_hasDerivAt_moving (u : C^∞⟮I, M; ℝ⟯)
    {t : ℝ} (ht : t ∈ Metric.ball (-1 : ℝ) P.δ) (x : P.U) :
    HasDerivAt (fun s => P.pullScalar u s x)
      ((P.metric t).inner x (gradFun (P.metric t) (P.pullScalar u t) x)
        (gradFun (P.metric t) (P.potential t) x)) t := by
  exact (P.pullScalar_hasDerivAt u ht x).congr_deriv
    (P.pullScalar_gradientPair u f (P.time_negative t ht) x).symm

end LocalGradientPatch
end RicciFlow.VolumeDichotomy.LocalSoliton
