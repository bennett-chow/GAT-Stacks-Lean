/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Connection.Pullback
import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Defs
import DifferentialGeometry.Geometry.Metric.Construction.Existence
import DifferentialGeometry.Bundle.ContinuousLinearMapSection.Basic
import DifferentialGeometry.Bundle.Hom
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion

/-!
# The metric transported by a tangent bundle gauge

For a smooth fiber automorphism `φ`, the connection `φ⁻¹ D φ` preserves
the metric `(v, w) ↦ g (φ v) (φ w)` when `D` preserves `g`.
Both metrics are explicit arguments; changing a fiber norm instance does
not silently change the meaning of metric compatibility.
-/

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

private def gaugeInner (g : SmoothRiemannianMetric I M)
    (φ : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (ContinuousLinearMap.precomp ℝ (φ x).toContinuousLinearMap).comp
    ((g.inner x).comp (φ x).toContinuousLinearMap)

private theorem contMDiff_gaugeInner (g : SmoothRiemannianMetric I M)
    (φ : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x)
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x => (⟨x, (φ x).toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] E)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x)))) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x => (⟨x, gaugeInner g φ x⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) := by
  apply contMDiff_continuousLinearMap_section_of_apply
    (V₂ := fun x : M => TangentSpace I x →L[ℝ] ℝ)
  intro Y
  apply contMDiff_continuousLinearMap_section_of_apply (V₂ := fun _ : M => ℝ)
  intro Z
  have hY := hφ.clm_bundle_apply Y.contMDiff
  have hZ := hφ.clm_bundle_apply Z.contMDiff
  have htotal := ContMDiff.clm_bundle_apply₂ (F₁ := E) (F₂ := E)
    g.contMDiff hY hZ
  intro x
  rw [contMDiffAt_section]
  have hx := htotal x
  rw [contMDiffAt_totalSpace] at hx
  exact hx.2

/-- Pull a smooth metric through a smooth fiber automorphism, over the identity
of the base. Its matching connection convention is `φ⁻¹ D φ`. -/
def SmoothRiemannianMetric.gaugeMetric (g : SmoothRiemannianMetric I M)
    (φ : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x)
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x => (⟨x, (φ x).toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] E)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x)))) :
    SmoothRiemannianMetric I M where
  inner := gaugeInner g φ
  symm x v w := g.symm x (φ x v) (φ x w)
  pos x v hv := g.pos x (φ x v) ((φ x).map_ne_zero_iff.mpr hv)
  isVonNBounded x := Geometry.posDef_isVonNBounded (gaugeInner g φ x)
    (fun v hv => g.pos x (φ x v) ((φ x).map_ne_zero_iff.mpr hv))
  contMDiff := contMDiff_gaugeInner g φ hφ

@[simp]
theorem SmoothRiemannianMetric.gaugeMetric_inner (g : SmoothRiemannianMetric I M)
    (φ : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x)
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x => (⟨x, (φ x).toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] E)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x))))
    (x : M) (v w : TangentSpace I x) :
    (g.gaugeMetric φ hφ).inner x v w = g.inner x (φ x v) (φ x w) := rfl

/-- A gauge within `r < 1` of the identity in the actual `g` fiber norm
changes the quadratic form by factors between `(1-r)^2` and `(1+r)^2`.
The hypothesis states that norm explicitly, without an ambient norm instance. -/
theorem SmoothRiemannianMetric.gaugeMetric_inner_bounds (g : SmoothRiemannianMetric I M)
    (φ : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x)
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x => (⟨x, (φ x).toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] E)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x))))
    {r : ℝ} (hr : r < 1) (x : M)
    (hclose : ∀ v : TangentSpace I x,
      Real.sqrt (g.inner x (φ x v - v) (φ x v - v)) ≤
        r * Real.sqrt (g.inner x v v)) (v : TangentSpace I x) :
    (1 - r) ^ 2 * g.inner x v v ≤ (g.gaugeMetric φ hφ).inner x v v ∧
      (g.gaugeMetric φ hφ).inner x v v ≤ (1 + r) ^ 2 * g.inner x v v := by
  have hupper := Geometry.Riemannian.sqrt_inner_add_le g x (φ x v - v) v
  rw [sub_add_cancel] at hupper
  have hlower := Geometry.Riemannian.sqrt_inner_add_le g x (v - φ x v) (φ x v)
  rw [sub_add_cancel] at hlower
  have hneg : g.inner x (v - φ x v) (v - φ x v) =
      g.inner x (φ x v - v) (φ x v - v) := by
    rw [show v - φ x v = -(φ x v - v) by abel]
    simp only [map_neg, neg_apply, neg_neg]
  rw [hneg] at hlower
  have hu : Real.sqrt (g.inner x (φ x v) (φ x v)) ≤
      (1 + r) * Real.sqrt (g.inner x v v) := by linarith [hclose v]
  have hl : (1 - r) * Real.sqrt (g.inner x v v) ≤
      Real.sqrt (g.inner x (φ x v) (φ x v)) := by linarith [hclose v]
  have hl2 := mul_self_le_mul_self
    (mul_nonneg (sub_nonneg.mpr hr.le) (Real.sqrt_nonneg _)) hl
  have hu2 := mul_self_le_mul_self (Real.sqrt_nonneg _) hu
  have hv := Real.sq_sqrt (metric_inner_self_nonneg g x v)
  have hφv := Real.sq_sqrt (metric_inner_self_nonneg g x (φ x v))
  simp only [gaugeMetric_inner]
  constructor <;> nlinarith

/-- Transporting the connection and its metric by the same fiber gauge
preserves metric compatibility, with both metric tensors explicit. -/
theorem Geometry.Connection.IsMetricCompatible.gaugeMetric
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {g : SmoothRiemannianMetric I M} (hcov : Geometry.Connection.IsMetricCompatible cov g)
    (φ : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x)
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x => (⟨x, (φ x).toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] E)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x)))) :
    Geometry.Connection.IsMetricCompatible
      (CovariantDerivative.pullbackFiberwiseLinearEquiv
        (fun x => (φ x).toLinearEquiv)
        (hφ.of_le (show (1 : WithTop ℕ∞) ≤ ∞ from by simp)).clm_bundle_map cov)
      (g.gaugeMetric φ hφ) := by
  intro Y Z x hY hZ _ v
  have hφY := (hφ.mdifferentiableAt (by simp)).clm_bundle_apply hY
  have hφZ := (hφ.mdifferentiableAt (by simp)).clm_bundle_apply hZ
  have hm := hcov.apply (Y := fun y => φ y (Y y)) (Z := fun y => φ y (Z y)) hφY hφZ v
  change (mfderiv I 𝓘(ℝ) (fun b => g.inner b (φ b (Y b)) (φ b (Z b))) x) v =
    g.inner x (φ x ((φ x).symm (cov (fun y => φ y (Y y)) x v))) (φ x (Z x)) +
    g.inner x (φ x (Y x))
      (φ x ((φ x).symm (cov (fun y => φ y (Z y)) x v)))
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using hm

end DifferentialGeometry
