/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ConeLimit.PolarSpeeds
import DifferentialGeometry.Geometry.Metric.Distance.Differential

/-! The actual metric in polar coordinates, including all cross terms. -/
noncomputable section
open Metric Manifold Set Filter Bundle
open scoped ContDiff Manifold Topology InnerProductSpace
namespace Metric.SplitCone.SmoothAngularLink
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
variable {d k n : ℕ} {Z : Type*} [MetricSpace Z] [CompactSpace Z]
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
local notation "D" => ((Euc k × positiveRadius) × Z)
local notation "𝓑" => ModelWithCorners.prod (𝓡 k) 𝓘(ℝ)
local notation "𝓟" => ModelWithCorners.prod 𝓑 (𝓡 d)

set_option backward.isDefEq.respectTransparency false in
/-- The differential of polar coordinates preserves the exact cone quadratic form. -/
theorem inner_polarPoint_self (S : SmoothAngularLink n k d Z) [NeZero (Module.finrank ℝ (Euc n))]
    (p : D) :
    letI := S.regionAtlas
    letI := S.linkAtlas
    letI := S.regionManifold
    letI := S.linkManifold
    ∀ v : TangentSpace 𝓟 p, let V := mfderiv 𝓟 (𝓡 n) polarPoint p v
      S.regionMetric.inner (polarPoint p) V V = ‖v.1.1‖ ^ 2 + v.1.2 ^ 2 +
        p.1.2.val ^ 2 * S.linkMetric.inner p.2 v.2 v.2 := by
  let := S.regionAtlas
  let := S.linkAtlas
  let := S.regionManifold
  let := S.linkManifold
  intro v
  obtain ⟨γ, hγ, _, hvel⟩ := exists_contMDiff_curve_with_velocity_range_subset
    (I := 𝓟) (x := p) BoundarylessManifold.isInteriorPoint v (U := univ) univ_mem
  have h₀ : γ 0 = p := congrArg TotalSpace.proj hvel
  have hv : (mfderiv 𝓘(ℝ) 𝓟 γ 0 1 : (Euc k × ℝ) × Euc d) = v :=
    congrArg (fun t : TangentBundle 𝓟 D => (t.snd : (Euc k × ℝ) × Euc d)) hvel
  have hγd := hγ.mdifferentiable (by simp) 0
  have hd := ((S.contMDiff_polarPoint (γ 0)).mdifferentiableAt (by simp))
  have hX := mfderiv_comp_apply 0 hd hγd (1 : ℝ)
  have hZ := mfderiv_comp_apply 0 (mdifferentiableAt_snd (I := 𝓑) (I' := 𝓡 d)) hγd (1 : ℝ)
  rw [mfderiv_snd] at hZ
  have hf := mfderiv_comp_apply 0 (mdifferentiableAt_fst (I := 𝓑) (I' := 𝓡 d)) hγd (1 : ℝ)
  rw [mfderiv_fst] at hf
  have hg := mdifferentiableAt_fst.comp 0 hγd
  have hA := mfderiv_comp_apply 0 (mdifferentiableAt_fst (I := 𝓡 k) (I' := 𝓘(ℝ))) hg (1 : ℝ)
  rw [mfderiv_fst] at hA
  have hR := mfderiv_comp_apply 0 (mdifferentiableAt_snd (I := 𝓡 k) (I' := 𝓘(ℝ))) hg (1 : ℝ)
  rw [mfderiv_snd] at hR
  have hV := mfderiv_comp_apply 0
    ((contMDiff_subtype_val (I := 𝓘(ℝ)) (U := positiveRadius) (n := ∞)).mdifferentiableAt
      (by simp)) (mdifferentiableAt_snd.comp 0 hg) (1 : ℝ)
  rw [mfderiv_subtype_val] at hV
  change mfderiv 𝓘(ℝ) 𝓑 (Prod.fst ∘ γ) 0 1 = (mfderiv 𝓘(ℝ) 𝓟 γ 0 1).1 at hf
  change mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun t => (γ t).1.2) 0 1 =
    (mfderiv 𝓘(ℝ) 𝓑 (Prod.fst ∘ γ) 0 1).2 at hR
  have ha : deriv (fun t => (γ t).1.1) 0 = v.1.1 := by
    rw [mfderiv_eq_fderiv] at hA
    change fderiv ℝ (fun t => (γ t).1.1) 0 1 = (mfderiv 𝓘(ℝ) 𝓑 (Prod.fst ∘ γ) 0 1).1 at hA
    rwa [fderiv_apply_one_eq_deriv, hf, hv] at hA
  have hr : deriv (fun t => (γ t).1.2.val) 0 = v.1.2 := by
    rw [mfderiv_eq_fderiv] at hV
    change fderiv ℝ (fun t => (γ t).1.2.val) 0 1 =
      mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun t => (γ t).1.2) 0 1 at hV
    rwa [fderiv_apply_one_eq_deriv, hR, hf, hv] at hV
  have h := S.polar_curve_energy γ hγd
  dsimp only at h
  change mfderiv 𝓘(ℝ) (𝓡 d) (fun t => (γ t).2) 0 1 = (mfderiv 𝓘(ℝ) 𝓟 γ 0 1).2 at hZ
  erw [hX, ha, hr, hZ] at h
  subst p
  simpa only [Function.comp_apply, hv] using! h

set_option backward.isDefEq.respectTransparency false in
/-- The complete bilinear angular-radial-horizontal form of the actual region metric. -/
theorem inner_polarPoint (S : SmoothAngularLink n k d Z) [NeZero (Module.finrank ℝ (Euc n))]
    (p : D) :
    letI := S.regionAtlas
    letI := S.linkAtlas
    letI := S.regionManifold
    letI := S.linkManifold
    ∀ v w : TangentSpace 𝓟 p,
      S.regionMetric.inner (polarPoint p) (mfderiv 𝓟 (𝓡 n) polarPoint p v)
        (mfderiv 𝓟 (𝓡 n) polarPoint p w) =
          ⟪v.1.1, w.1.1⟫_ℝ + v.1.2 * w.1.2 + p.1.2.val ^ 2 * S.linkMetric.inner p.2 v.2 w.2 := by
  let := S.regionAtlas
  let := S.linkAtlas
  let := S.regionManifold
  let := S.linkManifold
  intro v w
  have H := S.inner_polarPoint_self p (v + w)
  rw [show (v + w).1.1 = v.1.1 + w.1.1 from rfl,
    show (v + w).1.2 = v.1.2 + w.1.2 from rfl, show (v + w).2 = v.2 + w.2 from rfl] at H
  have hsum : S.linkMetric.inner p.2 (v.2 + w.2) (v.2 + w.2) =
      S.linkMetric.inner p.2 v.2 v.2 + S.linkMetric.inner p.2 v.2 w.2 +
        (S.linkMetric.inner p.2 v.2 w.2 + S.linkMetric.inner p.2 w.2 w.2) := by
    simp only [map_add, add_apply, S.linkMetric.symm p.2 w.2 v.2]
  rw [hsum] at H
  simp only [map_add, add_apply,
    S.regionMetric.symm (polarPoint p) (mfderiv 𝓟 (𝓡 n) polarPoint p w) _,
    norm_add_sq_real] at H
  nlinarith only [H, S.inner_polarPoint_self p v, S.inner_polarPoint_self p w]

end Metric.SplitCone.SmoothAngularLink
