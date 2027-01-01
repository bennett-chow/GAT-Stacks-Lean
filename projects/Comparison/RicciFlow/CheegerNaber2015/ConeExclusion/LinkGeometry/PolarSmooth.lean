/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.ConeExclusion.LinkGeometry.ManifoldTests
import RicciFlow.CheegerNaber2015.ConeExclusion.LinkGeometry.PolarSpace

/-! Joint smoothness in the angular, horizontal and radial variables of the actual cone. -/
noncomputable section
open Metric Manifold Set Filter
open scoped ContDiff Manifold Topology
namespace Metric.SplitCone.SmoothSurfaceLink
open DifferentialGeometry
variable {k n : ℕ} {Z : Type*} [MetricSpace Z] [CompactSpace Z]
local notation "U" => positiveRegion k Z
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
local notation "D" => ((Euc k × positiveRadius) × Z)
local notation "𝓟" => ModelWithCorners.prod (ModelWithCorners.prod (𝓡 k) 𝓘(ℝ)) (𝓡 2)

/-- The angular atlas formed by the actual unit level makes the global polar map smooth
jointly in all variables. Only the smooth unit chord to near angular landmarks is needed. -/
theorem contMDiff_polarPoint (S : SmoothSurfaceLink n k Z)
    [NeZero (Module.finrank ℝ (Euc n))] :
    letI := S.regionAtlas
    letI := S.linkAtlas
    ContMDiff 𝓟 (𝓡 n) ∞ (polarPoint (k := k) (Z := Z)) := by
  let := S.regionAtlas
  let := S.linkAtlas
  let := S.regionManifold
  let := S.linkManifold
  intro p
  apply S.contMDiffAt_of_sq_dist continuous_polarPoint.continuousAt
  let E : D ≃ₜ U := polarHomeomorph
  have hL : Tendsto (fun a : U => (E.symm a).2) (𝓝 (polarPoint p)) (𝓝 p.2) := by
    have h := (continuous_snd.comp E.symm.continuous).tendsto (E p)
    change Tendsto (Prod.snd ∘ E.symm) (𝓝 (E p)) (𝓝 p.2)
    simpa only [Function.comp_apply, Homeomorph.symm_apply_apply] using h
  filter_upwards [hL (S.eventually_contMDiffAt_unitChord p.2)] with a ha
  let q := E.symm a
  have hq : polarPoint q = a := E.apply_symm_apply a
  have hc : ContMDiffAt (𝓡 2) 𝓘(ℝ) ∞ (fun z => dist (unitSection k z) (unitSection k q.2) ^ 2)
      p.2 := ha
  have hR : ContMDiff 𝓟 𝓘(ℝ) ∞ (fun x : D => x.1.2.val) :=
    contMDiff_subtype_val.comp (contMDiff_snd.comp contMDiff_fst)
  have hA : ContMDiff 𝓟 (𝓡 k) ∞ (fun x : D => x.1.1 - q.1.1) :=
    (contMDiff_fst.comp contMDiff_fst).sub contMDiff_const
  have hD : ContMDiffAt 𝓟 𝓘(ℝ) ∞ (fun x : D => dist x.1.1 q.1.1 ^ 2) p := by
    simpa only [dist_eq_norm, Function.comp_def] using ((contDiff_norm_sq ℝ).contMDiff.comp hA p)
  have hr := ((hR.sub (contMDiff_const (c := q.1.2.val))).pow 2).contMDiffAt (x := p)
  have hcos := hc.comp p (contMDiffAt_snd (I := (𝓡 k).prod 𝓘(ℝ)) (J := 𝓡 2))
  have H := (hD.add hr).add ((hR.contMDiffAt.mul (contMDiffAt_const (c := q.1.2.val))).mul hcos)
  apply H.congr_of_eventuallyEq
  filter_upwards with x
  rw [← hq]
  exact polarPoint_dist_sq x q

end Metric.SplitCone.SmoothSurfaceLink
