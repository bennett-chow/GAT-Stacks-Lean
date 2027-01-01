/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
/-
Chapter 18. Ricci Flow Stacks Project. Lean 4.35.0-rc3.
DifferentialGeometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Mathlib c55e6e786f49471c72fbddbec5415808896aec1e.
-/
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspP1.Ims05HC2ClosedIM6
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.NeckMiddleSphereNK
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DiskDistScaleIM6

set_option autoImplicit false
noncomputable section
namespace RicciFlow.Geometrization.HamiltonCuspDisk

/-- Express the stable-disk radius bound in units of the surgery neck radius. -/
theorem stable_radius_in_neck_units {h r : ℝ} (hh : 0 < h)
    (hstable : r ≤ 2 * Real.pi * Real.sqrt (2 / (3 * (1 / (2 * h ^ 2))))) :
    r ≤ (4 * Real.pi / Real.sqrt 3) * h ∧ r < 8 * h := by
  have heq : 2 / (3 * (1 / (2 * h ^ 2))) = 4 * h ^ 2 / 3 := by field_simp; norm_num
  rw [heq, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    Real.sqrt_sq hh.le, show Real.sqrt 4 = 2 by norm_num] at hstable
  have hscale : r ≤ 4 * Real.pi / Real.sqrt 3 * h :=
    hstable.trans_eq (by ring)
  have hs : (8 / 5 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hc : 4 * Real.pi / Real.sqrt 3 < 8 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [Real.pi_lt_d2]
  exact ⟨hscale, hscale.trans_lt (mul_lt_mul_of_pos_right hc hh)⟩

end RicciFlow.Geometrization.HamiltonCuspDisk

set_option autoImplicit false
noncomputable section
open Set Filter Function Manifold TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.MinimalSurface
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology GC.Endpoint GC.LongTime GC.LongTime.CuspP1
open scoped ContDiff Manifold Topology ENNReal

namespace RicciFlow.Geometrization.HamiltonCuspDisk
universe u
variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : GC.Interface.RawSurgery P g}

/-- The quantitative neck obstruction on a genuine cutoff slice. Distances
here are intrinsic distances in the immersed disk. The curvature lower bound
is local to the indicated intrinsic ball. -/
theorem intrinsic_neck_ball_radius (t : ℝ) (U : Opens (postStage F.observation t).Carrier)
    (G : SmoothRiemannianMetric (𝓡 3) U) (γ : freeLoop U) (q : C(closedDisk, U))
    (W : Set (postStage F.observation t).Carrier)
    (hemb : IsSmoothEmbeddedLoop (E := EuclideanSpace ℝ (Fin 3)) γ) (hMor : IsMorreyDisk G γ q)
    (hloc : ∀ z : closedDisk, ∀ᶠ y : U in 𝓝 (q z),
      G.inner y = ((postMetric F.observation t).restrictOpen U).inner y)
    (himm : ∀ Q : ℂ → U, SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) q Q →
      ∀ z ∈ Metric.ball (0 : ℂ) 1, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) Q z))
    {h r : ℝ} (hh : 0 < h) (hr : 0 < r) {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1) :
    let w := (⟨Subtype.val, continuous_subtype_val⟩ : C(U, (postStage F.observation t).Carrier)).comp q
    let intrinsic := diskEDist_NK (postMetric F.observation t) w z₀
    range w ⊆ W → (∀ z : closedDisk, ‖(z : ℂ)‖ < 1 → w z ∈ interior W) →
    IsCompact {z : ℂ | z ∈ Metric.ball (0 : ℂ) 1 ∧ intrinsic z ≤ ENNReal.ofReal r} →
    (∃ z ∈ Metric.ball (0 : ℂ) 1, intrinsic z = ENNReal.ofReal r) →
    (∀ z ∈ Metric.ball (0 : ℂ) 1, intrinsic z ≤ ENNReal.ofReal r → ∀ᶠ y in 𝓝 z,
      1 / (2 * h ^ 2) ≤ metricScalarAt (postMetric F.observation t) (diskExtension w y)) →
    r ≤ (4 * Real.pi / Real.sqrt 3) * h ∧ r < 8 * h := by
  intro w intrinsic hW hint hcompact hattain hscalar
  apply stable_radius_in_neck_units hh
  exact ims05_radius_bound_HC2_closed_IM6 t U G γ q W hemb hMor hloc hW hint himm
    (by positivity) z₀ r hz₀ hr hcompact hattain hscalar

end RicciFlow.Geometrization.HamiltonCuspDisk

set_option autoImplicit false
noncomputable section
open Set Filter Function Manifold TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.MinimalSurface
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology GC.Endpoint GC.LongTime GC.LongTime.CuspP1
open scoped ContDiff Manifold Topology ENNReal

namespace RicciFlow.Geometrization.HamiltonCuspDisk
universe u
variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : GC.Interface.RawSurgery P g}

/-- A geometric cutoff band separates the entire area-minimizing disk from its
middle level. The smoothness and scalar and gradient estimates are in neck
units; no intrinsic ball or upper bound for the disk radius is assumed. -/
theorem morrey_disk_avoids_neck_middle (t : ℝ) (U : Opens (postStage F.observation t).Carrier)
    (G : SmoothRiemannianMetric (𝓡 3) U) (γ : freeLoop U) (q : C(closedDisk, U))
    (hemb : IsSmoothEmbeddedLoop (E := EuclideanSpace ℝ (Fin 3)) γ)
    (hMor : IsMorreyDisk G γ q)
    (hloc : ∀ z : closedDisk, ∀ᶠ y : U in 𝓝 (q z),
      G.inner y = ((postMetric F.observation t).restrictOpen U).inner y)
    (himm : ∀ Q : ℂ → U, SmoothDiskExtension (E := EuclideanSpace ℝ (Fin 3)) q Q →
      ∀ z ∈ Metric.ball (0 : ℂ) 1, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) Q z))
    {h : ℝ} (hh : 0 < h) (N : Opens (postStage F.observation t).Carrier)
    (Z : (postStage F.observation t).Carrier → ℝ) :
    let w := (⟨Subtype.val, continuous_subtype_val⟩ : C(U, (postStage F.observation t).Carrier)).comp q
    let g' := scaleMetric ((h ^ 2)⁻¹) (by positivity) (postMetric F.observation t)
    let band := {p | p ∈ N ∧ |Z p| < 20}
    ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) 1 Z N → closure band ⊆ N →
    (∀ p ∈ band, ∀ v : TangentSpace (𝓡 3) p,
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) Z p v) ^ 2 ≤ 4 * g'.inner p v v) →
    (∀ p ∈ band, 1 / 2 ≤ metricScalarAt g' p) →
    (∀ θ : loopCircle, diskTrace w θ ∉ closure band) →
    ∀ z : closedDisk, ¬ (w z ∈ N ∧ Z (w z) = 0) := by
  intro w g' band hZ hclosed hgradient hscalar hboundary
  apply not_mem_middle_sphere_of_stability_bound_NK g'
    (diskSmoothInterior_comp_val_IM6 (E := EuclideanSpace ℝ (Fin 3)) hMor.smoothInterior)
    N.isOpen hZ hclosed (fun p hp hZp => hgradient p ⟨hp, hZp⟩)
    (fun p hp hZp => hscalar p ⟨hp, hZp⟩) hboundary
  apply ims05_radius_bound_scale_IM6 ((h ^ 2)⁻¹) (by positivity) (postMetric F.observation t)
      (σ := 1 / 2) (hσ := by norm_num)
  intro σ hσ
  exact ims05_radius_bound_HC2_closed_IM6 t U G γ q Set.univ hemb hMor hloc (subset_univ _)
    (by simp) himm hσ

end RicciFlow.Geometrization.HamiltonCuspDisk

open RicciFlow.Geometrization.HamiltonCuspDisk
#print axioms GC.LongTime.CuspP1.ims05_radius_bound_HC2_closed_IM6
#print axioms GC.LongTime.not_mem_middle_sphere_of_stability_bound_NK
#print axioms stable_radius_in_neck_units
#print axioms intrinsic_neck_ball_radius
#print axioms morrey_disk_avoids_neck_middle
