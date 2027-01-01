/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.OriginalShape.FixedWindow

/-! The smooth intrinsic boundary of the particular level selected by coarea. -/
noncomputable section
open Set Metric Manifold Filter TopologicalSpace Topology
open scoped Topology ContDiff Manifold ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Metric.SplitCone DifferentialGeometry.Topology.Morse
  DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
local notation "E" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
local notation "I₄" => bodyMorseCoordinates 4
local notation "B₄" => modelWithCornersEuclideanHalfSpace 4
private local instance : Fact (Module.finrank ℝ E = 3+1) := ⟨by simp⟩
variable {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {Q : RoundSphereQuotient E 3} {g : SmoothRiemannianMetric (𝓡 4) M} {p : M}

/-- The original mark parametrizes the intrinsic smooth boundary at any specified middle
level. In particular this applies to the very same level as the curvature integral. -/
theorem IsBoundaryRadius.intrinsic_boundary_at [ConnectedSpace M]
    {e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞} {u : M → ℝ} {r : positiveRadius}
    (hu : IsBoundaryRadius Q g p e u) (he : roundShell Q (1 / 2) 2 ⊆ e.source)
    (hr : r.val ∈ Icc (23 / 16 : ℝ) (25 / 16)) :
    ∃ (hs : ContMDiff I₄ 𝓘(ℝ) ∞ u) (hR : ∀ x, u x = r.val → ¬ IsCriticalPointAt I₄ u x),
      letI := manifoldSublevelEuclideanChartedSpace (m := 3) I₄ u r.val hs hR
      letI := manifoldSublevelEuclidean_isManifold (m := 3) I₄ u r.val hs hR
      ∃ k : Q.Q ≃ₘ⟮𝓡 3, HasSmoothBoundary.boundaryModel B₄⟯
          BoundaryManifold B₄ (SublevelSpace u r.val),
        (∀ z, (k z).val.val = e (r,z)) ∧ ∀ x, k.symm x = (e.symm x.val.val).2 := by
  obtain ⟨_,_,_,_,hj,hj'⟩ := hu.domain hr he
  have hD := hu.exists_unit_derivative he
  have hr' : r.val ∈ Ioo (11/8:ℝ) (13/8) := ⟨by linarith [hr.1],by linarith [hr.2]⟩
  have hreg (x : M) (hx : u x = r.val) : ¬ IsCriticalPointAt (𝓡 4) u x := by
    obtain ⟨v,hv⟩ := hD x (hx ▸ hr')
    intro h
    change mfderiv (𝓡 4) 𝓘(ℝ) u x = 0 at h
    rw [h] at hv
    change (0 : ℝ) = 1 at hv
    exact zero_ne_one hv
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)
  have hs := contMDiff_bodyMorse_scalar hu.smooth
  have hR (x : M) (hx : u x = r.val) : ¬ IsCriticalPointAt I₄ u x := fun h =>
    hreg x hx ((isCriticalPointAt_transContinuousLinearEquiv_iff (𝓡 4) L u x).mp h)
  refine ⟨hs,hR,?_⟩
  let := manifoldSublevelEuclideanChartedSpace (m := 3) I₄ u r.val hs hR
  let := manifoldSublevelEuclidean_isManifold (m := 3) I₄ u r.val hs hR
  let := manifoldLevelSetChartedSpace (m := 3) I₄ u r.val hs hR
  obtain ⟨k,hk,hk'⟩ := hu.exists_level_diffeomorph hr' hj hj'.injective hreg L
  let d := manifoldSublevelBoundaryDiffeomorph (m := 3) I₄ u r.val hs hR
  exact ⟨k.trans d.symm,hk,fun x => hk' (d x)⟩

end DifferentialGeometry.FourManifold
