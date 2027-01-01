/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.BoundaryDomain.Original
import DifferentialGeometry.Geometry.Boundary.SublevelMetric

/-! The actual boundary marking is a diffeomorphism onto the regular level set. -/
noncomputable section
open Set Metric Manifold Filter TopologicalSpace Topology
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Metric.SplitCone DifferentialGeometry.Topology.Morse
local notation "E" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
private local instance : Fact (Module.finrank ℝ E = 3+1) := ⟨by simp⟩
variable {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]
  {Q : RoundSphereQuotient E 3} {g : SmoothRiemannianMetric (𝓡 4) M} {p : M}
  {e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞} {u : M → ℝ}

/-- All points of an interior level lie in the actual shell target and the inverse
marking has the specified radius. -/
theorem IsBoundaryRadius.level_inverse {r : positiveRadius}
    (H : IsBoundaryRadius Q g p e u) (hr : r.val ∈ Ioo (11 / 8 : ℝ) (13 / 8))
    {x : M} (hx : u x = r.val) : x ∈ e.target ∧ (e.symm x).1 = r := by
  let d := (riemannianEDistOf g x p).toReal
  have h₁ : 9/8 ≤ d := by
    by_contra! h
    have hd := H.inside x h.le
    linarith [hr.1]
  have h₂ : d ≤ 15/8 := by
    by_contra! h
    have hd := H.outside x h.le
    linarith [hr.2]
  obtain ⟨ht,_,h⟩ := H.original x ⟨h₁,h₂⟩
  exact ⟨ht,Subtype.ext ((collarRadiusProfile_compare hr _).2.mp (h.symm.trans hx))⟩

/-- The marked angular map gives a smooth equivalence onto the canonical regular-level
atlas. Its inverse is exactly the angular coordinate in the original shell chart. -/
theorem IsBoundaryRadius.exists_level_diffeomorph {r : positiveRadius}
    (H : IsBoundaryRadius Q g p e u) (hr : r.val ∈ Ioo (11 / 8 : ℝ) (13 / 8))
    (hj : ContMDiff (𝓡 3) (𝓡 4) ∞ (fun z : Q.Q => e (r,z)))
    (hinj : Function.Injective (fun z : Q.Q => e (r,z)))
    (hreg : ∀ x, u x = r.val → ¬ IsCriticalPointAt (𝓡 4) u x)
    (L : E ≃L[ℝ] MorseModel 4) [((𝓡 4).transContinuousLinearEquiv L).Boundaryless] :
    let I := (𝓡 4).transContinuousLinearEquiv L
    let hs := L.contMDiff_transContinuousLinearEquiv_left.mpr H.smooth
    let hR := fun x hx hc => hreg x hx ((isCriticalPointAt_transContinuousLinearEquiv_iff
      (𝓡 4) L u x).mp hc)
    letI := manifoldLevelSetChartedSpace (m := 3) I u r.val hs hR
    ∃ k : Q.Q ≃ₘ⟮𝓡 3, 𝓘(ℝ, MorseModel 3)⟯ LevelSetSpace u r.val,
      (∀ z, (k z).val = e (r,z)) ∧ ∀ x, k.symm x = (e.symm x.val).2 := by
  dsimp only
  let I := (𝓡 4).transContinuousLinearEquiv L
  have hs : ContMDiff I 𝓘(ℝ) ∞ u := L.contMDiff_transContinuousLinearEquiv_left.mpr H.smooth
  have hR (x : M) (hx : u x = r.val) : ¬ IsCriticalPointAt I u x := fun hc =>
    hreg x hx ((isCriticalPointAt_transContinuousLinearEquiv_iff (𝓡 4) L u x).mp hc)
  let := manifoldLevelSetChartedSpace (m := 3) I u r.val hs hR
  let j (z : Q.Q) := e (r,z)
  have hval (z : Q.Q) : u (j z) = r.val := by
    have hh : j z ∈ range j := mem_range_self _
    rwa [← H.level_eq hr] at hh
  let a (z : Q.Q) : LevelSetSpace u r.val := ⟨j z,hval z⟩
  let b (x : LevelSetSpace u r.val) := (e.symm x.val).2
  have hab (x : LevelSetSpace u r.val) : j (b x) = x.val := by
    obtain ⟨ht,ht'⟩ := H.level_inverse hr x.property
    change e (r,(e.symm x.val).2) = x.val
    have hpair : (r,(e.symm x.val).2) = e.symm x.val := Prod.ext ht'.symm rfl
    exact (congrArg (fun t : positiveRadius × Q.Q => e t) hpair).trans (e.right_inv ht)
  have ha : ContMDiff (𝓡 3) 𝓘(ℝ, MorseModel 3) ∞ a := contMDiff_levelSet_factor I u r.val hs hR
    j (L.contMDiff_transContinuousLinearEquiv_right.mpr hj) hval
  have hinc : ContMDiff 𝓘(ℝ, MorseModel 3) (𝓡 4) ∞
      (Subtype.val : LevelSetSpace u r.val → M) :=
    L.contMDiff_transContinuousLinearEquiv_right.mp (contMDiff_levelSetInclusion I u r.val hs hR)
  have hb : ContMDiff 𝓘(ℝ, MorseModel 3) (𝓡 3) ∞ b := by
    intro x
    have ht := (H.level_inverse hr x.property).1
    exact (contMDiffAt_snd.comp x ((e.symm.contMDiffOn_toFun.contMDiffAt
      (e.open_target.mem_nhds ht)).comp x (hinc x)))
  exact ⟨{ toFun := a, invFun := b, left_inv := fun z => hinj (hab (a z)),
           right_inv := fun x => Subtype.ext (hab x), contMDiff_toFun := ha,
           contMDiff_invFun := hb }, fun _ => rfl, fun _ => rfl⟩

end DifferentialGeometry.FourManifold
