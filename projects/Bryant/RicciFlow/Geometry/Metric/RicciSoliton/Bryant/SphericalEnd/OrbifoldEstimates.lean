/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Estimates
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Volume.SharpOrbifoldSublevel

/-! # The normalized spherical exterior and canonical volume on the original orbifold -/
noncomputable section
open Set Filter Manifold MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open BryantBlueprint
open scoped Topology Manifold ContDiff
namespace BryantOrbifold
variable {X : Type*} [MetricSpace X] {A : Atlas X} {g : RiemannianMetric A} {f : SmoothFunction A}
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- The scale, minimum and volume are on the original orbifold. Its local groups
are trivial, and a single smooth exterior realizes the sharp geometric estimates. -/
theorem CylindricalModel.sphericalEnd_with_sharp_estimates (H : CylindricalModel g f) :
    letI : CompleteSpace X := H.complete
    letI : ProperSpace X := properSpace_of_complete_chain_metric H.length
    (∀ x, A.Regular x) ∧ ∃ (p : X) (c : ℝ) (hc : 0 < c), (∀ x, f p ≤ f x) ∧
      (∀ x, g.scalar x + g.energy f x = c) ∧
      let h := g.rescale c hc
      let F := f.subConstant (f p)
      SolitonEquations h F ∧ IsProperMap (F : X → ℝ) ∧
        ∃ E : SphericalExterior h F, SharpSphericalEndEstimates E.chart ∧
          ∃ K ≥ (0 : ℝ), ∀ᶠ s : ℝ in atTop, h.volume.real {x | F x ≤ s} ≤ K * s^(5/2:ℝ) := by
  let : CompleteSpace X := H.complete
  let : ProperSpace X := properSpace_of_complete_chain_metric H.length
  let : LocallyCompactSpace A.regularOpen := ChartedSpace.locallyCompactSpace V _
  have hR := H.all_regular_of_round_tangent
  obtain ⟨p,c,hc,hp,he,_,D,hD⟩ :=
    (H.smoothModel_of_all_regular hR).sphericalEnd_with_sharp_estimates
  have hp₀ (x : X) : f p.val ≤ f x := hp ⟨x,hR x⟩
  have he₀ (x : X) : g.scalar x + g.energy f x = c := by
    let y : A.regularOpen := ⟨x,hR x⟩
    have hy := he y
    rw [hamiltonEnergy,g.regularScalar,← g.regularEnergy y] at hy
    exact hy
  let e₀ := smoothExteriorOfAllRegular (g := g) hR (a := f p.val - 1)
    (fun x => (sub_lt_self _ zero_lt_one).trans_le (hp₀ x))
  let e := e₀.rescaleAndShift hc (f p.val)
  let E : SphericalExterior (g.rescale c hc) (f.subConstant (f p.val)) :=
    { Space := A.regularOpen, exterior := e, chart := D,
      estimates := hD.toIntrinsicSphericalEndEstimates }
  obtain ⟨q,b,hb,hq,heq,hs,hpr,_⟩ := H.normalize_with_end H.sphericalEnd.some
  have hbc : b = c := (heq p.val).symm.trans (he₀ p.val)
  subst b
  have hfp : f q = f p.val := le_antisymm (hq p.val) (hp₀ q)
  rw [hfp] at hs hpr
  exact ⟨hR,p.val,c,hc,hp₀,he₀,hs,hpr,E,hD,E.sublevel_volume_five_halves hs hpr⟩

end BryantOrbifold
