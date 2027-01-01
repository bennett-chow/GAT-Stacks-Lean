/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.ConeExclusion.LinkGeometry.ConeMetric
import DifferentialGeometry.Geometry.Submanifold.Gauss
import DifferentialGeometry.Topology.Manifold.OpenSubtype

/-! The chart tangent frame splits into the coordinate radius and the angular chart frame. -/
noncomputable section
open Manifold Set
open scoped Manifold ContDiff
namespace Metric.SplitCone
open DifferentialGeometry Geometry Geometry.Connection Geometry.Operator
variable {Z : Type*} [TopologicalSpace Z]
local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "𝓣" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 2)
variable [ChartedSpace V Z] [IsManifold (𝓡 2) ∞ Z]

omit [IsManifold (𝓡 2) ∞ Z] in
theorem transverse_extChartAt (p x : positiveRadius × Z) :
    extChartAt 𝓣 p x = (x.1.val, extChartAt (𝓡 2) p.2 x.2) := by
  rw [extChartAt_prod]
  rfl

theorem transverse_trivToE (p x : positiveRadius × Z)
    (hx : x.2 ∈ (chartAt V p.2).source) (v : TangentSpace 𝓣 x) :
    trivToE (I := 𝓣) p x v = (v.1, trivToE (I := 𝓡 2) p.2 x.2 v.2) := by
  have hs : x ∈ (chartAt (ModelProd ℝ V) p).source := ⟨⟨mem_univ _, mem_univ _⟩, hx⟩
  have he : (extChartAt 𝓣 p : positiveRadius × Z → ℝ × V) =
      Prod.map Subtype.val (extChartAt (𝓡 2) p.2) := funext (transverse_extChartAt p)
  rw [trivToE, TangentBundle.continuousLinearMapAt_trivializationAt hs, he]
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  rw [mfderiv_prodMap (contMDiff_subtype_val.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0))
    (mdifferentiableAt_extChartAt hx)]
  rw [trivToE, TangentBundle.continuousLinearMapAt_trivializationAt hx]
  exact Prod.ext (mfderiv_subtype_val_apply positiveRadius x.1 v.1) rfl

theorem transverse_trivFromE (p x : positiveRadius × Z)
    (hx : x.2 ∈ (chartAt V p.2).source) (v : ℝ × V) :
    trivFromE (I := 𝓣) p x v = (v.1, trivFromE (I := 𝓡 2) p.2 x.2 v.2) := by
  have hs : x ∈ (trivializationAt (ℝ × V) (TangentSpace 𝓣) p).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact ⟨⟨mem_univ _, mem_univ _⟩, hx⟩
  have hz : x.2 ∈ (trivializationAt V (TangentSpace (𝓡 2)) p.2).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet]
  let w := trivFromE (I := 𝓣) p x v
  have hp : (w.1, trivToE (I := 𝓡 2) p.2 x.2 w.2) = v :=
    (transverse_trivToE p x hx w).symm.trans (trivToE_trivFromE (I := 𝓣) p hs v)
  change (w : ℝ × V) = _
  apply Prod.ext
  · have h := congrArg Prod.fst hp
    exact h
  · exact (trivFromE_trivToE (I := 𝓡 2) p.2 hz w.2).symm.trans
      (congrArg (trivFromE (I := 𝓡 2) p.2 x.2) (congrArg Prod.snd hp))

end Metric.SplitCone
