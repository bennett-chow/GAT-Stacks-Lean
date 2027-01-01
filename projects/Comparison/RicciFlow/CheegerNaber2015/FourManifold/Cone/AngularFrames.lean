/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.Cone.Metric
import DifferentialGeometry.Geometry.Submanifold.Gauss
import DifferentialGeometry.Topology.Manifold.OpenSubtype

/-! The chart tangent frame splits into the coordinate radius and the angular chart frame. -/
noncomputable section
open Manifold Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.FourManifold
open Metric.SplitCone DifferentialGeometry.Geometry Geometry.Connection Geometry.Operator
local notation:max "Euc" d:arg => EuclideanSpace ℝ (Fin d)
local notation:max "ConeModel" d:arg => ModelWithCorners.prod 𝓘(ℝ) (𝓡 d)
variable {m : ℕ} {Z : Type*} [TopologicalSpace Z]
variable [ChartedSpace (Euc m) Z] [IsManifold (𝓡 m) ∞ Z]

omit [IsManifold (𝓡 m) ∞ Z] in
theorem positiveCone_extChartAt (p x : positiveRadius × Z) :
    extChartAt (ConeModel m) p x = (x.1.val, extChartAt (𝓡 m) p.2 x.2) := by
  rw [extChartAt_prod]
  rfl

theorem positiveCone_trivToE (p x : positiveRadius × Z)
    (hx : x.2 ∈ (chartAt (Euc m) p.2).source) (v : TangentSpace (ConeModel m) x) :
    trivToE (I := (ConeModel m)) p x v = (v.1, trivToE (I := 𝓡 m) p.2 x.2 v.2) := by
  have hs : x ∈ (chartAt (ModelProd ℝ (Euc m)) p).source := ⟨⟨mem_univ _, mem_univ _⟩, hx⟩
  have he : (extChartAt (ConeModel m) p : positiveRadius × Z → ℝ × (Euc m)) =
      Prod.map Subtype.val (extChartAt (𝓡 m) p.2) := funext (positiveCone_extChartAt p)
  rw [trivToE, TangentBundle.continuousLinearMapAt_trivializationAt hs, he]
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  rw [mfderiv_prodMap (contMDiff_subtype_val.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0))
    (mdifferentiableAt_extChartAt hx)]
  rw [trivToE, TangentBundle.continuousLinearMapAt_trivializationAt hx]
  exact Prod.ext (mfderiv_subtype_val_apply positiveRadius x.1 v.1) rfl

theorem positiveCone_trivFromE (p x : positiveRadius × Z)
    (hx : x.2 ∈ (chartAt (Euc m) p.2).source) (v : ℝ × (Euc m)) :
    trivFromE (I := (ConeModel m)) p x v = (v.1, trivFromE (I := 𝓡 m) p.2 x.2 v.2) := by
  have hs : x ∈ (trivializationAt (ℝ × (Euc m)) (TangentSpace (ConeModel m)) p).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact ⟨⟨mem_univ _, mem_univ _⟩, hx⟩
  have hz : x.2 ∈ (trivializationAt (Euc m) (TangentSpace (𝓡 m)) p.2).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet]
  let w := trivFromE (I := (ConeModel m)) p x v
  have hp : (w.1, trivToE (I := 𝓡 m) p.2 x.2 w.2) = v :=
    (positiveCone_trivToE p x hx w).symm.trans (trivToE_trivFromE (I := (ConeModel m)) p hs v)
  change (w : ℝ × (Euc m)) = _
  apply Prod.ext
  · have h := congrArg Prod.fst hp
    exact h
  · exact (trivFromE_trivToE (I := 𝓡 m) p.2 hz w.2).symm.trans
      (congrArg (trivFromE (I := 𝓡 m) p.2 x.2) (congrArg Prod.snd hp))

end DifferentialGeometry.FourManifold
