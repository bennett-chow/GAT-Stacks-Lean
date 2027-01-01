/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.RadialConnected.Limit
import RicciFlow.CheegerNaber2015.FourManifold.RadialLink.Projection

/-! The unit link of a genuine fixed-window radial limit has at most one component. -/
noncomputable section
open Set Manifold MeasureTheory Metric Filter Function TopologicalSpace
open scoped Topology ContDiff Manifold ENNReal
namespace DifferentialGeometry.FourManifold
variable {Y : Type*} [MetricSpace Y] [ProperSpace Y] {b : Y}

/-- A continuous sign on the unit link pulls back to a continuous sign on the enclosing
annulus. Its constancy on one full interior sphere forces its constancy on the entire link. -/
theorem SmoothRadialRegion.preconnected_link_of_sphere (S : SmoothRadialRegion b)
    {l r : ℝ} (hl : 0 < l) (hr : r ∈ Icc l (1 / 4 : ℝ))
    (h : ∀ f : Y → Bool, ContinuousOn f {x | dist x b ∈ Icc (l / 8) 1} →
      ∀ x, dist x b = r → ∀ y, dist y b = r → f x = f y) :
    PreconnectedSpace (radialUnitLink b) := by
  classical
  let a := l/16
  have ha : 0 < a := by dsimp [a]; positivity
  have ha₁ : a < 1 := by dsimp [a]; linarith [hr.1,hr.2]
  obtain ⟨P,hP,_,honto⟩ := S.exists_unitLink_retraction ha ha₁ (by norm_num : (1:ℝ) < 2)
    (by norm_num)
  let T := {y : Y | dist y b ∈ Icc (l/8) 1}
  let j (y : T) : radialShell b a 2 :=
    ⟨⟨y.val,⟨by linarith [y.property.1],by linarith [y.property.2]⟩⟩,
      ⟨by change a < dist y.val b; dsimp [a]; linarith [y.property.1],
       by change dist y.val b < 2; linarith [y.property.2]⟩⟩
  have hj : Continuous j := (continuous_subtype_val.subtype_mk _).subtype_mk _
  apply preconnectedSpace_of_forall_constant
  intro c hc z w
  let f (y : Y) : Bool := if hy : y ∈ T then c (P (j ⟨y,hy⟩)) else false
  have he (y : T) : f y.val = c (P (j y)) := dite_eq_left y.property
  have hfc : ContinuousOn f T := continuousOn_iff_continuous_domRestrict.mpr
    ((hc.comp (hP.comp hj)).congr fun y => (he y).symm)
  have hr' : r ∈ Ioo a 2 := ⟨by dsimp [a]; linarith [hr.1],by linarith [hr.2]⟩
  have hT {y : Y} (hy : dist y b = r) : y ∈ T :=
    ⟨by linarith [hr.1],by linarith [hr.2]⟩
  obtain ⟨x,hx,hxz⟩ := honto r hr' z
  obtain ⟨y,hy,hyw⟩ := honto r hr' w
  have hx' : dist x.val.val b = r := hx
  have hy' : dist y.val.val b = r := hy
  have h1 : f x.val.val = c z := (he ⟨x.val.val,hT hx'⟩).trans (congrArg c hxz)
  have h2 : f y.val.val = c w := (he ⟨y.val.val,hT hy'⟩).trans (congrArg c hyw)
  exact h1.symm.trans ((h f hfc _ hx' _ hy').trans h2)

end DifferentialGeometry.FourManifold
