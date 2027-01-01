/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOrdinaryKernelConcentratingTests

/-! # Realizing a regular spatial path at its physical times -/
noncomputable section
open Set Filter Bamler Bamler.MetricFlow
open scoped Topology
namespace RicciFlow.VolumeDichotomy
universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- The spacetime lift of a regular spatial path is continuous on its original
time interval and has the prescribed point at every physical time there. -/
theorem closedRegularChart_exists_spacetime_lift (A : F.RegularChart) (γ : ℝ → A.Carrier)
    {J : Set ℝ} (within : J ⊆ A.times) (cont : ContinuousOn γ J) (p : F.SpaceTime) :
    ∃ X : ℝ → F.SpaceTime, ContinuousOn X J ∧
      ∀ t (ht : t ∈ J), X t = A.toSpaceTime (γ t,⟨t,within ht⟩) := by
  classical
  let X (t : ℝ) := if ht : t ∈ J then A.toSpaceTime (γ t,⟨t,within ht⟩) else p
  have eqn (t : ℝ) (ht : t ∈ J) : X t = _ := dite_eq_left ht
  refine ⟨X,continuousOn_iff_continuous_domRestrict.mpr ?_,eqn⟩
  let T (t : J) : A.times := ⟨t.val,within t.property⟩
  have cT : Continuous T := continuous_subtype_val.subtype_mk _
  exact (A.isOpenEmbedding_toSpaceTime.continuous.comp
    ((continuousOn_iff_continuous_domRestrict.mp cont).prodMk cT)).congr fun t => (eqn t t.2).symm

end RicciFlow.VolumeDichotomy
