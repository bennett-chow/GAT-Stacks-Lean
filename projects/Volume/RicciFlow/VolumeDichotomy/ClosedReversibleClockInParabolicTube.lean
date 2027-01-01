/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.Spacetime.OpenParabolic

/-! # Short physical clock paths in both directions inside an unscathed tube -/
noncomputable section
open Set RicciFlow.Geometry
namespace RicciFlow.VolumeDichotomy

/-- The actual center clock in an open unscathed tube reaches every admitted time
in the open window and returns along the same worldline to its starting point.
Its entire intervening segment lies in the tube. -/
theorem reversible_clock_inside_unscathed_tube {I : Set ℝ} {X : Type*} [TopologicalSpace X]
    (M : RicciFlowSpacetime I X) (x : X) {r a b : ℝ} (rp : 0 < r)
    (ap : 0 < a) (bp : 0 < b) (safe : M.IsOpenUnscathed x r a b)
    {q : ℝ} (window : q ∈ Ioo (M.time x - a) (M.time x + b)) (admit : q ∈ I) :
    let y := M.survivalPoint x q
    M.SurvivesTo x q y ∧ M.SurvivesTo y (M.time x) x ∧
      ∀ t ∈ uIcc (M.time x) q, M.survivalPoint x t ∈ M.openParabolicNbhd x r a b := by
  intro y
  have self := M.mem_sliceBall_self (x := x) rp
  have reached := M.survivesTo_survivalPoint (safe.2 x self ⟨window,admit⟩)
  refine ⟨reached,?_,?_⟩
  · have clock : M.time y = q := reached.time_eq
    obtain ⟨γ,hγ,start,finish⟩ := reached
    exact ⟨γ,by rwa [clock,uIcc_comm],by rwa [clock],start⟩
  · intro t ht
    have original : M.time x ∈ Ioo (M.time x-a) (M.time x+b) :=
      ⟨sub_lt_self _ ap,lt_add_of_pos_right _ bp⟩
    have h := ordConnected_Ioo.uIcc_subset original window ht
    obtain ⟨γ,hγ,start,_⟩ := reached
    have subseg : uIcc (M.time x) t ⊆ uIcc (M.time x) q :=
      ordConnected_uIcc.uIcc_subset left_mem_uIcc ht
    have path : M.SurvivesTo x t (γ t) := ⟨γ,hγ.mono subseg,start,rfl⟩
    rw [path.survivalPoint_eq]
    refine ⟨M.mem_parabolicNbhd.mpr ⟨x,self,t,⟨h.1.le,h.2.le⟩,path⟩,?_⟩
    change M.time (γ t) ∈ Ioo (M.time x-a) (M.time x+b)
    rw [path.time_eq]
    exact h

end RicciFlow.VolumeDichotomy
