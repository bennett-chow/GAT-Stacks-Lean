/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Spacetime.RegularPartDistance
import RicciFlow.Bamler.MetricFlow.ParabolicNeighborhood

/-! # Regular slice balls inside enlarged P-star neighborhoods

The actual metric-flow distance is bounded by the actual regular-slice distance.
Backward kernel contraction and the P-star triangle inequality therefore put a
regular slice ball inside the spatially enlarged P-star neighborhood, with the
same time parameters. This is the containment used in III `Lem_tdrrm_h`.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ENNReal NNReal
universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ} (F : MetricFlow.{u} I)

/-- A regular slice ball centered in P-star lies in the spatial enlargement,
without assuming equality of the ambient and intrinsic distances. -/
theorem regularPartSpacetime_sliceBall_subset_parabolicNeighborhood
    (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hc : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (x : F.SpaceTime) (y : F.regularPart) (A m p R : ℝ≥0)
    (hb : (x.time : ℝ) - m ∈ I) (hy : y.val ∈ F.parabolicNeighborhood x A m p hb) :
    (F.regularPartSpacetime hI hIn hc).sliceBall y R ⊆
      ((↑) : F.regularPart → F.SpaceTime) ⁻¹' F.parabolicNeighborhood x (A + R) m p hb := by
  rcases y with ⟨⟨s, a⟩, ha⟩
  intro z hz
  have hzs : z.val.time = s := Subtype.ext hz.1
  rcases z with ⟨⟨t, b⟩, hbr⟩
  dsimp only at hzs
  subst t
  have hd := hz.2
  change (F.regularPartSpacetime hI hIn hc).sliceEDist s
    ⟨⟨s, a⟩, ha⟩ ⟨⟨s, b⟩, hbr⟩ < ENNReal.ofReal R at hd
  rw [F.regularPartSpacetime_sliceEDist hI hIn hc s a b ha hbr] at hd
  have he : edist a b < (R : ℝ≥0∞) := by
    simpa only [ENNReal.ofReal_coe_nnreal] using (F.edist_le_regularSliceEDist a b).trans_lt hd
  have hzero : (⟨s, b⟩ : F.SpaceTime) ∈
      F.parabolicNeighborhood ⟨s, a⟩ R 0 0 (by simp) := by
    apply (F.mem_parabolicNeighborhood_zero_time_iff s a b R).mpr
    simpa only [edist_dist, ENNReal.ofReal_lt_coe_iff dist_nonneg] using he
  exact F.parabolicNeighborhood_subset_of_mem_of_le ⟨s, a⟩ x R A 0 m 0 p (A + R) m p
    (by simp only [add_comm]; exact le_rfl) (by simp) (by simp)
    (by simp) hb hb hy hzero

end Bamler.MetricFlow
