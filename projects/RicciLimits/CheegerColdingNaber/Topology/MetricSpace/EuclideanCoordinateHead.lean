/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.EuclideanConsIsometry
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! Actual coordinate-head isometries intertwine coordinate and scalar translations. -/
noncomputable section

/-- Move a specified Euclidean coordinate to the real head factor. -/
def euclideanCoordinateHeadIsometry (k : ℕ) (j : Fin (k + 1)) :
    EuclideanSpace ℝ (Fin (k + 1)) ≃ᵢ WithLp 2 (ℝ × EuclideanSpace ℝ (Fin k)) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (Equiv.swap (0 : Fin (k + 1)) j)).toIsometryEquiv.trans (euclideanConsIsometry k).symm

/-- The head is the original selected coordinate. -/
theorem euclideanCoordinateHeadIsometry_fst (k : ℕ) (j : Fin (k + 1))
    (v : EuclideanSpace ℝ (Fin (k + 1))) :
    (euclideanCoordinateHeadIsometry k j v).fst = v j := by
  change v ((Equiv.swap (0 : Fin (k + 1)) j).symm 0) = v j
  simp

/-- Adding to the original selected coordinate changes exactly the real head. -/
theorem euclideanCoordinateHeadIsometry_add_single (k : ℕ) (j : Fin (k + 1))
    (t : ℝ) (v : EuclideanSpace ℝ (Fin (k + 1))) :
    euclideanCoordinateHeadIsometry k j (PiLp.single 2 j t + v) =
      WithLp.toLp 2 (t + (euclideanCoordinateHeadIsometry k j v).fst,
        (euclideanCoordinateHeadIsometry k j v).snd) := by
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · change (euclideanCoordinateHeadIsometry k j (PiLp.single 2 j t + v)).fst =
      t + (euclideanCoordinateHeadIsometry k j v).fst
    rw [euclideanCoordinateHeadIsometry_fst, euclideanCoordinateHeadIsometry_fst,
      PiLp.add_apply, PiLp.single_eq_same]
  · apply (WithLp.equiv 2 _).injective
    funext l
    change (PiLp.single 2 j t + v : EuclideanSpace ℝ (Fin (k + 1)))
        ((Equiv.swap (0 : Fin (k + 1)) j).symm l.succ) =
      v ((Equiv.swap (0 : Fin (k + 1)) j).symm l.succ)
    have hne : (Equiv.swap (0 : Fin (k + 1)) j).symm l.succ ≠ j := by
      intro he
      have hh := congrArg (Equiv.swap (0 : Fin (k + 1)) j) he
      have hz : l.succ = 0 := by
        simpa only [Equiv.apply_symm_apply, Equiv.swap_apply_right] using hh
      exact Fin.succ_ne_zero l hz
    rw [PiLp.add_apply, PiLp.single_eq_of_ne 2 hne, zero_add]

/-- Separate one selected real coordinate from a full Euclidean metric product. -/
def euclideanCoordinateProductIsometry (k : ℕ) (j : Fin (k + 1))
    (Y : Type*) [MetricSpace Y] :
    WithLp 2 (EuclideanSpace ℝ (Fin (k + 1)) × Y) ≃ᵢ
      WithLp 2 (ℝ × WithLp 2 (EuclideanSpace ℝ (Fin k) × Y)) :=
  (IsometryEquiv.withLpProdCongr 2 (euclideanCoordinateHeadIsometry k j)
    (IsometryEquiv.refl Y)).trans
      (IsometryEquiv.withLpProdAssoc 2 ℝ (EuclideanSpace ℝ (Fin k)) Y)

/-- The full product coordinate change intertwines the actual coordinate
translation with a real translation and leaves the transverse point fixed. -/
theorem euclideanCoordinateProductIsometry_add_single (k : ℕ) (j : Fin (k + 1))
    {Y : Type*} [MetricSpace Y] (t : ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin (k + 1)) × Y)) :
    euclideanCoordinateProductIsometry k j Y
        (WithLp.toLp 2 (PiLp.single 2 j t + z.fst, z.snd)) =
      WithLp.toLp 2 (t + (euclideanCoordinateProductIsometry k j Y z).fst,
        (euclideanCoordinateProductIsometry k j Y z).snd) := by
  have hh := euclideanCoordinateHeadIsometry_add_single k j t z.fst
  have hfst := congrArg WithLp.fst hh
  have hsnd := congrArg WithLp.snd hh
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · exact hfst
  · apply (WithLp.equiv 2 _).injective
    exact Prod.ext hsnd rfl
