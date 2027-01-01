/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.VolumeScales.Counting
import Mathlib.Topology.MetricSpace.Defs

/-! Recenter a last dyadic volume scale while controlling the displacement of its center. -/
noncomputable section
open Set Metric
namespace DifferentialGeometry.FourManifold
open VolumeScales

/-- A finite-depth selection with a spatial margin. Starting with one admissible center and
index, one can move by at most four initial radii and ensure that no point in the doubled
terminal ball meets the threshold one scale farther down. -/
theorem exists_last_index_near {X : Type*} [PseudoMetricSpace X] (P : X → ℕ → Prop)
    (p : X) (j B : ℕ) (hp : P p j)
    (hbound : ∀ x ∈ closedBall p (4 * dyadicRadius j), ∀ k, P x k → k ≤ B) :
    ∃ (x : X) (k : ℕ), j ≤ k ∧ k ≤ B ∧
      dist x p ≤ 4 * (dyadicRadius j - dyadicRadius k) ∧ P x k ∧
      (∀ l, k < l → ¬ P x l) ∧ ∀ y ∈ closedBall x (2 * dyadicRadius k), ¬ P y (k+1) := by
  classical
  let A := {k : ℕ | j ≤ k ∧ ∃ x, dist x p ≤ 4 * (dyadicRadius j - dyadicRadius k) ∧ P x k}
  have hj : j ∈ A := ⟨le_rfl, p, by simp, hp⟩
  have hsub : A ⊆ Iic B := by
    rintro k ⟨_,x,hx,hk⟩
    exact hbound x (mem_closedBall.mpr (by linarith [dyadicRadius_pos k])) k hk
  have H : A.Finite := (Finset.range (B+1)).finite_toSet.subset (fun k hk =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hsub hk)))
  have hne : H.toFinset.Nonempty := ⟨j,H.mem_toFinset.mpr hj⟩
  let k := H.toFinset.max' hne
  have hk : k ∈ A := H.mem_toFinset.mp (Finset.max'_mem _ _)
  have hmax (l : ℕ) (hl : l ∈ A) : l ≤ k := Finset.le_max' _ _ (H.mem_toFinset.mpr hl)
  obtain ⟨hjk,x,hx,hP⟩ := hk
  refine ⟨x,k,hjk,hsub ⟨hjk,x,hx,hP⟩,hx,hP,?_,?_⟩
  · intro l hl hPl
    exact hl.not_ge (hmax l ⟨hjk.trans hl.le,x,hx.trans (by
      linarith [dyadicRadius_antitone hl.le]),hPl⟩)
  · intro y hy hPy
    have hh : dyadicRadius (k+1) = dyadicRadius k / 2 := by
      simp [dyadicRadius,pow_succ,div_eq_mul_inv]
    have hnear := (dist_triangle y x p).trans (add_le_add (mem_closedBall.mp hy) hx)
    have hend : dist y p ≤ 4 * (dyadicRadius j - dyadicRadius (k+1)) := by rw [hh]; linarith
    exact (Nat.lt_succ_self k).not_ge (hmax (k+1) ⟨hjk.trans (Nat.le_succ _),y,hend,hPy⟩)

end DifferentialGeometry.FourManifold
