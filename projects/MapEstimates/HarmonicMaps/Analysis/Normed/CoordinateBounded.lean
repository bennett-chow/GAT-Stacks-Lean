/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Boundedness from finite Euclidean coordinate bounds

A uniform bound on actual coordinates implies boundedness, including the
empty coordinate index type. Cube containment supplies this fact internally
to the physical seam endpoints.
-/

noncomputable section

open Set Metric

namespace EuclideanSpace

/-- A uniform absolute bound on the finitely many actual coordinates makes a
Euclidean set bounded. This also covers an empty coordinate index type. -/
theorem isBounded_of_forall_abs_le {ι : Type*} [Finite ι]
    {S : Set (EuclideanSpace ℝ ι)} {h : ℝ}
    (hS : ∀ x ∈ S, ∀ i, |x i| ≤ h) : Bornology.IsBounded S := by
  let : Fintype ι := Fintype.ofFinite ι
  let K : Set (EuclideanSpace ℝ ι) :=
    WithLp.toLp 2 '' closedBall (0 : ι → ℝ) |h|
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).image (PiLp.continuous_toLp 2 _)
  apply hK.isBounded.subset
  intro x hx
  refine ⟨x.ofLp, ?_, rfl⟩
  rw [mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (abs_nonneg h)).mpr
  intro i
  change |x i| ≤ |h|
  exact (hS x hx i).trans (le_abs_self h)

/-- An open coordinate cube in finite-dimensional Euclidean space. -/
theorem isOpen_coordinateCube (h : ℝ) (m : ℕ) :
    IsOpen {x : EuclideanSpace ℝ (Fin m) | ∀ i, |x i| < h} := by
  have hset : {x : EuclideanSpace ℝ (Fin m) | ∀ i, |x i| < h} =
      ⋂ i : Fin m, {x : EuclideanSpace ℝ (Fin m) | |x i| < h} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter]
  rw [hset]
  exact isOpen_iInter_of_finite (fun i =>
    isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.abs continuous_const)

end EuclideanSpace
end
