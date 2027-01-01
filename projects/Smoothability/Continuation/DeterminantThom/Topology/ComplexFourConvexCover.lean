/- Selected original producer at IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252.
Import and receiving API adaptations are recorded separately. -/

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic

/-! # ComplexFourConvexCover
Original integral Thom producer dependency on the actual carriers. -/

noncomputable section
namespace IndexTheory.Index.ComplexFourConvexCover
open Set

/-- Four actual real linear functionals cutting out the coordinate half-planes. -/
def axis : Fin 4 → (ℂ →L[ℝ] ℝ) :=
  ![Complex.reCLM, -Complex.reCLM, Complex.imCLM, -Complex.imCLM]
def center : Fin 4 → ℂ := ![1, -1, Complex.I, -Complex.I]
def region (i : Fin 4) : Set ℂ := {z | 0 < axis i z}

theorem region_open (i : Fin 4) : IsOpen (region i) :=
  isOpen_lt continuous_const (axis i).continuous

theorem region_convex (i : Fin 4) : Convex ℝ (region i) :=
  convex_halfSpace_gt (axis i).toLinearMap.isLinear 0

theorem zero_not_mem (i : Fin 4) : (0 : ℂ) ∉ region i := by
  simp [region]

theorem center_mem (i : Fin 4) : center i ∈ region i := by
  fin_cases i <;> norm_num [center, region, axis]

/-- Every nonzero complex number lies in one of these four open convex sets.
This is finite independently of the topology or compactness of the base. -/
theorem exists_region (z : ℂ) (hz : z ≠ 0) : ∃ i : Fin 4, z ∈ region i := by
  by_contra h
  have h0 := not_exists.mp h 0
  have h1 := not_exists.mp h 1
  have h2 := not_exists.mp h 2
  have h3 := not_exists.mp h 3
  simp only [region, axis, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    neg_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    mem_ofPred_eq, not_lt] at h0 h1 h2 h3
  apply hz
  apply Complex.ext <;> simp only [Complex.zero_re, Complex.zero_im] <;> linarith

end IndexTheory.Index.ComplexFourConvexCover
