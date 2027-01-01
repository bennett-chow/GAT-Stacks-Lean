/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Tensor.Exterior.Leibniz
import Mathlib.Tactic

/-! Exterior-calculus identities in the small degrees used by the Euler
transgression. All products and exterior derivatives are on smooth forms. -/
noncomputable section
open scoped Manifold ContDiff
namespace DifferentialGeometry.FourManifold.Chern
open DifferentialGeometry.DifferentialForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

local notation "F" => DifferentialForm I M
local infixl:70 " ⋏ " => DifferentialForm.wedge
local notation "d" => DifferentialForm.exteriorDerivative

theorem negWedge {k l : ℕ} (a : F k) (b : F l) : (-a) ⋏ b = -(a ⋏ b) := by
  simpa only [neg_one_smul] using smul_wedge (-1 : ℝ) a b

theorem wedgeNeg {k l : ℕ} (a : F k) (b : F l) : a ⋏ (-b) = -(a ⋏ b) := by
  simpa only [neg_one_smul] using wedge_smul (-1 : ℝ) a b

theorem zeroWedge {k l : ℕ} (b : F l) : (0 : F k) ⋏ b = 0 := by
  simpa only [zero_smul] using smul_wedge (0 : ℝ) (0 : F k) b

theorem wedgeZero {k l : ℕ} (a : F k) : a ⋏ (0 : F l) = 0 := by
  simpa only [zero_smul] using wedge_smul (0 : ℝ) a (0 : F l)

theorem assoc111 (a : F 1) (b : F 1) (c : F 1) :
    (a ⋏ b) ⋏ c = a ⋏ (b ⋏ c) := by
  have h := wedge_assoc a b c
  change reindex (Equiv.refl _) _ = _ at h
  simpa only [reindex_refl] using h.symm
theorem assoc112 (a : F 1) (b : F 1) (c : F 2) :
    (a ⋏ b) ⋏ c = a ⋏ (b ⋏ c) := by
  have h := wedge_assoc a b c
  change reindex (Equiv.refl _) _ = _ at h
  simpa only [reindex_refl] using h.symm
theorem assoc121 (a : F 1) (b : F 2) (c : F 1) :
    (a ⋏ b) ⋏ c = a ⋏ (b ⋏ c) := by
  have h := wedge_assoc a b c
  change reindex (Equiv.refl _) _ = _ at h
  simpa only [reindex_refl] using h.symm
theorem assoc211 (a : F 2) (b : F 1) (c : F 1) :
    (a ⋏ b) ⋏ c = a ⋏ (b ⋏ c) := by
  have h := wedge_assoc a b c
  change reindex (Equiv.refl _) _ = _ at h
  simpa only [reindex_refl] using h.symm

theorem comm11 (a : F 1) (b : F 1) : a ⋏ b = -(b ⋏ a) := by
  have h := wedge_comm a b
  change _ = reindex (Equiv.refl _) _ at h
  norm_num [reindex_refl] at h
  exact h

theorem comm12 (a : F 1) (b : F 2) : a ⋏ b = (b ⋏ a) := by
  have h := wedge_comm a b
  change _ = reindex (Equiv.refl _) _ at h
  norm_num [reindex_refl] at h
  exact h

theorem comm21 (a : F 2) (b : F 1) : a ⋏ b = (b ⋏ a) := by
  have h := wedge_comm a b
  change _ = reindex (Equiv.refl _) _ at h
  norm_num [reindex_refl] at h
  exact h

theorem comm13 (a : F 1) (b : F 3) : a ⋏ b = -(b ⋏ a) := by
  have h := wedge_comm a b
  change _ = reindex (Equiv.refl _) _ at h
  norm_num [reindex_refl] at h
  exact h

theorem comm31 (a : F 3) (b : F 1) : a ⋏ b = -(b ⋏ a) := by
  have h := wedge_comm a b
  change _ = reindex (Equiv.refl _) _ at h
  norm_num [reindex_refl] at h
  exact h

theorem comm22 (a : F 2) (b : F 2) : a ⋏ b = (b ⋏ a) := by
  have h := wedge_comm a b
  change _ = reindex (Equiv.refl _) _ at h
  norm_num [reindex_refl] at h
  exact h

theorem equalOneForms (a : F 1) : a ⋏ a = 0 := wedge_self_odd_zero a (by decide)

variable [BoundarylessManifold I M]

theorem derivativeNeg {k : ℕ} (a : F k) : d (-a) = -(d a) := by
  simpa only [neg_one_smul] using exteriorDerivative_smul (-1 : ℝ) a

theorem derivative11 (a : F 1) (b : F 1) :
    d (a ⋏ b) = (d a) ⋏ b - a ⋏ d b := by
  have h := exteriorDerivative_wedge a b
  change reindex (Equiv.refl _) _ = reindex (Equiv.refl _) _ + _ at h
  simpa [reindex_refl,sub_eq_add_neg] using h

theorem derivative21 (a : F 2) (b : F 1) :
    d (a ⋏ b) = (d a) ⋏ b + a ⋏ d b := by
  have h := exteriorDerivative_wedge a b
  change reindex (Equiv.refl _) _ = reindex (Equiv.refl _) _ + _ at h
  simpa [reindex_refl,sub_eq_add_neg] using h

theorem derivative12 (a : F 1) (b : F 2) :
    d (a ⋏ b) = (d a) ⋏ b - a ⋏ d b := by
  have h := exteriorDerivative_wedge a b
  change reindex (Equiv.refl _) _ = reindex (Equiv.refl _) _ + _ at h
  simpa [reindex_refl,sub_eq_add_neg] using h

end DifferentialGeometry.FourManifold.Chern
