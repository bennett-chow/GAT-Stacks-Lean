/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Algebra.Lie.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Tactic.Abel

/-! # The Lie algebra of an actual continuous bilinear bracket

The constructor keeps the original carrier, additive group, scalar action,
norm, and topology. Skew symmetry and cyclic Jacobi are the only additional
inputs. Nilpotence and integration are separate conclusions of later arguments.
-/

noncomputable section
namespace ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A skew continuous bilinear operation satisfying cyclic Jacobi gives a
Lie ring with the original additive group. -/
@[instance_reducible]
def lieRingOfSkewJacobi (B : E →L[ℝ] E →L[ℝ] E)
    (hskew : ∀ x y, B x y = -B y x)
    (hjac : ∀ x y z, B (B x y) z + B (B y z) x + B (B z x) y = 0) :
    LieRing E where
  toAddCommGroup := inferInstance
  bracket := fun x y => B x y
  add_lie x y z := by simp only [map_add, add_apply]
  lie_add x y z := (B x).map_add y z
  lie_self x := by
    have h : (2 : ℝ) • B x x = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp (hskew x x)
    exact (smul_eq_zero.mp h).resolve_left two_ne_zero
  leibniz_lie x y z := by
    have h := hjac x y z
    rw [hskew (B y z) x, hskew z x, map_neg, neg_apply,
      hskew (B x z) y, neg_neg] at h
    apply eq_of_sub_eq_zero
    calc
      _ = -(B (B x y) z + -B x (B y z) + B y (B x z)) := by abel
      _ = 0 := by rw [h, neg_zero]

/-- The Lie algebra associated to the same actual bracket preserves the
original real module structure definitionally. -/
@[instance_reducible]
def lieAlgebraOfSkewJacobi (B : E →L[ℝ] E →L[ℝ] E)
    (hskew : ∀ x y, B x y = -B y x)
    (hjac : ∀ x y z, B (B x y) z + B (B y z) x + B (B z x) y = 0) :
    letI := B.lieRingOfSkewJacobi hskew hjac
    LieAlgebra ℝ E := by
  letI := B.lieRingOfSkewJacobi hskew hjac
  exact { (inferInstance : Module ℝ E) with lie_smul := fun t x y => (B x).map_smul t y }

/-- The bracket of the constructed Lie algebra is the supplied operation. -/
theorem lieRingOfSkewJacobi_bracket (B : E →L[ℝ] E →L[ℝ] E)
    (hskew : ∀ x y, B x y = -B y x)
    (hjac : ∀ x y z, B (B x y) z + B (B y z) x + B (B z x) y = 0) (x y : E) :
    letI := B.lieRingOfSkewJacobi hskew hjac
    ⁅x, y⁆ = B x y := rfl

end ContinuousLinearMap
