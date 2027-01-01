/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted evaluation of the constant sections of a projective patch.
-/
import ClassWeight

/-! # Constants on the projective patches of the given complex points -/

open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open AlgebraicGeometry.ProjectiveComplexPoints DifferentialGeometry.PDE.RicciFlow
open private evaluate_constant from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointconstants

namespace MMPCheck.Projective

attribute [local instance] MvPolynomial.gradedAlgebra
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

/-- At a point over the given base, a homogeneous polynomial of degree
zero evaluates to its constant coefficient in every incident patch. -/
theorem patch_constant {X : Scheme.{0}} {n : ℕ} {Y : Type*}
    (i : X ⟶ Proj (grading n)) (q : Y → (Sℂ ⟶ X)) (y : Y)
    (hs : q y ≫ i ≫ projectiveBase n = 𝟙 _) (b : Fin (n + 1))
    (hy : i (q y (IsLocalRing.closedPoint ℂ)) ∈ Proj.basicOpen (grading n) (MvPolynomial.X b))
    (c : grading n 0) :
    nativeDiscPatchEval (grading n) i (fun t => q t (IsLocalRing.closedPoint ℂ))
      (fun t => nativeDiscPointEvaluation (q t)) (MvPolynomial.X b)
      (algebraMap (grading n 0) (Away (grading n) (MvPolynomial.X b)) c) y = c.val.coeff 0 := by
  have hz : c.val.totalDegree = 0 :=
    (MvPolynomial.totalDegree_zero_iff_isHomogeneous (Fin (n + 1))).mpr c.property
  have hc : nativeDiscPointConstants n (c.val.coeff 0) = c :=
    Subtype.ext (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hz).symm
  have h := evaluate_constant (grading n) i (nativeDiscPointConstants n) (MvPolynomial.X b)
    (MvPolynomial.isHomogeneous_X ℂ b) q y hs hy (c.val.coeff 0)
  rw [hc] at h
  exact h

end MMPCheck.Projective
