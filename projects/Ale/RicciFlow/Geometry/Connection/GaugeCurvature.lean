/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Connection.Pullback
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Sections
import DifferentialGeometry.Bundle.Equiv
import DifferentialGeometry.Bundle.Hom

/-!
# Curvature under a smooth tangent bundle gauge

The base directions are unchanged: the gauge `φ⁻¹ D φ` has curvature
`φ⁻¹ R(X,Y) φ`. This is a bundle gauge over the identity of the base,
not pullback by a diffeomorphism.
-/

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- Smoothness of a connection transported by a smooth fiber automorphism.
Smoothness of the inverse is derived from pointwise invertibility. -/
theorem ContMDiffCovariantDerivative.pullbackFiberwiseContinuousLinearEquiv
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    (φ : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x)
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x => (⟨x, (φ x).toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] E)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x)))) :
    ContMDiffCovariantDerivative
      (_root_.CovariantDerivative.pullbackFiberwiseLinearEquiv (fun x => (φ x).toLinearEquiv)
        (hφ.of_le (show (1 : WithTop ℕ∞) ≤ ∞ from by simp)).clm_bundle_map cov) ∞ := by
  have hinv : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x => (⟨x, (φ x).symm.toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] E)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x))) := by
    simpa only [ContinuousLinearMap.inverse_equiv] using
      hφ.clm_bundle_inverse (fun _ => ContinuousLinearMap.isInvertible_equiv)
  exact ContMDiffCovariantDerivative.pullbackFiberwiseLinearEquiv
    (fun x => (φ x).toLinearEquiv) hφ.clm_bundle_map hinv.clm_bundle_map cov

end CovariantDerivative

namespace DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]

omit [CompleteSpace E] [T2Space M] [BoundarylessManifold I M] in
private theorem riemannSec_pullback_gauge
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (φ : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x)
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x => (⟨x, (φ x).toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] E)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x))))
    (X Y Z : ∀ x : M, TangentSpace I x) (x : M) :
    riemannSec
      (CovariantDerivative.pullbackFiberwiseLinearEquiv (fun x => (φ x).toLinearEquiv)
        (hφ.of_le (show (1 : WithTop ℕ∞) ≤ ∞ from by simp)).clm_bundle_map cov)
      X Y Z x = (φ x).symm (riemannSec cov X Y (fun y => φ y (Z y)) x) := by
  change (φ x).symm (cov (fun y => φ y ((φ y).symm
      (cov (fun z => φ z (Z z)) y (Y y)))) x (X x)) -
    (φ x).symm (cov (fun y => φ y ((φ y).symm
      (cov (fun z => φ z (Z z)) y (X y)))) x (Y x)) -
    (φ x).symm (cov (fun z => φ z (Z z)) x (VectorField.mlieBracket I X Y x)) = _
  simp only [ContinuousLinearEquiv.apply_symm_apply, riemannSec, map_sub]
  rfl

/-- Curvature conjugation for the actual curvature operator of the transported
connection. The first two tangent slots are fixed by a fiber gauge. -/
theorem riemannOp_pullbackFiberwiseContinuousLinearEquiv
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (φ : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x)
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x => (⟨x, (φ x).toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] E)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x))))
    (x : M) (u v w : TangentSpace I x) :
    letI := CovariantDerivative.ContMDiffCovariantDerivative.pullbackFiberwiseContinuousLinearEquiv
      cov φ hφ
    riemannOp
      (CovariantDerivative.pullbackFiberwiseLinearEquiv (fun x => (φ x).toLinearEquiv)
        (hφ.of_le (show (1 : WithTop ℕ∞) ≤ ∞ from by simp)).clm_bundle_map cov)
      x u v w = (φ x).symm (riemannOp cov x u v (φ x w)) := by
  let := CovariantDerivative.ContMDiffCovariantDerivative.pullbackFiberwiseContinuousLinearEquiv
    cov φ hφ
  obtain ⟨X, hX⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x u
  obtain ⟨Y, hY⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x v
  obtain ⟨Z, hZ⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x w
  rw [← hX, ← hY, ← hZ]
  rw [riemannOp_apply_smooth _ X.contMDiff Y.contMDiff Z.contMDiff,
    riemannOp_apply_smooth cov (Z := fun y => φ y (Z y)) X.contMDiff Y.contMDiff
      (hφ.clm_bundle_apply Z.contMDiff)]
  exact riemannSec_pullback_gauge cov φ hφ X Y Z x

/-- A smooth fiber gauge preserves vanishing of the actual curvature operator. -/
theorem riemannOp_pullbackFiberwiseContinuousLinearEquiv_eq_zero
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (φ : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x)
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x => (⟨x, (φ x).toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] E)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x))))
    (hflat : ∀ x, riemannOp cov x = 0) :
    letI := CovariantDerivative.ContMDiffCovariantDerivative.pullbackFiberwiseContinuousLinearEquiv
      cov φ hφ
    ∀ x, riemannOp
      (CovariantDerivative.pullbackFiberwiseLinearEquiv (fun x => (φ x).toLinearEquiv)
        (hφ.of_le (show (1 : WithTop ℕ∞) ≤ ∞ from by simp)).clm_bundle_map cov) x = 0 := by
  let := CovariantDerivative.ContMDiffCovariantDerivative.pullbackFiberwiseContinuousLinearEquiv
    cov φ hφ
  intro x
  ext u v w
  rw [riemannOp_pullbackFiberwiseContinuousLinearEquiv cov φ hφ]
  simp [hflat]

end DifferentialGeometry.Geometry.Curvature
