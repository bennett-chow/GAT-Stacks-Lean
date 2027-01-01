/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import DifferentialGeometry.Geometry.Connection.Pullback
import DifferentialGeometry.Geometry.Connection.HomBundle.General

/-!
# Torsion under a change of bundle frame

The pullback connection by a tangent bundle automorphism `φ` is `φ⁻¹ D φ`.
Its torsion differs from that of `D` by `φ⁻¹` applied to the alternation of
the induced covariant derivative of `φ`. No flatness or metric hypothesis
is needed.
-/

noncomputable section

open Bundle DifferentialGeometry.HomConnectionGen
open scoped Manifold ContDiff

namespace CovariantDerivative

section Parallel

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E] [FiniteDimensional 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

/-- On parallel vector fields, the torsion is the negative Lie bracket. -/
theorem torsion_apply_of_parallel
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {X Y : ∀ x : M, TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x)
    (hcovX : cov X = 0) (hcovY : cov Y = 0) :
    cov.torsion x (X x) (Y x) = -VectorField.mlieBracket I X Y x := by
  rw [cov.torsion_apply hX hY, hcovX, hcovY]
  simp

end Parallel

section Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

private theorem torsion_pullbackFiberwiseLinearEquiv_fields
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (φ : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x)
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
      (fun x => (⟨x, (φ x).toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] E)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x))))
    {X Y : ∀ x : M, TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    (pullbackFiberwiseLinearEquiv (fun x => (φ x).toLinearEquiv)
      hφ.clm_bundle_map cov).torsion x (X x) (Y x) =
      cov.torsion x (X x) (Y x) + (φ x).symm
        ((homBundleCovariantDerivativeGen I M E (TangentSpace I)
          E (TangentSpace I) cov cov (fun y => (φ y).toContinuousLinearMap)
          x (X x)) (Y x) -
        (homBundleCovariantDerivativeGen I M E (TangentSpace I)
          E (TangentSpace I) cov cov (fun y => (φ y).toContinuousLinearMap)
          x (Y x)) (X x)) := by
  rw [torsion_apply _ hX hY, cov.torsion_apply hX hY]
  change (φ x).symm (cov (fun y => φ y (Y y)) x (X x)) -
    (φ x).symm (cov (fun y => φ y (X y)) x (Y x)) -
    VectorField.mlieBracket I X Y x = _
  rw [homBundleCovariantDerivativeGen_apply_of_mdifferentiableAt
      I M E (TangentSpace I) E (TangentSpace I) cov cov _
      ((hφ x).mdifferentiableAt (by simp)) hX hY,
    homBundleCovariantDerivativeGen_apply_of_mdifferentiableAt
      I M E (TangentSpace I) E (TangentSpace I) cov cov _
      ((hφ x).mdifferentiableAt (by simp)) hY hX]
  simp only [ContinuousLinearEquiv.coe_coe, map_sub,
    ContinuousLinearEquiv.symm_apply_apply]
  abel

/-- The torsion of `φ⁻¹ D φ` in terms of the actual induced connection on
endomorphisms of the tangent bundle, evaluated on arbitrary tangent vectors. -/
theorem torsion_pullbackFiberwiseLinearEquiv
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (φ : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x)
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
      (fun x => (⟨x, (φ x).toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] E)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x))))
    (x : M) (v w : TangentSpace I x) :
    (pullbackFiberwiseLinearEquiv (fun x => (φ x).toLinearEquiv)
      hφ.clm_bundle_map cov).torsion x v w =
      cov.torsion x v w + (φ x).symm
        ((homBundleCovariantDerivativeGen I M E (TangentSpace I)
          E (TangentSpace I) cov cov (fun y => (φ y).toContinuousLinearMap) x v) w -
        (homBundleCovariantDerivativeGen I M E (TangentSpace I)
          E (TangentSpace I) cov cov (fun y => (φ y).toContinuousLinearMap) x w) v) := by
  obtain ⟨X, hX⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) x v
  obtain ⟨Y, hY⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) x w
  rw [← hX, ← hY]
  exact torsion_pullbackFiberwiseLinearEquiv_fields cov φ hφ
    X.mdifferentiableAt Y.mdifferentiableAt

/-- For `φ = id + σ`, the torsion correction uses only the induced derivative
of `σ`. Invertibility is carried by `φ`, without a smallness assumption.
The alternation here is not the exterior covariant derivative when `D` has torsion. -/
theorem torsion_pullbackFiberwiseLinearEquiv_of_eq_id_add
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (φ : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x)
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
      (fun x => (⟨x, (φ x).toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] E)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x))))
    (σ : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x)
    (hφσ : ∀ x, (φ x).toContinuousLinearMap = ContinuousLinearMap.id ℝ _ + σ x)
    (x : M) (v w : TangentSpace I x) :
    (pullbackFiberwiseLinearEquiv (fun x => (φ x).toLinearEquiv)
      hφ.clm_bundle_map cov).torsion x v w =
      cov.torsion x v w + (φ x).symm
        ((homBundleCovariantDerivativeGen I M E (TangentSpace I)
          E (TangentSpace I) cov cov σ x v) w -
        (homBundleCovariantDerivativeGen I M E (TangentSpace I)
          E (TangentSpace I) cov cov σ x w) v) := by
  have hσeq : (fun y => (φ y).toContinuousLinearMap -
      ContinuousLinearMap.id ℝ (TangentSpace I y)) = σ := by
    funext y
    rw [hφσ]
    abel
  have hφx := (hφ x).mdifferentiableAt (by simp)
  have hσx : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] E))
      (fun y => (⟨y, σ y⟩ : TotalSpace (E →L[ℝ] E)
        (fun y => TangentSpace I y →L[ℝ] TangentSpace I y))) x := by
    rw [← hσeq]
    exact mdifferentiableAt_sub_section hφx mdifferentiableAt_id.clm_bundle_id
  have hderiv {X Y : ∀ y : M, TangentSpace I y}
      (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
      (homBundleCovariantDerivativeGen I M E (TangentSpace I)
        E (TangentSpace I) cov cov (fun y => (φ y).toContinuousLinearMap)
        x (X x)) (Y x) =
      (homBundleCovariantDerivativeGen I M E (TangentSpace I)
        E (TangentSpace I) cov cov σ x (X x)) (Y x) := by
    rw [homBundleCovariantDerivativeGen_apply_of_mdifferentiableAt
        I M E (TangentSpace I) E (TangentSpace I) cov cov _ hφx hX hY,
      homBundleCovariantDerivativeGen_apply_of_mdifferentiableAt
        I M E (TangentSpace I) E (TangentSpace I) cov cov _ hσx hX hY]
    have hfun : (fun y => (φ y).toContinuousLinearMap (Y y)) =
        Y + (fun y => σ y (Y y)) := by
      funext y
      simp [hφσ]
    rw [hfun, cov.isCovariantDerivativeOn.add hY (hσx.clm_bundle_apply hY)]
    simp only [hφσ, add_apply, ContinuousLinearMap.id_apply]
    abel
  obtain ⟨X, hX⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) x v
  obtain ⟨Y, hY⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) x w
  rw [torsion_pullbackFiberwiseLinearEquiv cov φ hφ, ← hX, ← hY,
    hderiv X.mdifferentiableAt Y.mdifferentiableAt,
    hderiv Y.mdifferentiableAt X.mdifferentiableAt]

end Gauge

end CovariantDerivative
