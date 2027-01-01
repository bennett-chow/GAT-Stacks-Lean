/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Connection.ExteriorDerivative
import DifferentialGeometry.Tensor.Alternating.Section
import DifferentialGeometry.Tensor.Multilinear.Bundle.DomainPermutation
import DifferentialGeometry.Geometry.Operator.CovariantTensor

/-!
# Exterior differentiation and the covariant derivative of a one-form

These identities connect the actual exterior derivative with the covariant
tensor representation used by the heat equation. They are the degree-one
exterior-calculus input to the Hodge/Weitzenböck comparison.
-/

noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff Bundle

namespace RicciFlow.Geometry.Hodge

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

local instance : FiberBundle E (TangentSpace I : M → Type _) :=
  TangentSpace.fiberBundle (I := I) (M := M)

local instance : VectorBundle ℝ E (TangentSpace I : M → Type _) :=
  TangentSpace.vectorBundle (I := I) (M := M)

omit [I.Boundaryless] in
/-- Covariant tensor differentiation agrees with the cotangent connection. -/
theorem metricNabla_ofCotangent
    (g : SmoothRiemannianMetric I M)
    (theta : ∀ x : M, TangentSpace I x →L[ℝ] ℝ)
    (htheta : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] ℝ) x (theta x)))
    (x : M) (v w : TangentSpace I x) :
    metricNabla0S g (AlternatingSection.toMultilinearSection
      (F := E) (E := (TangentSpace I : M → Type _)) (ofCotangent theta htheta)) x ![v, w] =
      cotangentCov (LeviCivita g) theta x v w := by
  let alpha : Tensor0SField (I := I) (M := M) ∞ 1 :=
    AlternatingSection.toMultilinearSection
      (F := E) (E := (TangentSpace I : M → Type _)) (ofCotangent theta htheta)
  obtain ⟨X, hX⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) x v
  obtain ⟨Y, hY⟩ := ContMDiffSection.exists_eq_at (I := I) (F := E)
    (V := TangentSpace I) (n := (⊤ : ℕ∞)) x w
  have hn := totalNabla0SFun_apply_section 1 (LeviCivita g) X alpha x
    (fun _ : Fin 1 => Y x)
  have he := nabla0SFun_eval_smooth_slots (LeviCivita g) X (fun _ : Fin 1 => Y) alpha x
  have hp := cotangentCov_dualPairing (LeviCivita g)
    ((htheta x).mdifferentiableAt (by simp)) Y.mdifferentiableAt (X x)
  have hval (y : M) (z : Fin 1 → TangentSpace I y) : alpha y z = theta y (z 0) := rfl
  simp only [hval, Fin.sum_univ_one, Function.update_self] at he
  rw [hp] at he
  have hslots : Fin.cons (X x) (fun _ : Fin 1 => Y x) = ![v, w] := by
    rw [hX, hY]
    funext i
    fin_cases i <;> rfl
  rw [hslots, he, add_sub_cancel_right, hX, hY] at hn
  exact hn

/-- For Levi-Civita, the actual exterior derivative is the antisymmetrized
covariant derivative. There is no curvature or torsion assumption to supply. -/
theorem exteriorDerivative_oneForm_eq_nabla_sub
    (g : SmoothRiemannianMetric I M)
    (theta : ∀ x : M, TangentSpace I x →L[ℝ] ℝ)
    (htheta : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] ℝ) x (theta x)))
    (x : M) (v w : TangentSpace I x) :
    exteriorDerivative (ofCotangent theta htheta) x ![v, w] =
      metricNabla0S g (AlternatingSection.toMultilinearSection
        (F := E) (E := (TangentSpace I : M → Type _)) (ofCotangent theta htheta)) x ![v, w] -
      metricNabla0S g (AlternatingSection.toMultilinearSection
        (F := E) (E := (TangentSpace I : M → Type _)) (ofCotangent theta htheta)) x ![w, v] := by
  rw [exteriorDerivative_ofCotangent_apply (LeviCivita g),
    metricNabla_ofCotangent, metricNabla_ofCotangent]
  simp [LeviCivita_torsion_eq_zero]

/-- The same identity as an equality of smooth tensor fields, suitable for
subsequent covariant differentiation and contraction. -/
theorem exteriorDerivative_oneForm_tensor
    (g : SmoothRiemannianMetric I M)
    (theta : ∀ x : M, TangentSpace I x →L[ℝ] ℝ)
    (htheta : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] ℝ) x (theta x))) :
    let alpha : Tensor0SField (I := I) (M := M) ∞ 1 :=
      AlternatingSection.toMultilinearSection
        (F := E) (E := (TangentSpace I : M → Type _)) (ofCotangent theta htheta)
    AlternatingSection.toMultilinearSection
      (F := E) (E := (TangentSpace I : M → Type _))
        (exteriorDerivative (ofCotangent theta htheta)) =
      metricNabla0S g alpha -
        Tensor0SField.domDomCongr ∞ (Equiv.swap (0 : Fin 2) 1) (metricNabla0S g alpha) := by
  intro alpha
  apply ContMDiffSection.ext
  intro x
  apply ContinuousMultilinearMap.ext
  intro z
  have hz : ![z 0, z 1] = z := by
    funext i
    fin_cases i <;> rfl
  have hs : z ∘ Equiv.swap (0 : Fin 2) 1 = ![z 1, z 0] := by
    funext i
    fin_cases i <;> simp [Equiv.swap_apply_def]
  change exteriorDerivative (ofCotangent theta htheta) x z =
    metricNabla0S g alpha x z - metricNabla0S g alpha x (z ∘ Equiv.swap (0 : Fin 2) 1)
  rw [hs, ← hz]
  exact exteriorDerivative_oneForm_eq_nabla_sub g theta htheta x (z 0) (z 1)

end RicciFlow.Geometry.Hodge
