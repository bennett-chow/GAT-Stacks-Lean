/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.MaurerCartan
import RicciFlow.Geometry.LieGroup.ProductDifferential
import RicciFlow.Geometry.LieGroup.VectorGroup

/-! # Coordinate Maurer–Cartan identity for an actual group-valued map

The left-trivialized differential of a smooth map is genuinely smooth, and its
ordinary Fréchet derivatives satisfy the vector-valued Maurer–Cartan equation.
These derivatives are computed from the actual map; they are not supplied data.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The actual left-trivialized differential on a constant vector is smooth. -/
theorem contDiff_leftTrivializedDifferential_apply (f : P → G)
    (hf : ContMDiff 𝓘(ℝ, P) I ∞ f) (v : P) :
    ContDiff ℝ ∞ (fun x => (show E from
      leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, P)) f x v)) := by
  have hc : ContMDiff 𝓘(ℝ, P) (𝓘(ℝ, P)).tangent ∞
      (fun x : P => (⟨x, v⟩ : TangentBundle 𝓘(ℝ, P) P)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  have hd : ContMDiff 𝓘(ℝ, P) I.tangent ∞
      (fun x : P => (⟨f x, mfderiv 𝓘(ℝ, P) I f x v⟩ : TangentBundle I G)) :=
    (hf.contMDiff_tangentMap (show ∞ + 1 ≤ ∞ by simp)).comp hc
  have hm := ((contMDiff_leftTranslateTangentEquiv_symm (I := I) (G := G)).comp hf).clm_bundle_apply
    (E₂ := Bundle.Trivial G E) (b := f) hd
  rw [contDiff_iff_contDiffAt]
  intro x
  have h := (contMDiffAt_totalSpace.mp (hm x)).2
  simpa only [Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.trivialization_apply, leftTrivializedDifferential,
    ContinuousLinearMap.comp_apply] using! h.contDiffAt

variable [FiniteDimensional ℝ P] [T2Space G] [I.Boundaryless]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

/-- The coordinate Maurer–Cartan equation for the actual derivative of any
smooth group-valued map. The bracket is the canonical tangent Lie bracket. -/
theorem fderiv_leftTrivializedDifferential_sub (f : P → G)
    (hf : ContMDiff 𝓘(ℝ, P) I ∞ f) (x u v : P) :
    fderiv ℝ (fun y => (show E from
      leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, P)) f y v)) x u -
    fderiv ℝ (fun y => (show E from
      leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, P)) f y u)) x v =
      -(⁅leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, P)) f x u,
        leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, P)) f x v⁆ :
          GroupLieAlgebra I G) := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
  intro ℓ
  let c := (Module.finBasis ℝ
    (GroupLieAlgebra 𝓘(ℝ, P) (Multiplicative P))).euclideanInnerProductCore
  let metric : SmoothRiemannianMetric 𝓘(ℝ, P) P :=
    leftInvariantMetric (G := Multiplicative P) c
  let X : Fin 2 → Cₛ^∞⟮𝓘(ℝ, P); P, (TangentSpace 𝓘(ℝ, P) : P → Type _)⟯ :=
    ![⟨fun _ => u, contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const⟩,
      ⟨fun _ => v, contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const⟩]
  let α := DifferentialForm.pullback f hf (maurerCartanComponent (I := I) ℓ)
  have h := Geometry.Hodge.Frame.exteriorDerivative_one_apply_frame metric X α 0 1 x
  have hc (i : Fin 2) :
      (Geometry.Hodge.Frame.oneFormCoefficient metric X α i : P → ℝ) =
      fun y => ℓ (leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, P)) f y (X i y)) := by
    funext y
    rw [Geometry.Hodge.Frame.oneFormCoefficient_apply]
    rfl
  have hz : VectorField.mlieBracket 𝓘(ℝ, P) (X 0) (X 1) x = 0 := by
    change VectorField.mlieBracketWithin 𝓘(ℝ, P) (fun _ => u) (fun _ => v) Set.univ x = 0
    rw [VectorField.mlieBracketWithin_eq_lieBracketWithin]
    simp [VectorField.lieBracketWithin]
  rw [hz, map_zero, sub_zero] at h
  simp only [Geometry.Hodge.Frame.directionalDerivative_apply, hc, mfderiv_eq_fderiv] at h
  have hℓ (w z : P) :
      fderiv ℝ (fun y => ℓ (leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, P)) f y w)) x z =
        ℓ (fderiv ℝ (fun y => (show E from
          leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, P)) f y w)) x z) := by
    exact congrArg (fun A : P →L[ℝ] ℝ => A z)
      (ℓ.hasFDerivAt.comp x
        ((contDiff_leftTrivializedDifferential_apply f hf w).differentiable
          (by simp) x).hasFDerivAt).fderiv
  change DifferentialForm.exteriorDerivative α x ![u, v] =
    fderiv ℝ (fun y => ℓ
      (leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, P)) f y v)) x u -
    fderiv ℝ (fun y => ℓ
      (leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, P)) f y u)) x v at h
  rw [hℓ, hℓ] at h
  have hm := exteriorDerivative_pullback_maurerCartanComponent f hf ℓ x u v
  change DifferentialForm.exteriorDerivative α x ![u, v] =
    -ℓ (⁅leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, P)) f x u,
      leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, P)) f x v⁆ : GroupLieAlgebra I G) at hm
  rw [map_sub, map_neg]
  exact h.symm.trans hm

end LieGroup
