/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.OrderedExponential
import RicciFlow.Geometry.LieGroup.InvariantMap
import Mathlib.Analysis.Convex.Contractible

/-! # Integrating Lie maps using global coordinates of the second kind

A genuine global ordered-exponential coordinate diffeomorphism allows every
Lie map out of the source algebra to be integrated. The explicit candidate is
the corresponding ordered product in the target. Its actual differential
preserves every invariant field; ODE uniqueness then proves multiplicativity.
-/

noncomputable section
open Function Manifold
open scoped Manifold ContDiff
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G] [I.Boundaryless]

/-- Global coordinates given by a finite ordered product of actual
one-parameter subgroups. The diffeomorphism is tied to that product. -/
structure OrderedExponentialCoordinates (ι : Type*) [Fintype ι] where
  vectors : ι → GroupLieAlgebra I G
  order : List ι
  diffeomorph : (ι → ℝ) ≃ₘ^∞⟮𝓘(ℝ, ι → ℝ), I⟯ G
  apply_eq : ∀ t, diffeomorph t = orderedExponential vectors order t

namespace OrderedExponentialCoordinates
variable {ι : Type*} [Fintype ι]

omit [FiniteDimensional ℝ E] in
@[simp] theorem zero (c : OrderedExponentialCoordinates (I := I) (G := G) ι) :
    c.diffeomorph 0 = 1 := by rw [c.apply_eq, orderedExponential_zero]

omit [FiniteDimensional ℝ E] in
@[simp] theorem symm_one (c : OrderedExponentialCoordinates (I := I) (G := G) ι) :
    c.diffeomorph.symm 1 = 0 := by
  apply c.diffeomorph.injective
  change c.diffeomorph (c.diffeomorph.symm 1) = c.diffeomorph 0
  rw [c.diffeomorph.apply_symm_apply, c.zero]

omit [FiniteDimensional ℝ E] in
/-- Such global coordinates prove contractibility of the actual group. -/
theorem contractibleSpace (c : OrderedExponentialCoordinates (I := I) (G := G) ι) :
    ContractibleSpace G := c.diffeomorph.toHomeomorph.symm.contractibleSpace

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G']
  [LieGroup I' ∞ G'] [T2Space G'] [I'.Boundaryless]
private local instance : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)
private local instance : LieGroup I' (minSmoothness ℝ 3) G' :=
  LieGroup.of_le (n := ∞) (by simp)

/-- The explicit ordered-product candidate for integration of a tangent Lie map. -/
def integrateMap (c : OrderedExponentialCoordinates (I := I) (G := G) ι)
    (F : GroupLieAlgebra I G →ₗ⁅ℝ⁆ GroupLieAlgebra I' G') (g : G) : G' :=
  orderedExponential (F ∘ c.vectors) c.order (c.diffeomorph.symm g)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
@[simp] theorem integrateMap_diffeomorph
    (c : OrderedExponentialCoordinates (I := I) (G := G) ι)
    (F : GroupLieAlgebra I G →ₗ⁅ℝ⁆ GroupLieAlgebra I' G') (t : ι → ℝ) :
    c.integrateMap F (c.diffeomorph t) = orderedExponential (F ∘ c.vectors) c.order t := by
  simp only [integrateMap, c.diffeomorph.symm_apply_apply]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
@[simp] theorem integrateMap_one (c : OrderedExponentialCoordinates (I := I) (G := G) ι)
    (F : GroupLieAlgebra I G →ₗ⁅ℝ⁆ GroupLieAlgebra I' G') : c.integrateMap F 1 = 1 := by
  simp only [integrateMap, c.symm_one, orderedExponential_zero]

omit [FiniteDimensional ℝ E] in
/-- The constructed candidate is smooth by the finite-product formula. -/
theorem contMDiff_integrateMap (c : OrderedExponentialCoordinates (I := I) (G := G) ι)
    (F : GroupLieAlgebra I G →ₗ⁅ℝ⁆ GroupLieAlgebra I' G') :
    ContMDiff I I' ∞ (c.integrateMap F) :=
  (contMDiff_orderedExponential (F ∘ c.vectors) c.order).comp c.diffeomorph.symm.contMDiff

set_option backward.isDefEq.respectTransparency false in
/-- The explicit coordinate candidate preserves every actual invariant field. -/
theorem mfderiv_integrateMap_mulInvariantVectorField
    (c : OrderedExponentialCoordinates (I := I) (G := G) ι)
    (F : GroupLieAlgebra I G →ₗ⁅ℝ⁆ GroupLieAlgebra I' G')
    (g : G) (v : GroupLieAlgebra I G) :
    mfderiv I I' (c.integrateMap F) g (mulInvariantVectorField v g) =
      mulInvariantVectorField (F v) (c.integrateMap F g) := by
  obtain ⟨t, rfl⟩ := c.diffeomorph.surjective g
  let A := c.diffeomorph.mfderivToContinuousLinearEquiv (by simp) t
  let u : ι → ℝ := A.symm (mulInvariantVectorField v (c.diffeomorph t))
  have hu : mfderiv 𝓘(ℝ, ι → ℝ) I c.diffeomorph t u =
      mulInvariantVectorField v (c.diffeomorph t) := A.apply_symm_apply _
  have hfun : orderedExponential c.vectors c.order = c.diffeomorph :=
    funext fun s => (c.apply_eq s).symm
  have hsrc : leftTrivializedDifferential (I := I) (J := 𝓘(ℝ, ι → ℝ))
      (orderedExponential c.vectors c.order) t u = v := by
    rw [hfun]
    change (leftTranslateTangentEquiv (I := I) (c.diffeomorph t)).symm
      (mfderiv 𝓘(ℝ, ι → ℝ) I c.diffeomorph t u) = v
    rw [hu]
    exact (leftTranslateTangentEquiv (I := I) (c.diffeomorph t)).symm_apply_apply v
  have htar := lieHom_leftTrivializedDifferential_orderedExponential F
    c.vectors c.order t u
  rw [hsrc] at htar
  have hd : mfderiv 𝓘(ℝ, ι → ℝ) I'
      (orderedExponential (F ∘ c.vectors) c.order) t u =
      mulInvariantVectorField (F v) (orderedExponential (F ∘ c.vectors) c.order t) := by
    rw [← leftTranslate_leftTrivializedDifferential
      (orderedExponential (F ∘ c.vectors) c.order) t u, ← htar]
  have hc := congrArg (fun T => T u) (mfderiv_comp (I' := I) t
    ((c.contMDiff_integrateMap F).mdifferentiableAt (by simp))
    (c.diffeomorph.contMDiff.mdifferentiableAt (by simp)))
  have heq : c.integrateMap F ∘ c.diffeomorph =
      orderedExponential (F ∘ c.vectors) c.order :=
    funext fun s => c.integrateMap_diffeomorph F s
  rw [heq] at hc
  change mfderiv 𝓘(ℝ, ι → ℝ) I'
      (orderedExponential (F ∘ c.vectors) c.order) t u =
    mfderiv I I' (c.integrateMap F) (c.diffeomorph t)
      (mfderiv 𝓘(ℝ, ι → ℝ) I c.diffeomorph t u) at hc
  rw [hu] at hc
  change mfderiv I I' (c.integrateMap F) (c.diffeomorph t)
    (mulInvariantVectorField v (c.diffeomorph t)) =
    mulInvariantVectorField (F v) (c.integrateMap F (c.diffeomorph t))
  erw [c.integrateMap_diffeomorph]
  exact hc.symm.trans hd

/-- Integration of a tangent Lie homomorphism as an actual smooth group homomorphism. -/
def integrateHom (c : OrderedExponentialCoordinates (I := I) (G := G) ι)
    (F : GroupLieAlgebra I G →ₗ⁅ℝ⁆ GroupLieAlgebra I' G') : G →* G' := by
  let _ : ContractibleSpace G := c.contractibleSpace
  let f : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I' G' :=
    { toLinearMap := F.toLinearMap
      cont := (show E →ₗ[ℝ] E' from F.toLinearMap).continuous_of_finiteDimensional }
  exact monoidHomOfInvariantFields (c.integrateMap F) (c.contMDiff_integrateMap F)
    (c.integrateMap_one F) f (c.mfderiv_integrateMap_mulInvariantVectorField F)

@[simp] theorem integrateHom_apply (c : OrderedExponentialCoordinates (I := I) (G := G) ι)
    (F : GroupLieAlgebra I G →ₗ⁅ℝ⁆ GroupLieAlgebra I' G') (g : G) :
    c.integrateHom F g = c.integrateMap F g := rfl

/-- The integrated homomorphism is smooth. -/
theorem contMDiff_integrateHom (c : OrderedExponentialCoordinates (I := I) (G := G) ι)
    (F : GroupLieAlgebra I G →ₗ⁅ℝ⁆ GroupLieAlgebra I' G') :
    ContMDiff I I' ∞ (c.integrateHom F) := c.contMDiff_integrateMap F

set_option backward.isDefEq.respectTransparency false in
/-- The integrated homomorphism has exactly the input tangent Lie map as its differential. -/
theorem homTangentMap_integrateHom (c : OrderedExponentialCoordinates (I := I) (G := G) ι)
    (F : GroupLieAlgebra I G →ₗ⁅ℝ⁆ GroupLieAlgebra I' G') (v : GroupLieAlgebra I G) :
    homTangentMap (I := I) (I' := I') (c.integrateHom F) v = F v := by
  change mfderiv I I' (c.integrateMap F) 1 v = F v
  have h := c.mfderiv_integrateMap_mulInvariantVectorField F 1 v
  rw [mulInvariantVectorField_one] at h
  have he : (fun x : G' => c.integrateMap F 1 * x) = id := by
    funext x
    simp only [c.integrateMap_one, one_mul, id_eq]
  change _ = mfderiv I' I' (fun x : G' => c.integrateMap F 1 * x) 1 (F v) at h
  rw [he, mfderiv_id] at h
  exact h

end OrderedExponentialCoordinates
end LieGroup
