/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FunProp

/-! # Local normal projection onto the fixed limiting comparison manifold

In a coordinate patch of an immersed submanifold, the equation for a normal
displacement has derivative equal to the Gram operator at the embedded point.
Its implicit solution is a local retraction. Uniqueness of the nearby normal
foot allows projections computed in different target charts to be compared.
-/

noncomputable section
open Filter Function ContinuousLinearMap
open scoped Topology ContDiff
namespace RicciFlow.VolumeDichotomy

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The normal equation for a coordinate foot to the embedded target. -/
def closedRegularSliceNormalEquation (e : E → F) (q : F × E) : E :=
  (fderiv ℝ e q.2).adjoint (e q.2 - q.1)

omit [FiniteDimensional ℝ E] in
private theorem smooth_adjoint_derivative (e : E → F) (p : E) (he : ContDiffAt ℝ ∞ e p) :
    ContDiffAt ℝ ∞ (fun x => (fderiv ℝ e x).adjoint) p := by
  let T := (ContinuousLinearMap.adjoint : (E →L[ℝ] F) ≃ₗᵢ⋆[ℝ] (F →L[ℝ] E))
  let adj : (E →L[ℝ] F) →L[ℝ] (F →L[ℝ] E) :=
    { toFun := T
      map_add' := T.map_add
      map_smul' := fun a v => by simp [T]
      cont := T.continuous }
  exact adj.contDiff.contDiffAt.comp p (he.fderiv_right (by simp))

omit [FiniteDimensional ℝ E] in
/-- At every smooth coordinate point the normal equation is jointly smooth
in the ambient argument and the candidate foot. -/
theorem closedRegularSliceNormalEquation.contDiffAt (e : E → F) (q : F × E)
    (he : ContDiffAt ℝ ∞ e q.2) : ContDiffAt ℝ ∞ (closedRegularSliceNormalEquation e) q :=
  ((smooth_adjoint_derivative e q.2 he).comp q contDiffAt_snd).clm_apply
    ((he.comp q contDiffAt_snd).sub contDiffAt_fst)

/-- The partial derivative in the foot variable is invertible at an immersed
point with zero normal displacement. -/
theorem closedRegularSliceNormalEquation.invertible_at_image
    (e : E → F) (p : E) (he : ContDiffAt ℝ ∞ e p) (hi : Injective (fderiv ℝ e p)) :
    (fderiv ℝ (closedRegularSliceNormalEquation e) (e p, p) ∘L .inr ℝ F E).IsInvertible := by
  let B (x : E) := (fderiv ℝ e x).adjoint
  let eqn := closedRegularSliceNormalEquation e
  let A := fderiv ℝ e p
  have hB : ContDiffAt ℝ ∞ B p := smooth_adjoint_derivative e p he
  have smooth := closedRegularSliceNormalEquation.contDiffAt e (e p, p) he
  have hv := (hB.differentiableAt (by decide)).hasFDerivAt.clm_apply
    ((he.differentiableAt (by decide)).hasFDerivAt.sub_const (e p))
  have slice : HasFDerivAt (fun x => eqn (e p, x)) (B p ∘L A) p := by
    apply hv.congr_fderiv
    ext v
    simp [A]
  have partialDeriv := (smooth.differentiableAt (by decide)).hasFDerivAt.comp p
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) (e p) p)
  have same : fderiv ℝ eqn (e p, p) ∘L .inr ℝ F E = B p ∘L A := partialDeriv.unique slice
  have ker : (B p ∘L A).ker = ⊥ :=
    A.ker_adjoint_comp_self.trans (LinearMap.ker_eq_bot.mpr hi)
  have onto : (B p ∘L A).range = ⊤ :=
    (LinearMap.ker_eq_bot_iff_range_eq_top_of_finrank_eq_finrank rfl).mp ker
  rw [show fderiv ℝ (closedRegularSliceNormalEquation e) (e p, p) ∘L .inr ℝ F E =
    B p ∘L A from same]
  exact ⟨ContinuousLinearEquiv.ofBijective _ ker onto, rfl⟩

/-- The normal equation defines a smooth projection germ for every
finite-dimensional immersed chart. Its domain is in the ambient vector
space, and its output is the parameter of the normal foot. -/
theorem closedRegularSlice_exists_normal_projection_germ
    (e : E → F) (p : E) (he : ContDiffAt ℝ ∞ e p) (hi : Injective (fderiv ℝ e p)) :
    ∃ π : F → E, π (e p) = p ∧ ContDiffAt ℝ ∞ π (e p) ∧
      (∀ᶠ z in 𝓝 (e p), (fderiv ℝ e (π z)).adjoint (e (π z) - z) = 0) ∧
      (∀ᶠ q : F × E in 𝓝 (e p, p),
        (fderiv ℝ e q.2).adjoint (e q.2 - q.1) = 0 ↔ π q.1 = q.2) ∧
      ∀ᶠ x in 𝓝 p, π (e x) = x := by
  let eqn := closedRegularSliceNormalEquation e
  have smooth : ContDiffAt ℝ ∞ eqn (e p, p) :=
    closedRegularSliceNormalEquation.contDiffAt e (e p, p) he
  have inv := closedRegularSliceNormalEquation.invertible_at_image e p he hi
  have pos : (∞ : ℕ∞ω) ≠ 0 := by decide
  let π := smooth.implicitFunction pos inv
  have zero : eqn (e p, p) = 0 := by simp [eqn, closedRegularSliceNormalEquation]
  have unique := smooth.eventually_apply_eq_iff_implicitFunction pos inv
  refine ⟨π, smooth.implicitFunction_apply_self pos inv, smooth.contDiffAt_implicitFunction pos inv,
    ?_, ?_, ?_⟩
  · change ∀ᶠ z in 𝓝 (e p), eqn (z, π z) = 0
    simpa only [zero] using smooth.eventually_apply_implicitFunction pos inv
  · change ∀ᶠ q : F × E in 𝓝 (e p, p), eqn q = 0 ↔ π q.1 = q.2
    simpa only [zero] using unique
  · have graph := (he.continuousAt.prodMk continuousAt_id).tendsto.eventually unique
    filter_upwards [graph] with x hx
    exact hx.mp (by simp [eqn, closedRegularSliceNormalEquation])

end RicciFlow.VolumeDichotomy
