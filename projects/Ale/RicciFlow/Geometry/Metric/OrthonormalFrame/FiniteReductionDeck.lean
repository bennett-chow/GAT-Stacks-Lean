/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.OrthonormalFrame.FiniteReductionSmooth
import DifferentialGeometry.Bundle.Principal.Topology
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Topology.Algebra.ConstMulAction

/-! # Actual smooth deck transformations of the finite reduction

The subgroup acts by its original left principal action. Its deck maps are
actual diffeomorphisms for the pinned covering manifold structure. The
coframe equivariance is exact and keeps the original multiplication order.
-/

noncomputable section
open Bundle Filter Set
open scoped Manifold ContDiff Topology
namespace FiberBundle.SmoothCoframeAtlas
open DifferentialGeometry.Topology.Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {ι : Type*} (A : SmoothCoframeAtlas I F V ι) (K : Subgroup (F ≃ₗᵢ[ℝ] F)) [Finite K]
  (hK : ∀ i j x, x ∈ A.domain i → x ∈ A.domain j →
    (A.coframe i x).symm.trans (A.coframe j x) ∈ K)

private def reductionDeckHomeomorph (g : K) :
    (A.reductionCore K hK).TotalSpace ≃ₜ (A.reductionCore K hK).TotalSpace := by
  let : ∀ x, Torsor K ((A.reductionCore K hK).Fiber x) := A.reductionFiberTorsor K hK
  let := A.reductionCore_isPrincipalBundle K hK
  have hc (a : K) : Continuous (fun z : (A.reductionCore K hK).TotalSpace =>
      (⟨z.1, a * (show K from z.2)⟩ : (A.reductionCore K hK).TotalSpace)) :=
    Bundle.IsPrincipalBundle.continuous_totalSpace_smul.comp
      (continuous_const.prodMk continuous_id)
  exact
    { toFun := fun z => ⟨z.1, g * (show K from z.2)⟩
      invFun := fun z => ⟨z.1, g⁻¹ * (show K from z.2)⟩
      left_inv := fun z => by
        cases z with
        | mk x u =>
          apply congrArg (TotalSpace.mk x)
          exact inv_mul_cancel_left g (show K from u)
      right_inv := fun z => by
        cases z with
        | mk x u =>
          apply congrArg (TotalSpace.mk x)
          exact mul_inv_cancel_left g (show K from u)
      continuous_toFun := hc g
      continuous_invFun := hc g⁻¹ }

/-- The actual subgroup left action defines a smooth deck transformation of
the original finite reduction cover. -/
def reductionDeck (g : K) :
    letI := coveringChartedSpace (H := H)
      (A.reductionCore_isCoveringMap K hK).isLocalHomeomorph
    Diffeomorph I I (A.reductionCore K hK).TotalSpace
      (A.reductionCore K hK).TotalSpace ∞ := by
  let hp := (A.reductionCore_isCoveringMap K hK).isLocalHomeomorph
  let := coveringChartedSpace (H := H) hp
  refine
    { toEquiv := (A.reductionDeckHomeomorph K hK g).toEquiv
      contMDiff_toFun := ?_
      contMDiff_invFun := ?_ }
  · intro z
    apply covering_lift_contMDiffAt hp I
      (A.reductionDeckHomeomorph K hK g).continuous.continuousAt
    exact (covering_projection_contMDiff hp I) z
  · intro z
    apply covering_lift_contMDiffAt hp I
      (A.reductionDeckHomeomorph K hK g).symm.continuous.continuousAt
    exact (covering_projection_contMDiff hp I) z

/-- The deck transformation is literally the original principal action. -/
theorem reductionDeck_apply (g : K) (z : (A.reductionCore K hK).TotalSpace) :
    A.reductionDeck K hK g z = ⟨z.1, g * (show K from z.2)⟩ := rfl

/-- The tautological coframe transforms by the same constant orthogonal
subgroup element, in its actual left-action order. -/
theorem reductionCoframe_deck (g : K) (z : (A.reductionCore K hK).TotalSpace) :
    A.reductionCoframe K hK (A.reductionDeck K hK g z).1
      (A.reductionDeck K hK g z).2 =
      (A.reductionCoframe K hK z.1 z.2).trans (g : F ≃ₗᵢ[ℝ] F) := by
  ext v
  rfl

/-- The actual left deck transformations form a homomorphism, with their
literal composition order. -/
def reductionDeckHom : K →* ((A.reductionCore K hK).TotalSpace ≃ₜ
    (A.reductionCore K hK).TotalSpace) where
  toFun g := A.reductionDeckHomeomorph K hK g
  map_one' := by
    apply Homeomorph.ext
    intro z
    cases z with
    | mk x u =>
      apply congrArg (TotalSpace.mk x)
      exact one_mul (show K from u)
  map_mul' g h := by
    apply Homeomorph.ext
    intro z
    cases z with
    | mk x u =>
      apply congrArg (TotalSpace.mk x)
      exact mul_assoc g h (show K from u)

end FiberBundle.SmoothCoframeAtlas
