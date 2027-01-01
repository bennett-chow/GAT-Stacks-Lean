/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.GlobalHermitianCurvature.Support.CurvatureLocalFormula

/-! Smooth metric and section transport on the actual native pullback bundle. -/
noncomputable section
open Bundle Set Manifold DifferentialGeometry ComplexManifold
open scoped TensorProduct ContDiff Manifold Topology BigOperators
open DifferentialGeometry.ComplexDifferential
open GlobalHermitianTensorPower GlobalHermitianTensorMetric
open DifferentialGeometry.ComplexDifferential.GlobalHermitianSectionCapacity
open HermitianCurvatureGeometry
open FCapacityPotentialRicciFlowProof FCapacityReferenceVolumeRicciProof

namespace HermitianCurvatureCandidates
universe uE uM uF uV uE₂ uN
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M]
/-- The compatible real smooth structure of the original complex manifold. -/
local instance pullbackTargetRealManifold : IsManifold 𝓘(ℝ, E) ∞ M := compatibleRealIsManifold

variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  {V : M → Type uV} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)]
  {E₂ : Type uE₂} [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
  {N : Type uN} [TopologicalSpace N] [ChartedSpace E₂ N]
  [IsManifold 𝓘(ℂ, E₂) ∞ N]
/-- The compatible real smooth structure of the original complex manifold. -/
local instance pullbackSourceRealManifold : IsManifold 𝓘(ℝ, E₂) ∞ N := compatibleRealIsManifold
variable (p : C^∞⟮𝓘(ℂ, E₂), N; 𝓘(ℂ, E), M⟯)
/-- Native instance used by this proof, with the original bundle algebra and topology. -/
local instance pullbackFiberAddCommGroup (y : N) : AddCommGroup ((p *ᵖ V) y) :=
  inferInstanceAs (AddCommGroup (V (p y)))
/-- Native instance used by this proof, with the original bundle algebra and topology. -/
local instance pullbackFiberScalarTower (y : N) : IsScalarTower ℝ ℂ ((p *ᵖ V) y) :=
  inferInstanceAs (IsScalarTower ℝ ℂ (V (p y)))
/-- Native instance used by this proof, with the original bundle algebra and topology. -/
local instance pullbackFiberAddTopology (y : N) : IsTopologicalAddGroup ((p *ᵖ V) y) :=
  inferInstanceAs (IsTopologicalAddGroup (V (p y)))
/-- Native instance used by this proof, with the original bundle algebra and topology. -/
local instance pullbackFiberComplexScalar (y : N) : ContinuousSMul ℂ ((p *ᵖ V) y) :=
  inferInstanceAs (ContinuousSMul ℂ (V (p y)))
/-- Native instance used by this proof, with the original bundle algebra and topology. -/
local instance pullbackFiberRealScalar (y : N) : ContinuousConstSMul ℝ ((p *ᵖ V) y) :=
  inferInstanceAs (ContinuousConstSMul ℝ (V (p y)))
/-- Native instance used by this proof, with the original bundle algebra and topology. -/
local instance pullbackRealBundle : VectorBundle ℝ F (p *ᵖ V) := native_vectorBundle_real (p *ᵖ V)
/-- Native instance used by this proof, with the original bundle algebra and topology. -/
local instance pullbackRealSmooth : ContMDiffVectorBundle ∞ F (p *ᵖ V) 𝓘(ℝ, E₂) :=
  native_contMDiffVectorBundle_real (p *ᵖ V)

/-- Pulling a genuine native metric back preserves the given fibre topology. -/
def pulledNativeMetric (h : Metric (E := E) (F := F) (V := V)) :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E₂) ∞ F (p *ᵖ V) where
  inner y := h.inner (p y)
  symm y := h.symm (p y)
  pos y := h.pos (p y)
  isVonNBounded y := h.isVonNBounded (p y)
  contMDiff := by
    intro y
    apply (contMDiffAt_section (s := fun b =>
      (show (p *ᵖ V) b →L[ℝ] (p *ᵖ V) b →L[ℝ] ℝ from h.inner (p b))) y).2
    have hs := h.contMDiff (p y)
    rw [contMDiffAt_section] at hs
    have hr : ContMDiff 𝓘(ℝ, E₂) 𝓘(ℝ, E) ∞ p := fun z =>
      (contMDiffOn_restrict_scalars p.contMDiff.contMDiffOn).contMDiffAt
        (isOpen_univ.mem_nhds (mem_univ z))
    have ht := hs.comp y (hr y)
    convert ht using 1
    funext z
    ext v w
    let e := trivializationAt F V (p y)
    by_cases hz : p z ∈ e.baseSet
    · have hz' : z ∈ (e.pullback p).baseSet := hz
      have hs' (u : F) : (e.pullback p).symmL ℝ z u = e.symmL ℝ (p z) u := by
        rw [(e.pullback p).symmL_apply hz', e.symmL_apply hz,
          (e.pullback p).symm_apply hz']
        rfl
      dsimp only [e] at hz hz' hs'
      simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
        Trivialization.continuousLinearMapAt, hom_trivializationAt_baseSet,
        FiberBundle.pullback_trivializationAt', Trivialization.pullback_baseSet,
        Trivial.fiberBundle_trivializationAt', Trivial.trivialization,
        Trivial.homeomorphProd, TotalSpace.toProd, inter_univ, mem_preimage, hz,
        Trivialization.coe_linearMapAt_of_mem, mem_univ, Trivialization.coe_mk,
        Homeomorph.toOpenPartialHomeomorph_apply, Equiv.toHomeomorphOfIsInducing_apply,
        Equiv.coe_fn_mk, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_mk',
        LinearMap.coe_mk, AddHom.coe_mk, hs', Trivialization.symmL_apply,
        Trivialization.coe_linearMapAt, Function.comp_apply, ↓reduceIte]
      change h.inner (p z) ((e.pullback p).symmL ℝ z v) (e.symm (p z) w) =
        h.inner (p z) (e.symm (p z) v) (e.symm (p z) w)
      exact congrArg (fun a => h.inner (p z) a (e.symm (p z) w))
        ((hs' v).trans (e.symmL_apply hz v))
    · dsimp only [e] at hz
      simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
        Trivialization.continuousLinearMapAt, Trivialization.coe_linearMapAt,
        Trivial.trivialization, hz]


omit [IsManifold 𝓘(ℂ, E) ∞ M] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℂ (V x)] [∀ x, ContinuousConstSMul ℝ (V x)]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)] [IsManifold 𝓘(ℂ, E₂) ∞ N] in
/-- Pullback sections map smoothly to the original bundle, with no injectivity requirement. -/
theorem pulledSection_into_original {n : ℕ} {U : Set (Model n)}
    {a : Model n → N} (ha : ContMDiffOn 𝓘(ℂ, Model n) 𝓘(ℂ, E₂) ∞ a U)
    {s : ∀ z, (p *ᵖ V) (a z)}
    (hs : ContMDiffOn 𝓘(ℂ, Model n) ((𝓘(ℂ, E₂)).prod 𝓘(ℂ, F)) ∞
      (fun z => TotalSpace.mk' F (a z) (s z)) U) :
    ContMDiffOn 𝓘(ℂ, Model n) ((𝓘(ℂ, E)).prod 𝓘(ℂ, F)) ∞
      (fun z => TotalSpace.mk' F (p (a z)) (s z)) U := by
  intro z hz
  have ht := hs z hz
  rw [contMDiffWithinAt_totalSpace] at ht ⊢
  exact ⟨p.contMDiff.contMDiffAt.comp_contMDiffWithinAt z (ha z hz), ht.2⟩
end HermitianCurvatureCandidates
