/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.SmoothTensorCoverDescent
import RicciFlow.Geometry.Manifold.SmoothTensorLocalPullbackTopology

/-!
# Continuous linear equivalences for genuine smooth two-tensor descent

The full smooth section topology makes actual pullback an embedding. Its
inverse on compatible sections is the local-inverse descent construction.
Fiber transitivity identifies that image with the closed genuine deck-invariant
submodule. No metric or positivity hypothesis enters these results.
-/

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle

namespace SmoothTensorTopology

variable {E M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]

/-- Actual compatible tensor descent is continuous in every spatial order. -/
theorem continuous_desc (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀)
    (hsurj : Function.Surjective π₀) : Continuous (desc π₀ hπ₀ hsurj) := by
  apply (continuous_localPullbackLM_iff π₀ hπ₀ hsurj _).mp
  have he : (fun A : compatibleSubmodule π₀ hπ₀ =>
      localPullbackLM π₀ (desc π₀ hπ₀ hsurj A)) = Subtype.val :=
    funext (localPullbackLM_desc π₀ hπ₀ hsurj)
  rw [he]
  exact continuous_subtype_val

/-- Pullback and actual compatible descent form a continuous linear equivalence. -/
def compatiblePullbackCLE (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀)
    (hsurj : Function.Surjective π₀) :
    Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := N) ≃L[ℝ] compatibleSubmodule π₀ hπ₀ where
  toLinearEquiv := compatiblePullbackLinearEquiv π₀ hπ₀ hsurj
  continuous_toFun := (continuous_localPullbackLM π₀).subtype_mk _
  continuous_invFun := continuous_desc π₀ hπ₀ hsurj

/-- The compatible continuous linear equivalence uses the actual pullback. -/
theorem compatiblePullbackCLE_apply (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀)
    (hsurj : Function.Surjective π₀)
    (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := N)) :
    (compatiblePullbackCLE π₀ hπ₀ hsurj A).val = localPullbackLM π₀ A := rfl

/-- The inverse is literally the constructed smooth tensor descent. -/
theorem compatiblePullbackCLE_symm_apply (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀)
    (hsurj : Function.Surjective π₀) (A : compatibleSubmodule π₀ hπ₀) :
    (compatiblePullbackCLE π₀ hπ₀ hsurj).symm A = desc π₀ hπ₀ hsurj A := rfl

/-- Compatible descent preserves and reflects continuity on every parameter space. -/
theorem continuous_desc_iff (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀)
    (hsurj : Function.Surjective π₀)
    {P : Type*} [TopologicalSpace P] (A : P → compatibleSubmodule π₀ hπ₀) :
    Continuous (fun p => desc π₀ hπ₀ hsurj (A p)) ↔ Continuous A := by
  constructor
  · intro hA
    have h := (compatiblePullbackCLE π₀ hπ₀ hsurj).continuous.comp hA
    simpa only [Function.comp_def, ← compatiblePullbackCLE_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply] using h
  · exact fun hA => (continuous_desc π₀ hπ₀ hsurj).comp hA

/-- Compatible descent preserves and reflects convergence along arbitrary filters. -/
theorem tendsto_desc_iff (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀)
    (hsurj : Function.Surjective π₀)
    {P : Type*} (A : P → compatibleSubmodule π₀ hπ₀) (l : Filter P)
    (A₀ : compatibleSubmodule π₀ hπ₀) :
    Tendsto (fun p => desc π₀ hπ₀ hsurj (A p)) l (𝓝 (desc π₀ hπ₀ hsurj A₀)) ↔
      Tendsto A l (𝓝 A₀) := by
  constructor
  · intro hA
    have h := ((compatiblePullbackCLE π₀ hπ₀ hsurj).continuous.tendsto _).comp hA
    simpa only [Function.comp_def, ← compatiblePullbackCLE_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply] using h
  · exact fun hA => ((continuous_desc π₀ hπ₀ hsurj).tendsto _).comp hA

omit [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] in
/-- The genuine invariant submodule is closed in the full smooth section topology. -/
theorem isClosed_deckInvariant (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀) :
    IsClosed (deckInvariant π₀ hπ₀ :
      Set (Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M))) := by
  have heq : (deckInvariant π₀ hπ₀ :
      Set (Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := M))) =
      {A | ∀ d : deck π₀, ∀ x : M,
        localPullbackLM (deck.diffeomorph hπ₀ d).toContMDiffMap A x = A x} := by
    ext A
    constructor
    · intro hA d x
      rw [hA d]
    · intro hA d
      exact ContMDiffSection.ext (fun x => hA d x)
  rw [heq]
  simp only [ofPred_forall]
  refine isClosed_iInter fun d => isClosed_iInter fun x => isClosed_eq ?_ ?_
  · exact (continuous_eval_at x).comp
      (continuous_localPullbackLM (deck.diffeomorph hπ₀ d).toContMDiffMap)
  · exact continuous_eval_at x

/-- Genuine deck-invariant tensors have the actual continuous linear descent inverse. -/
def deckPullbackCLE (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀)
    (hsurj : Function.Surjective π₀) (hreg : deck.FiberTransitive π₀) :
    Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := N) ≃L[ℝ] deckInvariant π₀ hπ₀ where
  toLinearEquiv := deckPullbackLinearEquiv π₀ hπ₀ hsurj hreg
  continuous_toFun := (continuous_localPullbackLM π₀).subtype_mk _
  continuous_invFun := (continuous_localPullbackLM_iff π₀ hπ₀ hsurj _).mp (by
    have he : (fun A : deckInvariant π₀ hπ₀ => localPullbackLM π₀
        ((deckPullbackLinearEquiv π₀ hπ₀ hsurj hreg).symm A)) = Subtype.val :=
      funext fun A => congrArg Subtype.val
        ((deckPullbackLinearEquiv π₀ hπ₀ hsurj hreg).apply_symm_apply A)
    change Continuous (fun A : deckInvariant π₀ hπ₀ => localPullbackLM π₀
      ((deckPullbackLinearEquiv π₀ hπ₀ hsurj hreg).symm A))
    rw [he]
    exact continuous_subtype_val)

/-- The deck equivalence uses the literal smooth tensor pullback. -/
theorem deckPullbackCLE_apply (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀)
    (hsurj : Function.Surjective π₀) (hreg : deck.FiberTransitive π₀)
    (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := N)) :
    (deckPullbackCLE π₀ hπ₀ hsurj hreg A).val = localPullbackLM π₀ A := rfl

/-- The deck equivalence inverse is the local-inverse smooth descent producer. -/
theorem deckPullbackCLE_symm_apply (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀)
    (hsurj : Function.Surjective π₀) (hreg : deck.FiberTransitive π₀)
    (A : deckInvariant π₀ hπ₀) :
    (deckPullbackCLE π₀ hπ₀ hsurj hreg).symm A = desc π₀ hπ₀ hsurj
      ⟨A.val, compatible_of_mem_deckInvariant π₀ hπ₀ hreg A.val A.property⟩ := rfl

/-- Every inverse value is computed at any lift by the actual inverse derivative. -/
theorem deckPullbackCLE_symm_apply_slots (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀)
    (hsurj : Function.Surjective π₀) (hreg : deck.FiberTransitive π₀)
    (A : deckInvariant π₀ hπ₀) (x : M)
    (slots : Fin 2 → TangentSpace 𝓘(ℝ, E) (π₀ x)) :
    (deckPullbackCLE π₀ hπ₀ hsurj hreg).symm A (π₀ x) slots =
      A.val x (fun j => (hπ₀.mfderivToContinuousLinearEquiv (by decide) x).symm (slots j)) :=
  desc_apply_slots π₀ hπ₀ hsurj _ x slots

/-- Actual deck descent preserves and reflects continuity for every parameter space. -/
theorem continuous_tensorDescent_iff (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀)
    (hsurj : Function.Surjective π₀) (hreg : deck.FiberTransitive π₀)
    {P : Type*} [TopologicalSpace P] (A : P → deckInvariant π₀ hπ₀) :
    Continuous (fun p => (deckPullbackCLE π₀ hπ₀ hsurj hreg).symm (A p)) ↔
      Continuous A := by
  constructor
  · intro hA
    simpa only [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] using
      (deckPullbackCLE π₀ hπ₀ hsurj hreg).continuous.comp hA
  · exact fun hA => (deckPullbackCLE π₀ hπ₀ hsurj hreg).symm.continuous.comp hA

/-- Actual deck descent preserves and reflects convergence along all filters. -/
theorem tendsto_tensorDescent_iff (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀)
    (hsurj : Function.Surjective π₀) (hreg : deck.FiberTransitive π₀)
    {P : Type*} (A : P → deckInvariant π₀ hπ₀) (l : Filter P)
    (A₀ : deckInvariant π₀ hπ₀) :
    Tendsto (fun p => (deckPullbackCLE π₀ hπ₀ hsurj hreg).symm (A p)) l
      (𝓝 ((deckPullbackCLE π₀ hπ₀ hsurj hreg).symm A₀)) ↔ Tendsto A l (𝓝 A₀) := by
  constructor
  · intro hA
    simpa only [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] using
      ((deckPullbackCLE π₀ hπ₀ hsurj hreg).continuous.tendsto _).comp hA
  · exact fun hA => ((deckPullbackCLE π₀ hπ₀ hsurj hreg).symm.continuous.tendsto _).comp hA

end SmoothTensorTopology
