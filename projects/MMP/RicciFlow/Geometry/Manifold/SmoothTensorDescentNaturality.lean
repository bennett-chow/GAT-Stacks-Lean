/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.SmoothTensorDeckDescentTopology
import RicciFlow.Geometry.Manifold.SmoothTensorWeights
import RicciFlow.Geometry.Metric.SmoothMetricCoverDescent

/-!
# Scalar and metric naturality of actual two-tensor descent

The full tensor construction agrees with actual scalar multiplication and the
existing geometric metric descent. These are consequences of literal pullback
and inverse formulas, not definitions restricted to metric tensors.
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

omit [T2Space N] in
/-- Tensor pullback commutes with genuine pullback of a nonconstant smooth weight. -/
theorem localPullbackLM_weight (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (u : C^∞⟮𝓘(ℝ, E), N; ℝ⟯)
    (A : Tensor0SField ∞ 2 (I := 𝓘(ℝ, E)) (M := N)) :
    localPullbackLM π₀ (weight u A) = weight (u.comp π₀) (localPullbackLM π₀ A) := by
  apply DFunLike.ext
  intro x
  apply tensor0SSpace_ext 2 x
  intro slots
  simp only [localPullbackLM_apply_slots, weight_apply, Tensor0SSpace.smul_apply]
  rfl

omit [T2Space M] [T2Space N] in
/-- Weighting by a downstairs function preserves actual fiber compatibility. -/
theorem weight_comp_mem_compatibleSubmodule
    (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀)
    (u : C^∞⟮𝓘(ℝ, E), N; ℝ⟯) (A : compatibleSubmodule π₀ hπ₀) :
    weight (u.comp π₀) A.val ∈ compatibleSubmodule π₀ hπ₀ := by
  have hp (x : M) : localPushforwardValue π₀ hπ₀ x (weight (u.comp π₀) A.val x) =
      u (π₀ x) • localPushforwardValue π₀ hπ₀ x (A.val x) := by
    apply tensor0SSpace_ext 2 (π₀ x)
    intro slots
    simp only [localPushforwardValue_apply_slots, weight_apply, Tensor0SSpace.smul_apply]
    rfl
  have hc {a b : N} (h : a = b) (c : ℝ) (T : Tensor0SSpace 2 𝓘(ℝ, E) a) :
      h ▸ (c • T) = c • (h ▸ T) := by cases h; rfl
  intro x y hxy
  rw [hp, hp, hc, A.property x y hxy, hxy]

/-- The actual compatible tensor weighted by a downstairs smooth function. -/
def compatibleWeight (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀)
    (u : C^∞⟮𝓘(ℝ, E), N; ℝ⟯)
    (A : compatibleSubmodule π₀ hπ₀) : compatibleSubmodule π₀ hπ₀ :=
  ⟨weight (u.comp π₀) A.val, weight_comp_mem_compatibleSubmodule π₀ hπ₀ u A⟩

/-- Descent commutes with downstairs smooth weighting without deck transitivity. -/
theorem desc_weight (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀)
    (hsurj : Function.Surjective π₀) (u : C^∞⟮𝓘(ℝ, E), N; ℝ⟯)
    (A : compatibleSubmodule π₀ hπ₀) :
    desc π₀ hπ₀ hsurj (compatibleWeight π₀ hπ₀ u A) =
      weight u (desc π₀ hπ₀ hsurj A) := by
  apply localPullbackLM_injective π₀ hπ₀ hsurj
  rw [localPullbackLM_desc, localPullbackLM_weight, localPullbackLM_desc]
  rfl

omit [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] in
/-- Actual invariant scalar multiplication retains genuine tensor deck invariance. -/
theorem weight_mem_deckInvariant (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀)
    (u : SmoothMapTopology.deckInvariant π₀) (A : deckInvariant π₀ hπ₀) :
    weight u.val A.val ∈ deckInvariant π₀ hπ₀ := by
  intro d
  rw [localPullbackLM_weight, A.property d]
  have hu : u.val.comp (deck.diffeomorph hπ₀ d).toContMDiffMap = u.val := by
    ext x
    exact u.property d x
  rw [hu]

/-- The actual weighted invariant tensor, with no sign or symmetry restriction. -/
def deckInvariantWeight (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀)
    (u : SmoothMapTopology.deckInvariant π₀) (A : deckInvariant π₀ hπ₀) :
    deckInvariant π₀ hπ₀ := ⟨weight u.val A.val, weight_mem_deckInvariant π₀ hπ₀ u A⟩

/-- Actual tensor descent commutes with the existing smooth scalar descent producer. -/
theorem deckDescent_weight (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀)
    (hsurj : Function.Surjective π₀) (hreg : deck.FiberTransitive π₀)
    (u : SmoothMapTopology.deckInvariant π₀) (A : deckInvariant π₀ hπ₀) :
    (deckPullbackCLE π₀ hπ₀ hsurj hreg).symm (deckInvariantWeight π₀ hπ₀ u A) =
      weight ((SmoothMapTopology.deckPullbackContinuousLinearEquiv π₀ hπ₀ hsurj hreg).symm u)
        ((deckPullbackCLE π₀ hπ₀ hsurj hreg).symm A) := by
  apply localPullbackLM_injective π₀ hπ₀ hsurj
  have hA : localPullbackLM π₀ ((deckPullbackCLE π₀ hπ₀ hsurj hreg).symm A) = A.val :=
    congrArg Subtype.val ((deckPullbackCLE π₀ hπ₀ hsurj hreg).apply_symm_apply A)
  have hu : ((SmoothMapTopology.deckPullbackContinuousLinearEquiv π₀ hπ₀ hsurj hreg).symm u).comp
      π₀ = u.val := by
    ext x
    exact SmoothMapTopology.deckPullbackContinuousLinearEquiv_symm_apply π₀ hπ₀ hsurj hreg u x
  rw [localPullbackLM_weight, hA, hu]
  exact congrArg Subtype.val
    ((deckPullbackCLE π₀ hπ₀ hsurj hreg).apply_symm_apply (deckInvariantWeight π₀ hπ₀ u A))

end SmoothTensorTopology

namespace DifferentialGeometry.SmoothRiemannianMetric

open SmoothTensorTopology
variable {E M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]

omit [T2Space N] in
/-- The tensor of an actual local metric pullback is the full tensor pullback. -/
theorem metricTensorField_localPullMetric
    (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) :
    metricTensorField (localPullMetric g π₀ hπ₀) = localPullbackLM π₀ (metricTensorField g) := by
  apply DFunLike.ext
  intro x
  apply tensor0SSpace_ext 2 x
  intro slots
  simp only [metricTensorField_apply, localPullMetric_inner, localPullbackLM_apply_slots]

omit [T2Space M] [T2Space N] in
/-- Compatibility of a geometric metric implies compatibility of its actual tensor. -/
theorem metricTensorField_compatible
    (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : metricFiberCompatible g π₀ hπ₀) :
    tensorFiberCompatible π₀ hπ₀ (metricTensorField g) := by
  have hp (x : M) (slots : Fin 2 → TangentSpace 𝓘(ℝ, E) (π₀ x)) :
      localPushforwardValue π₀ hπ₀ x (metricTensorField g x) slots =
        localPushInner g π₀ hπ₀ x (slots 0) (slots 1) := by
    simp only [localPushforwardValue_apply_slots, metricTensorField_apply, localPushInner_apply]
  have hc {a b : N} (h : a = b) (T : Tensor0SSpace 2 𝓘(ℝ, E) a)
      (B : TangentSpace 𝓘(ℝ, E) a →L[ℝ] TangentSpace 𝓘(ℝ, E) a →L[ℝ] ℝ)
      (he : ∀ slots, T slots = B (slots 0) (slots 1))
      (slots : Fin 2 → TangentSpace 𝓘(ℝ, E) b) :
      (h ▸ T) slots = (h ▸ B) (slots 0) (slots 1) := by
    cases h
    exact he slots
  intro x y hxy
  apply tensor0SSpace_ext 2 (π₀ y)
  intro slots
  rw [hc hxy _ _ (hp x), hg x y hxy, hp y]

/-- Full tensor descent agrees with the tensor of the pinned geometric metric descent. -/
theorem tensor_desc_metricTensorField
    (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀)
    (hsurj : Function.Surjective π₀) (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : metricFiberCompatible g π₀ hπ₀) :
    SmoothTensorTopology.desc π₀ hπ₀ hsurj
      ⟨metricTensorField g, metricTensorField_compatible π₀ hπ₀ g hg⟩ =
      metricTensorField (descendedMetric g π₀ hπ₀ hsurj hg) := by
  apply localPullbackLM_injective π₀ hπ₀ hsurj
  rw [localPullbackLM_desc, ← metricTensorField_localPullMetric π₀ hπ₀,
    localPullMetric_descendedMetric]

omit [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] in
/-- The tensor of a genuinely invariant metric is genuinely tensor invariant. -/
theorem metricTensorField_mem_deckInvariant
    (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀)
    (g : deckInvariant π₀ hπ₀) :
    metricTensorField g.val ∈ SmoothTensorTopology.deckInvariant π₀ hπ₀ := by
  intro d
  rw [localPullbackLM_diffeomorph, ← metricTensorField_pullbackMetricCross, g.property d]

/-- The actual invariant metric and tensor inverse constructions commute. -/
theorem tensor_deckDescent_metricTensorField
    (π₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ₀ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π₀)
    (hsurj : Function.Surjective π₀) (hreg : deck.FiberTransitive π₀)
    (g : deckInvariant π₀ hπ₀) :
    (deckPullbackCLE π₀ hπ₀ hsurj hreg).symm
      ⟨metricTensorField g.val, metricTensorField_mem_deckInvariant π₀ hπ₀ g⟩ =
      metricTensorField ((deckPullbackHomeomorph π₀ hπ₀ hsurj hreg).symm g) := by
  exact tensor_desc_metricTensorField π₀ hπ₀ hsurj g.val
    (compatible_of_mem_deckInvariant π₀ hπ₀ hreg g.val g.property)

end DifferentialGeometry.SmoothRiemannianMetric
