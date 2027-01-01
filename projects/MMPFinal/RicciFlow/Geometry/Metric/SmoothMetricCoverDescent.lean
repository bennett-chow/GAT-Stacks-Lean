/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.SmoothMapDeckDescent
import RicciFlow.Geometry.Metric.SmoothMetricLocalPullbackTopology
import DifferentialGeometry.Geometry.Metric.Quotient

/-!
# Actual smooth metric descent through the deck group

Fiber transitivity identifies genuine deck invariance with the compatibility
condition of the existing metric descent producer. Pullback and this actual
producer give inverse maps, without compactness or nonemptiness assumptions.
-/

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Geometry DifferentialGeometry.Tensor0SBundle

namespace DifferentialGeometry.SmoothRiemannianMetric

variable {E M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]

/-- The actual metrics invariant under all genuine deck transformations. -/
def deckInvariant (π : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π) :
    Set (SmoothRiemannianMetric 𝓘(ℝ, E) M) :=
  {g | ∀ d : deck π, Diffeomorph.pullbackMetricCross g (deck.diffeomorph hπ d) = g}

omit [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] in
/-- Genuine deck invariance makes the existing local pushforward inner products
independent of the chosen lift. -/
theorem compatible_of_mem_deckInvariant (π : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π)
    (hreg : deck.FiberTransitive π) (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : g ∈ deckInvariant π hπ) : metricFiberCompatible g π hπ := by
  intro x y hxy
  obtain ⟨d, rfl⟩ := hreg y x hxy.symm
  have hm : Diffeomorph.pullbackMetric g (deck.diffeomorph hπ d) = g := by
    rw [← Diffeomorph.pullbackMetricCross_eq_pullbackMetric]
    exact hg d
  exact localPushInner_eq_of_fiber_preserving_isometry g π hπ
    (deck.diffeomorph hπ d) (funext (deck.proj_smul d)) hm y

omit [T2Space N] in
/-- Every actual metric pullback is invariant under the genuine deck group. -/
theorem localPullMetric_mem_deckInvariant
    (π : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) :
    localPullMetric g π hπ ∈ deckInvariant π hπ := by
  intro d
  rw [Diffeomorph.pullbackMetricCross_eq_pullbackMetric]
  exact pullbackMetric_localPullMetric_of_comp_eq g π hπ
    (deck.diffeomorph hπ d) (funext (deck.proj_smul d))

/-- For a surjective regular local diffeomorphism, deck invariance is exactly the
compatibility condition of the actual metric producer. -/
theorem mem_deckInvariant_iff_compatible
    (π : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π)
    (hsurj : Function.Surjective π) (hreg : deck.FiberTransitive π)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    g ∈ deckInvariant π hπ ↔ metricFiberCompatible g π hπ := by
  refine ⟨compatible_of_mem_deckInvariant π hπ hreg g, fun hg => ?_⟩
  rw [← localPullMetric_descendedMetric g π hπ hsurj hg]
  exact localPullMetric_mem_deckInvariant π hπ _

omit [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] in
/-- The actual invariant metric locus is closed in the full smooth topology. -/
theorem isClosed_deckInvariant (π : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π) :
    IsClosed (deckInvariant π hπ) := by
  have heq : deckInvariant π hπ =
      {g | ∀ d : deck π, ∀ x : M,
        metricTensorField (Diffeomorph.pullbackMetricCross g (deck.diffeomorph hπ d)) x =
          metricTensorField g x} := by
    ext g
    constructor
    · intro hg d x
      rw [hg d]
    · intro hg d
      apply SmoothRiemannianMetric.ext_inner
      intro x v w
      exact congrArg (fun T => T ![v, w]) (hg d x)
  rw [heq]
  simp only [ofPred_forall]
  refine isClosed_iInter fun d => isClosed_iInter fun x => isClosed_eq ?_ ?_
  · exact (SmoothTensorTopology.continuous_eval_at x).comp
      (continuous_metricTensorField.comp (pullbackHomeomorph (deck.diffeomorph hπ d)).continuous)
  · exact (SmoothTensorTopology.continuous_eval_at x).comp continuous_metricTensorField

/-- Pullback is an equivalence onto the actual invariant metrics, whose inverse
is the pinned geometric metric descent construction. -/
def deckPullbackEquiv (π : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π)
    (hsurj : Function.Surjective π) (hreg : deck.FiberTransitive π) :
    SmoothRiemannianMetric 𝓘(ℝ, E) N ≃ deckInvariant π hπ where
  toFun g := ⟨localPullMetric g π hπ, localPullMetric_mem_deckInvariant π hπ g⟩
  invFun g := descendedMetric g.val π hπ hsurj
    (compatible_of_mem_deckInvariant π hπ hreg g.val g.property)
  left_inv _ :=  localPullMetric_injective_of_surjective π hπ hsurj
    (localPullMetric_descendedMetric _ π hπ hsurj _)
  right_inv _ :=  Subtype.ext (localPullMetric_descendedMetric _ π hπ hsurj _)

/-- The forward map is the existing local metric pullback. -/
theorem deckPullbackEquiv_apply (π : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π)
    (hsurj : Function.Surjective π) (hreg : deck.FiberTransitive π)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) :
    (deckPullbackEquiv π hπ hsurj hreg g).val = localPullMetric g π hπ := rfl

/-- The inverse map is literally the existing geometric descent producer. -/
theorem deckPullbackEquiv_symm_apply (π : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π)
    (hsurj : Function.Surjective π) (hreg : deck.FiberTransitive π)
    (g : deckInvariant π hπ) :
    (deckPullbackEquiv π hπ hsurj hreg).symm g = descendedMetric g.val π hπ hsurj
      (compatible_of_mem_deckInvariant π hπ hreg g.val g.property) := rfl

/-- The descended metric evaluates by the inverse tangent derivative at every lift. -/
theorem deckPullbackEquiv_symm_inner (π : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π)
    (hsurj : Function.Surjective π) (hreg : deck.FiberTransitive π)
    (g : deckInvariant π hπ) (x : M) (v w : TangentSpace 𝓘(ℝ, E) (π x)) :
    ((deckPullbackEquiv π hπ hsurj hreg).symm g).inner (π x) v w =
      g.val.inner x ((hπ.mfderivToContinuousLinearEquiv (by decide) x).symm v)
        ((hπ.mfderivToContinuousLinearEquiv (by decide) x).symm w) := by
  rw [deckPullbackEquiv_symm_apply, descendedMetric_inner,
    descendedInner_eq_localPushInner _ _ _ _
      (compatible_of_mem_deckInvariant π hπ hreg g.val g.property), localPushInner_apply]

/-- Actual local metric pullback is a homeomorphism onto the genuine deck-invariant
subtype; its inverse is the existing metric descent producer. -/
def deckPullbackHomeomorph (π : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π)
    (hsurj : Function.Surjective π) (hreg : deck.FiberTransitive π) :
    SmoothRiemannianMetric 𝓘(ℝ, E) N ≃ₜ deckInvariant π hπ where
  toEquiv := deckPullbackEquiv π hπ hsurj hreg
  continuous_toFun := (continuous_localPullMetric π hπ).subtype_mk _
  continuous_invFun := (continuous_localPullMetric_iff π hπ hsurj _).mp (by
    have he : (fun g : deckInvariant π hπ => localPullMetric
        ((deckPullbackEquiv π hπ hsurj hreg).symm g) π hπ) = Subtype.val :=
      funext fun g => congrArg Subtype.val
        ((deckPullbackEquiv π hπ hsurj hreg).apply_symm_apply g)
    change Continuous (fun g : deckInvariant π hπ => localPullMetric
      ((deckPullbackEquiv π hπ hsurj hreg).symm g) π hπ)
    rw [he]
    exact continuous_subtype_val)

/-- The forward homeomorphism is literally the actual local metric pullback. -/
theorem deckPullbackHomeomorph_apply (π : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π)
    (hsurj : Function.Surjective π) (hreg : deck.FiberTransitive π)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) :
    (deckPullbackHomeomorph π hπ hsurj hreg g).val = localPullMetric g π hπ := rfl

/-- The inverse homeomorphism retains exactly the pinned metric descent producer. -/
theorem deckPullbackHomeomorph_symm_apply (π : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π)
    (hsurj : Function.Surjective π) (hreg : deck.FiberTransitive π)
    (g : deckInvariant π hπ) :
    (deckPullbackHomeomorph π hπ hsurj hreg).symm g = descendedMetric g.val π hπ hsurj
      (compatible_of_mem_deckInvariant π hπ hreg g.val g.property) := rfl

/-- Metric descent preserves and reflects continuity for arbitrary parameter spaces. -/
theorem continuous_metricDescent_iff
    (π : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π)
    (hsurj : Function.Surjective π) (hreg : deck.FiberTransitive π)
    {P : Type*} [TopologicalSpace P] (g : P → deckInvariant π hπ) :
    Continuous (fun p => (deckPullbackHomeomorph π hπ hsurj hreg).symm (g p)) ↔
      Continuous g := by
  constructor
  · intro hg
    simpa only [Function.comp_def, Homeomorph.apply_symm_apply] using
      (deckPullbackHomeomorph π hπ hsurj hreg).continuous.comp hg
  · exact fun hg => (deckPullbackHomeomorph π hπ hsurj hreg).symm.continuous.comp hg

/-- Actual metric descent preserves and reflects arbitrary-filter convergence. -/
theorem tendsto_metricDescent_iff
    (π : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π)
    (hsurj : Function.Surjective π) (hreg : deck.FiberTransitive π)
    {P : Type*} (g : P → deckInvariant π hπ) (l : Filter P) (g₀ : deckInvariant π hπ) :
    Tendsto (fun p => (deckPullbackHomeomorph π hπ hsurj hreg).symm (g p)) l
      (𝓝 ((deckPullbackHomeomorph π hπ hsurj hreg).symm g₀)) ↔ Tendsto g l (𝓝 g₀) := by
  constructor
  · intro hg
    simpa only [Function.comp_def, Homeomorph.apply_symm_apply] using
      ((deckPullbackHomeomorph π hπ hsurj hreg).continuous.tendsto _).comp hg
  · exact fun hg => ((deckPullbackHomeomorph π hπ hsurj hreg).symm.continuous.tendsto _).comp hg

end DifferentialGeometry.SmoothRiemannianMetric
