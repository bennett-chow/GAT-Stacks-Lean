/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.SmoothMetricCoverDescent
import RicciFlow.Geometry.Metric.SmoothMetricConformalTopology

/-! # Conformal change and actual scalar and metric cover descent -/

noncomputable section
open Set
open scoped Manifold ContDiff
open DifferentialGeometry.Geometry

namespace DifferentialGeometry.SmoothRiemannianMetric

variable {E M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]

omit [T2Space N] in
/-- Local metric pullback commutes with actual smooth conformal change. -/
theorem localPullMetric_conformalMetric
    (π : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (u : C^∞⟮𝓘(ℝ, E), N; ℝ⟯) :
    localPullMetric (conformalMetric g u) π hπ =
      conformalMetric (localPullMetric g π hπ) (u.comp π) := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [localPullMetric_inner, conformalMetric_inner, conformalMetric_inner,
    localPullMetric_inner]
  rfl

omit [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] in
/-- An invariant metric and invariant smooth exponent give an invariant metric. -/
theorem conformalMetric_mem_deckInvariant
    (π : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π)
    (g : deckInvariant π hπ) (u : SmoothMapTopology.deckInvariant π) :
    conformalMetric g.val u.val ∈ deckInvariant π hπ := by
  intro d
  rw [pullback_conformalMetric, g.property d]
  congr 1
  ext x
  exact u.property d x

/-- Conformal change acts on the actual invariant metric and scalar subtypes. -/
def deckConformalMetric (π : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π)
    (g : deckInvariant π hπ) (u : SmoothMapTopology.deckInvariant π) :
    deckInvariant π hπ :=
  ⟨conformalMetric g.val u.val, conformalMetric_mem_deckInvariant π hπ g u⟩

omit [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] in
/-- Invariant conformal change is jointly continuous in the actual subtype topologies. -/
theorem continuous_deckConformalMetric
    (π : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π) :
    Continuous (fun q : deckInvariant π hπ × SmoothMapTopology.deckInvariant π =>
      deckConformalMetric π hπ q.1 q.2) :=
  (continuous_conformalMetric_of_continuous
    (continuous_subtype_val.comp continuous_snd)
    (continuous_subtype_val.comp continuous_fst)).subtype_mk _

/-- Metric descent and the actual continuous linear scalar descent commute with
conformal change, as an equality of the existing smooth metrics. -/
theorem deckPullbackEquiv_symm_conformalMetric
    (π : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π)
    (hsurj : Function.Surjective π) (hreg : deck.FiberTransitive π)
    (g : deckInvariant π hπ) (u : SmoothMapTopology.deckInvariant π) :
    (deckPullbackEquiv π hπ hsurj hreg).symm (deckConformalMetric π hπ g u) =
      conformalMetric ((deckPullbackEquiv π hπ hsurj hreg).symm g)
        ((SmoothMapTopology.deckPullbackContinuousLinearEquiv π hπ hsurj hreg).symm u) := by
  apply localPullMetric_injective_of_surjective π hπ hsurj
  have hi (h : deckInvariant π hπ) :
      localPullMetric ((deckPullbackEquiv π hπ hsurj hreg).symm h) π hπ = h.val :=
    congrArg Subtype.val ((deckPullbackEquiv π hπ hsurj hreg).apply_symm_apply h)
  rw [hi, localPullMetric_conformalMetric, hi]
  change conformalMetric g.val u.val = _
  congr 1
  ext x
  exact (SmoothMapTopology.deckPullbackContinuousLinearEquiv_symm_apply
    π hπ hsurj hreg u x).symm

/-- Actual metric and scalar descent followed by conformal change is jointly continuous. -/
theorem continuous_descendedConformalMetric
    (π : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π)
    (hsurj : Function.Surjective π) (hreg : deck.FiberTransitive π) :
    Continuous (fun q : deckInvariant π hπ × SmoothMapTopology.deckInvariant π =>
      conformalMetric ((deckPullbackHomeomorph π hπ hsurj hreg).symm q.1)
        ((SmoothMapTopology.deckPullbackContinuousLinearEquiv π hπ hsurj hreg).symm q.2)) :=
  continuous_conformalMetric_of_continuous
    ((SmoothMapTopology.deckPullbackContinuousLinearEquiv π hπ hsurj hreg).symm.continuous.comp
      continuous_snd)
    ((deckPullbackHomeomorph π hπ hsurj hreg).symm.continuous.comp continuous_fst)

end DifferentialGeometry.SmoothRiemannianMetric
