/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.BamlerKleinerSmale.Normalization.Descent
import RicciFlow.BamlerKleinerSmale.Normalization.Scaling
import DifferentialGeometry.Geometry.Metric.PullbackScaling

/-!
# Positive scaling of actual quotient normalization

The existing scalar descent sends the upstairs half-log shift to exactly the
same constant downstairs. The actual quotient candidate is invariant under
positive metric scaling, with arbitrary valid alternate representatives. The
family and filter statements use the full installed smooth topologies.
-/

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry RoundThreeSphere

namespace SphericalNormalization

private local instance : Fact (Module.finrank ℝ Ambient = 3 + 1) := ⟨by simp [Ambient]⟩

variable {E M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [CompactSpace M]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]

omit [CompactSpace M] [T2Space N] in
/-- The genuine local pullback of a scaled metric has the translated actual round representative. -/
theorem roundRepresentative_scaledLift
    (π : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ =
      conformalMetric (localPullMetric g π hπ) η)
    (a : ℝ) (ha : 0 < a) :
    Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ =
      conformalMetric (localPullMetric (scaleMetric a ha g) π hπ)
        (η - ContMDiffMap.const (Real.log a / 2)) := by
  rw [localPullMetric_scaleMetric]
  exact roundRepresentative_scaleMetric (localPullMetric g π hπ) η ψ hψ a ha

omit [T2Space N] in
/-- Actual scalar descent preserves the half-log shift for any valid scaled representative. -/
theorem descendedSelectedExponent_scaleMetric_of_roundRepresentatives
    (π : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π)
    (hsurj : Function.Surjective π) (hreg : deck.FiberTransitive π)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (η θ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ χ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ =
      conformalMetric (localPullMetric g π hπ) η)
    (a : ℝ) (ha : 0 < a)
    (hχ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) χ =
      conformalMetric (localPullMetric (scaleMetric a ha g) π hπ) θ) :
    descendedSelectedExponent π hπ hsurj hreg (scaleMetric a ha g) θ χ hχ =
      descendedSelectedExponent π hπ hsurj hreg g η ψ hψ -
        ContMDiffMap.const (Real.log a / 2) := by
  have hc : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) χ =
      conformalMetric (scaleMetric a ha (localPullMetric g π hπ)) θ := by
    simpa only [localPullMetric_scaleMetric] using hχ
  ext y
  obtain ⟨x, rfl⟩ := hsurj y
  change descendedSelectedExponent π hπ hsurj hreg (scaleMetric a ha g) θ χ hχ (π x) =
    descendedSelectedExponent π hπ hsurj hreg g η ψ hψ (π x) - Real.log a / 2
  rw [descendedSelectedExponent_apply, descendedSelectedExponent_apply,
    localPullMetric_scaleMetric]
  exact congrArg (fun u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ => u x)
    (selectedExponent_scaleMetric_of_roundRepresentatives
      (localPullMetric g π hπ) η θ ψ χ hψ a ha hc)

omit [T2Space N] in
/-- The actual normalized quotient metric is invariant under positive metric tensor scaling. -/
theorem descendedCandidateMetric_scaleMetric_of_roundRepresentatives
    (π : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π)
    (hsurj : Function.Surjective π) (hreg : deck.FiberTransitive π)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (η θ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ χ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ =
      conformalMetric (localPullMetric g π hπ) η)
    (a : ℝ) (ha : 0 < a)
    (hχ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) χ =
      conformalMetric (localPullMetric (scaleMetric a ha g) π hπ) θ) :
    descendedCandidateMetric π hπ hsurj hreg (scaleMetric a ha g) θ χ hχ =
      descendedCandidateMetric π hπ hsurj hreg g η ψ hψ := by
  unfold descendedCandidateMetric
  rw [descendedSelectedExponent_scaleMetric_of_roundRepresentatives
    π hπ hsurj hreg g η θ ψ χ hψ a ha hχ]
  exact SmoothRiemannianMetric.conformalMetric_scaleMetric_sub g a ha _

omit [T2Space N] in
/-- The prescribed translated representative yields exactly the translated downstairs exponent. -/
theorem descendedSelectedExponent_scaleMetric
    (π : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π)
    (hsurj : Function.Surjective π) (hreg : deck.FiberTransitive π)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ =
      conformalMetric (localPullMetric g π hπ) η)
    (a : ℝ) (ha : 0 < a) :
    descendedSelectedExponent π hπ hsurj hreg (scaleMetric a ha g)
      (η - ContMDiffMap.const (Real.log a / 2)) ψ
      (roundRepresentative_scaledLift π hπ g η ψ hψ a ha) =
      descendedSelectedExponent π hπ hsurj hreg g η ψ hψ -
        ContMDiffMap.const (Real.log a / 2) :=
  descendedSelectedExponent_scaleMetric_of_roundRepresentatives π hπ hsurj hreg g η
    (η - ContMDiffMap.const (Real.log a / 2)) ψ ψ hψ a ha
    (roundRepresentative_scaledLift π hπ g η ψ hψ a ha)

omit [T2Space N] in
/-- The explicit scaled-lift representative yields the same actual quotient candidate. -/
theorem descendedCandidateMetric_scaleMetric
    (π : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π)
    (hsurj : Function.Surjective π) (hreg : deck.FiberTransitive π)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ =
      conformalMetric (localPullMetric g π hπ) η)
    (a : ℝ) (ha : 0 < a) :
    descendedCandidateMetric π hπ hsurj hreg (scaleMetric a ha g)
      (η - ContMDiffMap.const (Real.log a / 2)) ψ
      (roundRepresentative_scaledLift π hπ g η ψ hψ a ha) =
      descendedCandidateMetric π hπ hsurj hreg g η ψ hψ :=
  descendedCandidateMetric_scaleMetric_of_roundRepresentatives π hπ hsurj hreg g η
    (η - ContMDiffMap.const (Real.log a / 2)) ψ ψ hψ a ha
    (roundRepresentative_scaledLift π hπ g η ψ hψ a ha)

/-- Actual descended exponents remain continuous under varying positive scales
and arbitrary valid scaled representatives. -/
theorem continuous_scaledDescendedSelectedExponent_of_roundRepresentatives
    (π : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π)
    (hsurj : Function.Surjective π) (hreg : deck.FiberTransitive π)
    {P : Type*} [TopologicalSpace P]
    {g : P → SmoothRiemannianMetric 𝓘(ℝ, E) N}
    {η θ : P → C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    {ψ χ : P → M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier}
    (hg : Continuous g) (hη : Continuous η)
    (hψ : Continuous (fun p => coordinatesOfDiffeomorph (ψ p)))
    (hrψ : ∀ p, Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) (ψ p) =
      conformalMetric (localPullMetric (g p) π hπ) (η p))
    (a : P → ℝ) (ha : ∀ p, 0 < a p) (hca : Continuous a)
    (hrχ : ∀ p, Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) (χ p) =
      conformalMetric (localPullMetric (scaleMetric (a p) (ha p) (g p)) π hπ) (θ p)) :
    Continuous (fun p => descendedSelectedExponent π hπ hsurj hreg
      (scaleMetric (a p) (ha p) (g p)) (θ p) (χ p) (hrχ p)) := by
  have hc (p : P) : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) (χ p) =
      conformalMetric (scaleMetric (a p) (ha p) (localPullMetric (g p) π hπ)) (θ p) := by
    simpa only [localPullMetric_scaleMetric] using hrχ p
  have ht : Continuous (fun p => selectedExponent
      (localPullMetric (scaleMetric (a p) (ha p) (g p)) π hπ)
      (θ p) (coordinatesOfDiffeomorph (χ p))) := by
    simpa only [localPullMetric_scaleMetric, Function.comp_def] using
      continuous_scaledSelectedExponent_of_roundRepresentatives
        ((SmoothRiemannianMetric.continuous_localPullMetric π hπ).comp hg)
        hη hψ hrψ a ha hca hc
  exact (SmoothMapTopology.deckPullbackContinuousLinearEquiv
    π hπ hsurj hreg).symm.continuous.comp (ht.subtype_mk _)

/-- Actual descended candidate metrics are continuous even for arbitrary positive scale choices. -/
theorem continuous_scaledDescendedCandidateMetric_of_roundRepresentatives
    (π : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π)
    (hsurj : Function.Surjective π) (hreg : deck.FiberTransitive π)
    {P : Type*} [TopologicalSpace P]
    {g : P → SmoothRiemannianMetric 𝓘(ℝ, E) N}
    {η θ : P → C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    {ψ χ : P → M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier}
    (hg : Continuous g) (hη : Continuous η)
    (hψ : Continuous (fun p => coordinatesOfDiffeomorph (ψ p)))
    (hrψ : ∀ p, Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) (ψ p) =
      conformalMetric (localPullMetric (g p) π hπ) (η p))
    (a : P → ℝ) (ha : ∀ p, 0 < a p)
    (hrχ : ∀ p, Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) (χ p) =
      conformalMetric (localPullMetric (scaleMetric (a p) (ha p) (g p)) π hπ) (θ p)) :
    Continuous (fun p => descendedCandidateMetric π hπ hsurj hreg
      (scaleMetric (a p) (ha p) (g p)) (θ p) (χ p) (hrχ p)) := by
  have he (p : P) := descendedCandidateMetric_scaleMetric_of_roundRepresentatives
    π hπ hsurj hreg (g p) (η p) (θ p) (ψ p) (χ p) (hrψ p) (a p) (ha p) (hrχ p)
  simp_rw [he]
  exact continuous_descendedCandidateMetric_of_roundRepresentatives
    π hπ hsurj hreg hg hη hψ hrψ hrψ

/-- Arbitrary filters preserve the actual descended exponent under convergent positive scales. -/
theorem tendsto_scaledDescendedSelectedExponent_of_roundRepresentatives
    (π : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π)
    (hsurj : Function.Surjective π) (hreg : deck.FiberTransitive π)
    {P : Type*} {l : Filter P}
    {g : P → SmoothRiemannianMetric 𝓘(ℝ, E) N} {g₀ : SmoothRiemannianMetric 𝓘(ℝ, E) N}
    {η θ : P → C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {η₀ θ₀ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    {ψ χ : P → M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier}
    {ψ₀ χ₀ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier}
    (hg : Tendsto g l (𝓝 g₀)) (hη : Tendsto η l (𝓝 η₀))
    (hψ : Tendsto (fun p => coordinatesOfDiffeomorph (ψ p)) l
      (𝓝 (coordinatesOfDiffeomorph ψ₀)))
    (hrψ : ∀ p, Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) (ψ p) =
      conformalMetric (localPullMetric (g p) π hπ) (η p))
    (hrψ₀ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ₀ =
      conformalMetric (localPullMetric g₀ π hπ) η₀)
    (a : P → ℝ) (ha : ∀ p, 0 < a p) (a₀ : ℝ) (ha₀ : 0 < a₀)
    (hca : Tendsto a l (𝓝 a₀))
    (hrχ : ∀ p, Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) (χ p) =
      conformalMetric (localPullMetric (scaleMetric (a p) (ha p) (g p)) π hπ) (θ p))
    (hrχ₀ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) χ₀ =
      conformalMetric (localPullMetric (scaleMetric a₀ ha₀ g₀) π hπ) θ₀) :
    Tendsto (fun p => descendedSelectedExponent π hπ hsurj hreg
      (scaleMetric (a p) (ha p) (g p)) (θ p) (χ p) (hrχ p)) l
      (𝓝 (descendedSelectedExponent π hπ hsurj hreg
        (scaleMetric a₀ ha₀ g₀) θ₀ χ₀ hrχ₀)) := by
  have hc (p : P) : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) (χ p) =
      conformalMetric (scaleMetric (a p) (ha p) (localPullMetric (g p) π hπ)) (θ p) := by
    simpa only [localPullMetric_scaleMetric] using hrχ p
  have hc₀ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) χ₀ =
      conformalMetric (scaleMetric a₀ ha₀ (localPullMetric g₀ π hπ)) θ₀ := by
    simpa only [localPullMetric_scaleMetric] using hrχ₀
  apply ((SmoothMapTopology.deckPullbackContinuousLinearEquiv
    π hπ hsurj hreg).symm.continuous.tendsto _).comp
  apply tendsto_subtype_rng.mpr
  simpa only [localPullMetric_scaleMetric, Function.comp_def] using
    tendsto_scaledSelectedExponent_of_roundRepresentatives
      (((SmoothRiemannianMetric.continuous_localPullMetric π hπ).tendsto _).comp hg)
      hη hψ hrψ hrψ₀ a ha a₀ ha₀ hca hc hc₀

/-- The actual quotient candidate has filter limits without convergence of scale choices. -/
theorem tendsto_scaledDescendedCandidateMetric_of_roundRepresentatives
    (π : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π)
    (hsurj : Function.Surjective π) (hreg : deck.FiberTransitive π)
    {P : Type*} {l : Filter P}
    {g : P → SmoothRiemannianMetric 𝓘(ℝ, E) N} {g₀ : SmoothRiemannianMetric 𝓘(ℝ, E) N}
    {η θ : P → C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {η₀ θ₀ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    {ψ χ : P → M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier}
    {ψ₀ χ₀ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier}
    (hg : Tendsto g l (𝓝 g₀)) (hη : Tendsto η l (𝓝 η₀))
    (hψ : Tendsto (fun p => coordinatesOfDiffeomorph (ψ p)) l
      (𝓝 (coordinatesOfDiffeomorph ψ₀)))
    (hrψ : ∀ p, Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) (ψ p) =
      conformalMetric (localPullMetric (g p) π hπ) (η p))
    (hrψ₀ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ₀ =
      conformalMetric (localPullMetric g₀ π hπ) η₀)
    (a : P → ℝ) (ha : ∀ p, 0 < a p) (a₀ : ℝ) (ha₀ : 0 < a₀)
    (hrχ : ∀ p, Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) (χ p) =
      conformalMetric (localPullMetric (scaleMetric (a p) (ha p) (g p)) π hπ) (θ p))
    (hrχ₀ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) χ₀ =
      conformalMetric (localPullMetric (scaleMetric a₀ ha₀ g₀) π hπ) θ₀) :
    Tendsto (fun p => descendedCandidateMetric π hπ hsurj hreg
      (scaleMetric (a p) (ha p) (g p)) (θ p) (χ p) (hrχ p)) l
      (𝓝 (descendedCandidateMetric π hπ hsurj hreg
        (scaleMetric a₀ ha₀ g₀) θ₀ χ₀ hrχ₀)) := by
  have he (p : P) := descendedCandidateMetric_scaleMetric_of_roundRepresentatives
    π hπ hsurj hreg (g p) (η p) (θ p) (ψ p) (χ p) (hrψ p) (a p) (ha p) (hrχ p)
  rw [descendedCandidateMetric_scaleMetric_of_roundRepresentatives
    π hπ hsurj hreg g₀ η₀ θ₀ ψ₀ χ₀ hrψ₀ a₀ ha₀ hrχ₀]
  simp_rw [he]
  exact tendsto_descendedCandidateMetric_of_roundRepresentatives
    π hπ hsurj hreg hg hη hψ hrψ hrψ hrψ₀ hrψ₀

end SphericalNormalization
