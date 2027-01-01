/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.BamlerKleinerSmale.Normalization.Naturality
import RicciFlow.Geometry.Manifold.SmoothMapPullback
import RicciFlow.Geometry.Metric.SmoothMetricPullbackTopology

/-!
# Symmetries and fixed-map families of intrinsic normalization

Actual input isometries preserve the selected exponent and metric without
preserving a supplied representative. Fixed diffeomorphism pullback also
preserves the full smooth family and arbitrary-filter laws, even with arbitrary
pointwise valid alternate representatives of the pulled metrics.
-/

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry RoundThreeSphere

namespace SphericalNormalization

private local instance : Fact (Module.finrank ℝ Ambient = 3 + 1) := ⟨by simp [Ambient]⟩

variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
  [T2Space N] [CompactSpace N]

/-- Every actual self-isometry of the input fixes its selected smooth exponent. -/
theorem selectedExponent_comp_eq_of_isometry
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ = conformalMetric g η)
    (A : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)
    (hA : Diffeomorph.pullbackMetricCross g A = g) :
    (selectedExponent g η (coordinatesOfDiffeomorph ψ)).comp A.toContMDiffMap =
      selectedExponent g η (coordinatesOfDiffeomorph ψ) := by
  have h := selectedExponent_pullback_of_roundRepresentatives g η ψ A η ψ hψ
    (by rw [hA]; exact hψ)
  rw [hA] at h
  exact h.symm

/-- Every actual input isometry preserves the actual normalized candidate metric. -/
theorem candidateMetric_pullback_eq_of_isometry
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ = conformalMetric g η)
    (A : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)
    (hA : Diffeomorph.pullbackMetricCross g A = g) :
    Diffeomorph.pullbackMetricCross (candidateMetric g η (coordinatesOfDiffeomorph ψ)) A =
      candidateMetric g η (coordinatesOfDiffeomorph ψ) := by
  have h := candidateMetric_pullback_of_roundRepresentatives g η ψ A η ψ hψ
    (by rw [hA]; exact hψ)
  rw [hA] at h
  exact h.symm

/-- Fixed pullback preserves smooth-exponent continuity under arbitrary valid alternate choices. -/
theorem continuous_selectedExponent_pullback_of_roundRepresentatives
    (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N) {P : Type*} [TopologicalSpace P]
    {g : P → SmoothRiemannianMetric 𝓘(ℝ, F) N}
    {η : P → C^∞⟮𝓘(ℝ, F), N; ℝ⟯} {ψ : P → N ≃ₘ⟮𝓘(ℝ, F), 𝓡 3⟯ Carrier}
    {θ : P → C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {χ : P → M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier}
    (hg : Continuous g) (hη : Continuous η)
    (hψ : Continuous (fun p => coordinatesOfDiffeomorph (ψ p)))
    (hrψ : ∀ p, Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) (ψ p) =
      conformalMetric (g p) (η p))
    (hrχ : ∀ p, Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) (χ p) =
      conformalMetric (Diffeomorph.pullbackMetricCross (g p) Φ) (θ p)) :
    Continuous (fun p => selectedExponent (Diffeomorph.pullbackMetricCross (g p) Φ)
      (θ p) (coordinatesOfDiffeomorph (χ p))) := by
  have he : (fun p => selectedExponent (Diffeomorph.pullbackMetricCross (g p) Φ)
      (θ p) (coordinatesOfDiffeomorph (χ p))) =
      fun p => (selectedExponent (g p) (η p) (coordinatesOfDiffeomorph (ψ p))).comp
        Φ.toContMDiffMap := funext fun p =>
    selectedExponent_pullback_of_roundRepresentatives (g p) (η p) (ψ p) Φ
      (θ p) (χ p) (hrψ p) (hrχ p)
  rw [he]
  exact (SmoothMapTopology.continuous_precomp Φ.toContMDiffMap).comp
    (continuous_selectedExponent_of_continuous hg hη hψ)

/-- Fixed pullback preserves actual metric continuity under arbitrary valid alternate choices. -/
theorem continuous_candidateMetric_pullback_of_roundRepresentatives
    (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N) {P : Type*} [TopologicalSpace P]
    {g : P → SmoothRiemannianMetric 𝓘(ℝ, F) N}
    {η : P → C^∞⟮𝓘(ℝ, F), N; ℝ⟯} {ψ : P → N ≃ₘ⟮𝓘(ℝ, F), 𝓡 3⟯ Carrier}
    {θ : P → C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {χ : P → M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier}
    (hg : Continuous g) (hη : Continuous η)
    (hψ : Continuous (fun p => coordinatesOfDiffeomorph (ψ p)))
    (hrψ : ∀ p, Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) (ψ p) =
      conformalMetric (g p) (η p))
    (hrχ : ∀ p, Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) (χ p) =
      conformalMetric (Diffeomorph.pullbackMetricCross (g p) Φ) (θ p)) :
    Continuous (fun p => candidateMetric (Diffeomorph.pullbackMetricCross (g p) Φ)
      (θ p) (coordinatesOfDiffeomorph (χ p))) := by
  have he : (fun p => candidateMetric (Diffeomorph.pullbackMetricCross (g p) Φ)
      (θ p) (coordinatesOfDiffeomorph (χ p))) =
      fun p => Diffeomorph.pullbackMetricCross
        (candidateMetric (g p) (η p) (coordinatesOfDiffeomorph (ψ p))) Φ := funext fun p =>
    candidateMetric_pullback_of_roundRepresentatives (g p) (η p) (ψ p) Φ
      (θ p) (χ p) (hrψ p) (hrχ p)
  rw [he]
  exact (SmoothRiemannianMetric.continuous_pullbackMetricCross Φ).comp
    (continuous_candidateMetric_of_continuous hg hη hψ)

/-- Arbitrary-filter selected-exponent limits survive fixed pullback and pointwise valid choices. -/
theorem tendsto_selectedExponent_pullback_of_roundRepresentatives
    (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N) {P : Type*} {l : Filter P}
    {g : P → SmoothRiemannianMetric 𝓘(ℝ, F) N} {g₀ : SmoothRiemannianMetric 𝓘(ℝ, F) N}
    {η : P → C^∞⟮𝓘(ℝ, F), N; ℝ⟯} {η₀ : C^∞⟮𝓘(ℝ, F), N; ℝ⟯}
    {ψ : P → N ≃ₘ⟮𝓘(ℝ, F), 𝓡 3⟯ Carrier} {ψ₀ : N ≃ₘ⟮𝓘(ℝ, F), 𝓡 3⟯ Carrier}
    {θ : P → C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {θ₀ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    {χ : P → M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier} {χ₀ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier}
    (hg : Tendsto g l (𝓝 g₀)) (hη : Tendsto η l (𝓝 η₀))
    (hψ : Tendsto (fun p => coordinatesOfDiffeomorph (ψ p)) l
      (𝓝 (coordinatesOfDiffeomorph ψ₀)))
    (hrψ : ∀ p, Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) (ψ p) =
      conformalMetric (g p) (η p))
    (hrχ : ∀ p, Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) (χ p) =
      conformalMetric (Diffeomorph.pullbackMetricCross (g p) Φ) (θ p))
    (hrψ₀ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ₀ = conformalMetric g₀ η₀)
    (hrχ₀ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) χ₀ =
      conformalMetric (Diffeomorph.pullbackMetricCross g₀ Φ) θ₀) :
    Tendsto (fun p => selectedExponent (Diffeomorph.pullbackMetricCross (g p) Φ)
      (θ p) (coordinatesOfDiffeomorph (χ p))) l
      (𝓝 (selectedExponent (Diffeomorph.pullbackMetricCross g₀ Φ) θ₀
        (coordinatesOfDiffeomorph χ₀))) := by
  have he : (fun p => selectedExponent (Diffeomorph.pullbackMetricCross (g p) Φ)
      (θ p) (coordinatesOfDiffeomorph (χ p))) =
      fun p => (selectedExponent (g p) (η p) (coordinatesOfDiffeomorph (ψ p))).comp
        Φ.toContMDiffMap := funext fun p =>
    selectedExponent_pullback_of_roundRepresentatives (g p) (η p) (ψ p) Φ
      (θ p) (χ p) (hrψ p) (hrχ p)
  rw [he, selectedExponent_pullback_of_roundRepresentatives g₀ η₀ ψ₀ Φ θ₀ χ₀ hrψ₀ hrχ₀]
  exact ((SmoothMapTopology.continuous_precomp Φ.toContMDiffMap).tendsto _).comp
    (tendsto_selectedExponent hg hη hψ)

/-- Arbitrary-filter actual metric limits survive fixed pullback and pointwise valid choices. -/
theorem tendsto_candidateMetric_pullback_of_roundRepresentatives
    (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N) {P : Type*} {l : Filter P}
    {g : P → SmoothRiemannianMetric 𝓘(ℝ, F) N} {g₀ : SmoothRiemannianMetric 𝓘(ℝ, F) N}
    {η : P → C^∞⟮𝓘(ℝ, F), N; ℝ⟯} {η₀ : C^∞⟮𝓘(ℝ, F), N; ℝ⟯}
    {ψ : P → N ≃ₘ⟮𝓘(ℝ, F), 𝓡 3⟯ Carrier} {ψ₀ : N ≃ₘ⟮𝓘(ℝ, F), 𝓡 3⟯ Carrier}
    {θ : P → C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {θ₀ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    {χ : P → M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier} {χ₀ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier}
    (hg : Tendsto g l (𝓝 g₀)) (hη : Tendsto η l (𝓝 η₀))
    (hψ : Tendsto (fun p => coordinatesOfDiffeomorph (ψ p)) l
      (𝓝 (coordinatesOfDiffeomorph ψ₀)))
    (hrψ : ∀ p, Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) (ψ p) =
      conformalMetric (g p) (η p))
    (hrχ : ∀ p, Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) (χ p) =
      conformalMetric (Diffeomorph.pullbackMetricCross (g p) Φ) (θ p))
    (hrψ₀ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ₀ = conformalMetric g₀ η₀)
    (hrχ₀ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) χ₀ =
      conformalMetric (Diffeomorph.pullbackMetricCross g₀ Φ) θ₀) :
    Tendsto (fun p => candidateMetric (Diffeomorph.pullbackMetricCross (g p) Φ)
      (θ p) (coordinatesOfDiffeomorph (χ p))) l
      (𝓝 (candidateMetric (Diffeomorph.pullbackMetricCross g₀ Φ) θ₀
        (coordinatesOfDiffeomorph χ₀))) := by
  have he : (fun p => candidateMetric (Diffeomorph.pullbackMetricCross (g p) Φ)
      (θ p) (coordinatesOfDiffeomorph (χ p))) =
      fun p => Diffeomorph.pullbackMetricCross
        (candidateMetric (g p) (η p) (coordinatesOfDiffeomorph (ψ p))) Φ := funext fun p =>
    candidateMetric_pullback_of_roundRepresentatives (g p) (η p) (ψ p) Φ
      (θ p) (χ p) (hrψ p) (hrχ p)
  rw [he, candidateMetric_pullback_of_roundRepresentatives g₀ η₀ ψ₀ Φ θ₀ χ₀ hrψ₀ hrχ₀]
  exact ((SmoothRiemannianMetric.continuous_pullbackMetricCross Φ).tendsto _).comp
    (tendsto_candidateMetric hg hη hψ)

end SphericalNormalization
