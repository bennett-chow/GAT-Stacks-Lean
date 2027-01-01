/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.BamlerKleinerSmale.Normalization.IntrinsicMinimum

/-!
# Independence of the normalization from a supplied round representative

The selected smooth exponent is the unique minimizer over the intrinsic set
of curvature-one exponents. Thus the exponent, metric and minimum value agree
for any two actual representatives. Continuity inherited from one continuous
family is preserved under arbitrary pointwise valid changes of representative.
-/

noncomputable section
open Set MeasureTheory Filter Topology
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry RoundThreeSphere
open DifferentialGeometry.Integral.Measure

namespace SphericalNormalization

private local instance : Fact (Module.finrank ℝ Ambient = 3 + 1) := ⟨by simp [Ambient]⟩

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]

/-- The actual selected smooth exponent is independent of the supplied round representative. -/
theorem selectedExponent_eq_of_roundRepresentatives
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (η θ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ χ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ = conformalMetric g η)
    (hχ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) χ = conformalMetric g θ) :
    selectedExponent g η (coordinatesOfDiffeomorph ψ) =
      selectedExponent g θ (coordinatesOfDiffeomorph χ) :=
  (isMinOn_intrinsicObjective_iff g θ χ hχ _).mp
    ((isMinOn_intrinsicObjective_iff g η ψ hψ _).mpr rfl)

/-- The actual candidate metric is independent of the supplied round representative. -/
theorem candidateMetric_eq_of_roundRepresentatives
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (η θ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ χ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ = conformalMetric g η)
    (hχ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) χ = conformalMetric g θ) :
    candidateMetric g η (coordinatesOfDiffeomorph ψ) =
      candidateMetric g θ (coordinatesOfDiffeomorph χ) :=
  congrArg (conformalMetric g) (selectedExponent_eq_of_roundRepresentatives g η θ ψ χ hψ hχ)

/-- The attained actual integral agrees for every pair of valid representatives. -/
theorem intrinsicObjective_eq_of_roundRepresentatives
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (η θ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ χ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ = conformalMetric g η)
    (hχ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) χ = conformalMetric g θ) :
    intrinsicObjective g (selectedExponent g η (coordinatesOfDiffeomorph ψ)) =
      intrinsicObjective g (selectedExponent g θ (coordinatesOfDiffeomorph χ)) :=
  congrArg (intrinsicObjective g)
    (selectedExponent_eq_of_roundRepresentatives g η θ ψ χ hψ hχ)

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "μ(" g ")" => riemannianVolumeMeasure 𝓘(ℝ, E) M g

/-- The different mass and moment expressions represent the same intrinsic minimum. -/
theorem minimumValue_eq_of_roundRepresentatives
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (η θ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ χ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ = conformalMetric g η)
    (hχ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) χ = conformalMetric g θ) :
    Real.sqrt ((WeightedSphereMoments.mass μ(g) (weight η)) ^ 2 -
      ‖WeightedSphereMoments.moment μ(g) (weight η)
        (SmoothMapTopology.toEuclidean (coordinatesOfDiffeomorph ψ).val)‖ ^ 2) =
      Real.sqrt ((WeightedSphereMoments.mass μ(g) (weight θ)) ^ 2 -
        ‖WeightedSphereMoments.moment μ(g) (weight θ)
          (SmoothMapTopology.toEuclidean (coordinatesOfDiffeomorph χ).val)‖ ^ 2) := by
  rw [← intrinsicObjective_selectedExponent g η (coordinatesOfDiffeomorph ψ),
    ← intrinsicObjective_selectedExponent g θ (coordinatesOfDiffeomorph χ)]
  exact intrinsicObjective_eq_of_roundRepresentatives g η θ ψ χ hψ hχ

/-- Any pointwise valid alternate choices inherit smooth-exponent continuity from one family. -/
theorem continuous_selectedExponent_of_roundRepresentatives
    {P : Type*} [TopologicalSpace P]
    {g : P → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {η θ : P → C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    {ψ χ : P → M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier}
    (hg : Continuous g) (hη : Continuous η)
    (hψ : Continuous (fun p => coordinatesOfDiffeomorph (ψ p)))
    (hrψ : ∀ p, Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) (ψ p) =
      conformalMetric (g p) (η p))
    (hrχ : ∀ p, Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) (χ p) =
      conformalMetric (g p) (θ p)) :
    Continuous (fun p => selectedExponent (g p) (θ p) (coordinatesOfDiffeomorph (χ p))) := by
  have he : (fun p => selectedExponent (g p) (θ p) (coordinatesOfDiffeomorph (χ p))) =
      fun p => selectedExponent (g p) (η p) (coordinatesOfDiffeomorph (ψ p)) :=
    funext fun p => selectedExponent_eq_of_roundRepresentatives
      (g p) (θ p) (η p) (χ p) (ψ p) (hrχ p) (hrψ p)
  rw [he]
  exact continuous_selectedExponent_of_continuous hg hη hψ

/-- Any pointwise valid alternate choices inherit actual metric continuity from one family. -/
theorem continuous_candidateMetric_of_roundRepresentatives
    {P : Type*} [TopologicalSpace P]
    {g : P → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {η θ : P → C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    {ψ χ : P → M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier}
    (hg : Continuous g) (hη : Continuous η)
    (hψ : Continuous (fun p => coordinatesOfDiffeomorph (ψ p)))
    (hrψ : ∀ p, Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) (ψ p) =
      conformalMetric (g p) (η p))
    (hrχ : ∀ p, Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) (χ p) =
      conformalMetric (g p) (θ p)) :
    Continuous (fun p => candidateMetric (g p) (θ p) (coordinatesOfDiffeomorph (χ p))) := by
  have he : (fun p => candidateMetric (g p) (θ p) (coordinatesOfDiffeomorph (χ p))) =
      fun p => candidateMetric (g p) (η p) (coordinatesOfDiffeomorph (ψ p)) :=
    funext fun p => candidateMetric_eq_of_roundRepresentatives
      (g p) (θ p) (η p) (χ p) (ψ p) (hrχ p) (hrψ p)
  rw [he]
  exact continuous_candidateMetric_of_continuous hg hη hψ

/-- Arbitrary pointwise valid representatives inherit a filter limit from convergent base inputs. -/
theorem tendsto_selectedExponent_of_roundRepresentatives {P : Type*} {l : Filter P}
    {g : P → SmoothRiemannianMetric 𝓘(ℝ, E) M} {g₀ : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {η θ : P → C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {η₀ θ₀ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    {ψ χ : P → M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier}
    {ψ₀ χ₀ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier}
    (hg : Tendsto g l (𝓝 g₀)) (hη : Tendsto η l (𝓝 η₀))
    (hψ : Tendsto (fun p => coordinatesOfDiffeomorph (ψ p)) l
      (𝓝 (coordinatesOfDiffeomorph ψ₀)))
    (hrψ : ∀ p, Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) (ψ p) =
      conformalMetric (g p) (η p))
    (hrχ : ∀ p, Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) (χ p) =
      conformalMetric (g p) (θ p))
    (hrψ₀ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ₀ = conformalMetric g₀ η₀)
    (hrχ₀ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) χ₀ = conformalMetric g₀ θ₀) :
    Tendsto (fun p => selectedExponent (g p) (θ p) (coordinatesOfDiffeomorph (χ p))) l
      (𝓝 (selectedExponent g₀ θ₀ (coordinatesOfDiffeomorph χ₀))) := by
  have he : (fun p => selectedExponent (g p) (θ p) (coordinatesOfDiffeomorph (χ p))) =
      fun p => selectedExponent (g p) (η p) (coordinatesOfDiffeomorph (ψ p)) :=
    funext fun p => selectedExponent_eq_of_roundRepresentatives
      (g p) (θ p) (η p) (χ p) (ψ p) (hrχ p) (hrψ p)
  rw [he, selectedExponent_eq_of_roundRepresentatives g₀ θ₀ η₀ χ₀ ψ₀ hrχ₀ hrψ₀]
  exact tendsto_selectedExponent hg hη hψ

/-- Actual metric filter limits survive arbitrary valid changes of the representative choices. -/
theorem tendsto_candidateMetric_of_roundRepresentatives {P : Type*} {l : Filter P}
    {g : P → SmoothRiemannianMetric 𝓘(ℝ, E) M} {g₀ : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {η θ : P → C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {η₀ θ₀ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    {ψ χ : P → M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier}
    {ψ₀ χ₀ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier}
    (hg : Tendsto g l (𝓝 g₀)) (hη : Tendsto η l (𝓝 η₀))
    (hψ : Tendsto (fun p => coordinatesOfDiffeomorph (ψ p)) l
      (𝓝 (coordinatesOfDiffeomorph ψ₀)))
    (hrψ : ∀ p, Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) (ψ p) =
      conformalMetric (g p) (η p))
    (hrχ : ∀ p, Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) (χ p) =
      conformalMetric (g p) (θ p))
    (hrψ₀ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ₀ = conformalMetric g₀ η₀)
    (hrχ₀ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) χ₀ = conformalMetric g₀ θ₀) :
    Tendsto (fun p => candidateMetric (g p) (θ p) (coordinatesOfDiffeomorph (χ p))) l
      (𝓝 (candidateMetric g₀ θ₀ (coordinatesOfDiffeomorph χ₀))) := by
  have he : (fun p => candidateMetric (g p) (θ p) (coordinatesOfDiffeomorph (χ p))) =
      fun p => candidateMetric (g p) (η p) (coordinatesOfDiffeomorph (ψ p)) :=
    funext fun p => candidateMetric_eq_of_roundRepresentatives
      (g p) (θ p) (η p) (χ p) (ψ p) (hrχ p) (hrψ p)
  rw [he, candidateMetric_eq_of_roundRepresentatives g₀ θ₀ η₀ χ₀ ψ₀ hrχ₀ hrψ₀]
  exact tendsto_candidateMetric hg hη hψ

end SphericalNormalization
