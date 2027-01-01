/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.BamlerKleinerSmale.Normalization.Exhaustion

/-!
# The intrinsic normalization minimum

The actual exponential integral on all smooth exponents has a unique admissible
global minimizer among the curvature-one exponents. The membership condition is
explicit: `IsMinOn` alone does not require its point to belong to the domain.
-/

noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Integral.Measure RoundThreeSphere

namespace SphericalNormalization

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : Fact (Module.finrank ℝ Ambient = 3 + 1) := ⟨by simp [Ambient]⟩

local notation "μ(" g ")" => riemannianVolumeMeasure 𝓘(ℝ, E) M g

/-- The actual normalization integral, defined on every smooth exponent. -/
def intrinsicObjective (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) : ℝ := ∫ x, Real.exp (-(u x)) ∂μ(g)

/-- Restricting the intrinsic functional to the displayed family gives the existing objective. -/
theorem intrinsicObjective_exponent (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : UnitCoordinates E M) (c : Ambient) :
    intrinsicObjective g (exponent c η ψ) = objective g η ψ c := rfl

/-- The selected exponent is intrinsically admissible for every actual base representative. -/
theorem selectedExponent_mem_roundExponents (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ = conformalMetric g η) :
    selectedExponent g η (coordinatesOfDiffeomorph ψ) ∈ roundExponents g :=
  exponent_mem_roundExponents g η ψ hψ _

/-- Exhaustion upgrades the explicit parameter minimum to a minimum over all round exponents. -/
theorem isMinOn_intrinsicObjective_selectedExponent (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ = conformalMetric g η) :
    IsMinOn (intrinsicObjective g) (roundExponents g)
      (selectedExponent g η (coordinatesOfDiffeomorph ψ)) := by
  intro u hu
  obtain ⟨c, rfl, _⟩ := (mem_roundExponents_iff_existsUnique_exponent g η ψ hψ u).mp hu
  exact ((isMinOn_iff g η (coordinatesOfDiffeomorph ψ) _).mpr rfl) (mem_univ c)

/-- Membership and intrinsic global minimality characterize exactly the selected exponent. -/
theorem isMinOn_intrinsicObjective_iff (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ = conformalMetric g η)
    (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    (u ∈ roundExponents g ∧ IsMinOn (intrinsicObjective g) (roundExponents g) u) ↔
      u = selectedExponent g η (coordinatesOfDiffeomorph ψ) := by
  constructor
  · rintro ⟨hu, hmin⟩
    obtain ⟨c, rfl, _⟩ := (mem_roundExponents_iff_existsUnique_exponent g η ψ hψ u).mp hu
    apply exponent_eq_selected_of_isMinOn
    intro d _
    exact hmin (exponent_mem_roundExponents g η ψ hψ d)
  · rintro rfl
    exact ⟨selectedExponent_mem_roundExponents g η ψ hψ,
      isMinOn_intrinsicObjective_selectedExponent g η ψ hψ⟩

/-- There is exactly one admissible global minimizer of the intrinsic normalization integral. -/
theorem existsUnique_intrinsic_minimizer (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ = conformalMetric g η) :
    ∃! u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯,
      u ∈ roundExponents g ∧ IsMinOn (intrinsicObjective g) (roundExponents g) u := by
  refine ⟨selectedExponent g η (coordinatesOfDiffeomorph ψ),
    (isMinOn_intrinsicObjective_iff g η ψ hψ _).mpr rfl, ?_⟩
  intro u hu
  exact (isMinOn_intrinsicObjective_iff g η ψ hψ u).mp hu

/-- Every genuinely admissible exponent has integral at least the selected exponent's integral. -/
theorem intrinsicObjective_selectedExponent_le (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ = conformalMetric g η)
    {u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} (hu : u ∈ roundExponents g) :
    intrinsicObjective g (selectedExponent g η (coordinatesOfDiffeomorph ψ)) ≤
      intrinsicObjective g u :=
  isMinOn_intrinsicObjective_selectedExponent g η ψ hψ hu

/-- The attained intrinsic integral is the literal sharp mass and moment expression. -/
theorem intrinsicObjective_selectedExponent (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : Coordinates E M) :
    intrinsicObjective g (selectedExponent g η ψ) =
      Real.sqrt ((WeightedSphereMoments.mass μ(g) (weight η)) ^ 2 -
        ‖WeightedSphereMoments.moment μ(g) (weight η)
          (SmoothMapTopology.toEuclidean ψ.val)‖ ^ 2) :=
  objective_selectedParameter g η ψ

end SphericalNormalization
