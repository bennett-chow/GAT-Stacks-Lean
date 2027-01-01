/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.SmoothMetricCoverConformal
import RicciFlow.Geometry.Metric.SmoothMetricLocalPullbackTopology
import RicciFlow.Geometry.Curvature.Metric.SectionalLocalPullback
import RicciFlow.BamlerKleinerSmale.Normalization.Symmetry

/-!
# Actual normalization descent through a fixed regular cover

A supplied conformal round representative of the lifted metric gives an invariant
selected exponent and candidate. Their actual scalar and metric descents agree
with conformal change on the base. This constructs a curvature-one quotient
metric without asserting a sphere diffeomorphism of the quotient.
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

omit [T2Space N] in
/-- Every deck transformation preserves the selected exponent of the lifted metric. -/
theorem selectedExponent_mem_deckInvariant
    (π : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ =
      conformalMetric (localPullMetric g π hπ) η) :
    selectedExponent (localPullMetric g π hπ) η (coordinatesOfDiffeomorph ψ) ∈
      SmoothMapTopology.deckInvariant π := by
  intro d x
  exact congrArg (fun u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ => u x)
    (selectedExponent_comp_eq_of_isometry _ η ψ hψ (deck.diffeomorph hπ d)
      (SmoothRiemannianMetric.localPullMetric_mem_deckInvariant π hπ g d))

omit [T2Space N] in
/-- Every deck transformation preserves the actual candidate metric upstairs. -/
theorem candidateMetric_mem_deckInvariant
    (π : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ =
      conformalMetric (localPullMetric g π hπ) η) :
    candidateMetric (localPullMetric g π hπ) η (coordinatesOfDiffeomorph ψ) ∈
      SmoothRiemannianMetric.deckInvariant π hπ := by
  intro d
  exact candidateMetric_pullback_eq_of_isometry _ η ψ hψ (deck.diffeomorph hπ d)
    (SmoothRiemannianMetric.localPullMetric_mem_deckInvariant π hπ g d)

/-- The selected exponent on the base is its actual scalar deck descent. -/
def descendedSelectedExponent
    (π : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π)
    (hsurj : Function.Surjective π) (hreg : deck.FiberTransitive π)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ =
      conformalMetric (localPullMetric g π hπ) η) : C^∞⟮𝓘(ℝ, E), N; ℝ⟯ :=
  (SmoothMapTopology.deckPullbackContinuousLinearEquiv π hπ hsurj hreg).symm
    ⟨selectedExponent (localPullMetric g π hπ) η (coordinatesOfDiffeomorph ψ),
      selectedExponent_mem_deckInvariant π hπ g η ψ hψ⟩

omit [T2Space N] in
/-- At every lift, scalar descent has exactly the selected exponent's value. -/
theorem descendedSelectedExponent_apply
    (π : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π)
    (hsurj : Function.Surjective π) (hreg : deck.FiberTransitive π)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ =
      conformalMetric (localPullMetric g π hπ) η) (x : M) :
    descendedSelectedExponent π hπ hsurj hreg g η ψ hψ (π x) =
      selectedExponent (localPullMetric g π hπ) η (coordinatesOfDiffeomorph ψ) x :=
  SmoothMapTopology.deckPullbackContinuousLinearEquiv_symm_apply π hπ hsurj hreg _ x

/-- The descended candidate is the actual conformal change by the descended exponent. -/
def descendedCandidateMetric
    (π : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π)
    (hsurj : Function.Surjective π) (hreg : deck.FiberTransitive π)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ =
      conformalMetric (localPullMetric g π hπ) η) : SmoothRiemannianMetric 𝓘(ℝ, E) N :=
  conformalMetric g (descendedSelectedExponent π hπ hsurj hreg g η ψ hψ)

omit [T2Space N] in
/-- Its actual local pullback is precisely the selected upstairs candidate. -/
theorem localPullMetric_descendedCandidateMetric
    (π : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π)
    (hsurj : Function.Surjective π) (hreg : deck.FiberTransitive π)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ =
      conformalMetric (localPullMetric g π hπ) η) :
    localPullMetric (descendedCandidateMetric π hπ hsurj hreg g η ψ hψ) π hπ =
      candidateMetric (localPullMetric g π hπ) η (coordinatesOfDiffeomorph ψ) := by
  rw [descendedCandidateMetric, SmoothRiemannianMetric.localPullMetric_conformalMetric]
  change conformalMetric _ _ = conformalMetric _ _
  congr 1
  ext x
  exact descendedSelectedExponent_apply π hπ hsurj hreg g η ψ hψ x

/-- The conformal downstairs formula equals the inverse of the actual metric descent equivalence. -/
theorem descendedCandidateMetric_eq_metricDescent
    (π : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π)
    (hsurj : Function.Surjective π) (hreg : deck.FiberTransitive π)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ =
      conformalMetric (localPullMetric g π hπ) η) :
    descendedCandidateMetric π hπ hsurj hreg g η ψ hψ =
      (SmoothRiemannianMetric.deckPullbackEquiv π hπ hsurj hreg).symm
        ⟨candidateMetric (localPullMetric g π hπ) η (coordinatesOfDiffeomorph ψ),
          candidateMetric_mem_deckInvariant π hπ g η ψ hψ⟩ := by
  apply localPullMetric_injective_of_surjective π hπ hsurj
  rw [localPullMetric_descendedCandidateMetric]
  exact (congrArg Subtype.val
    ((SmoothRiemannianMetric.deckPullbackEquiv π hπ hsurj hreg).apply_symm_apply
      ⟨candidateMetric (localPullMetric g π hπ) η (coordinatesOfDiffeomorph ψ),
        candidateMetric_mem_deckInvariant π hπ g η ψ hψ⟩)).symm

/-- The descended candidate has actual sectional curvature one on every independent plane. -/
theorem descendedCandidateMetric_sectionalCurvature
    (π : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π)
    (hsurj : Function.Surjective π) (hreg : deck.FiberTransitive π)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ =
      conformalMetric (localPullMetric g π hπ) η) :
    ∀ y (v w : TangentSpace 𝓘(ℝ, E) y), LinearIndependent ℝ ![v, w] →
      Riemannian.sectionalCurvature
        (descendedCandidateMetric π hπ hsurj hreg g η ψ hψ) y v w = 1 := by
  apply (Curvature.sectionalCurvature_localPullMetric_iff π hπ hsurj _ 1).mp
  rw [localPullMetric_descendedCandidateMetric]
  exact selectedExponent_mem_roundExponents _ η ψ hψ

omit [T2Space N] in
/-- The formula gives the unique actual metric with the specified normalized pullback. -/
theorem existsUnique_descendedCandidateMetric
    (π : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π)
    (hsurj : Function.Surjective π) (hreg : deck.FiberTransitive π)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ =
      conformalMetric (localPullMetric g π hπ) η) :
    ∃! h : SmoothRiemannianMetric 𝓘(ℝ, E) N,
      localPullMetric h π hπ =
        candidateMetric (localPullMetric g π hπ) η (coordinatesOfDiffeomorph ψ) := by
  refine ⟨descendedCandidateMetric π hπ hsurj hreg g η ψ hψ,
    localPullMetric_descendedCandidateMetric π hπ hsurj hreg g η ψ hψ, ?_⟩
  intro h hh
  exact localPullMetric_injective_of_surjective π hπ hsurj
    (hh.trans (localPullMetric_descendedCandidateMetric π hπ hsurj hreg g η ψ hψ).symm)

omit [T2Space N] in
/-- The actual descended exponent is independent of both supplied representative choices. -/
theorem descendedSelectedExponent_eq_of_roundRepresentatives
    (π : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π)
    (hsurj : Function.Surjective π) (hreg : deck.FiberTransitive π)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (η θ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ χ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ =
      conformalMetric (localPullMetric g π hπ) η)
    (hχ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) χ =
      conformalMetric (localPullMetric g π hπ) θ) :
    descendedSelectedExponent π hπ hsurj hreg g η ψ hψ =
      descendedSelectedExponent π hπ hsurj hreg g θ χ hχ := by
  apply congrArg (SmoothMapTopology.deckPullbackContinuousLinearEquiv π hπ hsurj hreg).symm
  apply Subtype.ext
  exact selectedExponent_eq_of_roundRepresentatives _ η θ ψ χ hψ hχ

omit [T2Space N] in
/-- The actual descended metric is independent of both supplied representative choices. -/
theorem descendedCandidateMetric_eq_of_roundRepresentatives
    (π : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
    (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π)
    (hsurj : Function.Surjective π) (hreg : deck.FiberTransitive π)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (η θ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ χ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ =
      conformalMetric (localPullMetric g π hπ) η)
    (hχ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) χ =
      conformalMetric (localPullMetric g π hπ) θ) :
    descendedCandidateMetric π hπ hsurj hreg g η ψ hψ =
      descendedCandidateMetric π hπ hsurj hreg g θ χ hχ :=
  congrArg (conformalMetric g)
    (descendedSelectedExponent_eq_of_roundRepresentatives π hπ hsurj hreg g η θ ψ χ hψ hχ)

/-- Actual quotient exponent continuity survives arbitrary valid alternate representatives. -/
theorem continuous_descendedSelectedExponent_of_roundRepresentatives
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
    (hrχ : ∀ p, Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) (χ p) =
      conformalMetric (localPullMetric (g p) π hπ) (θ p)) :
    Continuous (fun p => descendedSelectedExponent π hπ hsurj hreg (g p) (θ p) (χ p) (hrχ p)) := by
  exact (SmoothMapTopology.deckPullbackContinuousLinearEquiv π hπ hsurj hreg).symm.continuous.comp
    ((continuous_selectedExponent_of_roundRepresentatives
      ((SmoothRiemannianMetric.continuous_localPullMetric π hπ).comp hg)
      hη hψ hrψ hrχ).subtype_mk _)

/-- Actual quotient metric continuity survives arbitrary valid alternate representatives. -/
theorem continuous_descendedCandidateMetric_of_roundRepresentatives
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
    (hrχ : ∀ p, Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) (χ p) =
      conformalMetric (localPullMetric (g p) π hπ) (θ p)) :
    Continuous (fun p => descendedCandidateMetric π hπ hsurj hreg (g p) (θ p) (χ p) (hrχ p)) := by
  exact SmoothRiemannianMetric.continuous_conformalMetric_of_continuous
    (continuous_descendedSelectedExponent_of_roundRepresentatives
      π hπ hsurj hreg hg hη hψ hrψ hrχ) hg

/-- Actual quotient exponent filter convergence survives arbitrary valid
alternate representatives. -/
theorem tendsto_descendedSelectedExponent_of_roundRepresentatives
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
    (hrχ : ∀ p, Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) (χ p) =
      conformalMetric (localPullMetric (g p) π hπ) (θ p))
    (hrψ₀ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ₀ =
      conformalMetric (localPullMetric g₀ π hπ) η₀)
    (hrχ₀ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) χ₀ =
      conformalMetric (localPullMetric g₀ π hπ) θ₀) :
    Tendsto (fun p => descendedSelectedExponent π hπ hsurj hreg (g p) (θ p) (χ p) (hrχ p)) l
      (𝓝 (descendedSelectedExponent π hπ hsurj hreg g₀ θ₀ χ₀ hrχ₀)) := by
  apply ((SmoothMapTopology.deckPullbackContinuousLinearEquiv
    π hπ hsurj hreg).symm.continuous.tendsto _).comp
  apply tendsto_subtype_rng.mpr
  exact tendsto_selectedExponent_of_roundRepresentatives
    (((SmoothRiemannianMetric.continuous_localPullMetric π hπ).tendsto _).comp hg)
    hη hψ hrψ hrχ hrψ₀ hrχ₀

/-- Actual quotient metric filter convergence survives arbitrary valid
alternate representatives. -/
theorem tendsto_descendedCandidateMetric_of_roundRepresentatives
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
    (hrχ : ∀ p, Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) (χ p) =
      conformalMetric (localPullMetric (g p) π hπ) (θ p))
    (hrψ₀ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ₀ =
      conformalMetric (localPullMetric g₀ π hπ) η₀)
    (hrχ₀ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) χ₀ =
      conformalMetric (localPullMetric g₀ π hπ) θ₀) :
    Tendsto (fun p => descendedCandidateMetric π hπ hsurj hreg (g p) (θ p) (χ p) (hrχ p)) l
      (𝓝 (descendedCandidateMetric π hπ hsurj hreg g₀ θ₀ χ₀ hrχ₀)) := by
  exact SmoothRiemannianMetric.tendsto_conformalMetric
    (tendsto_descendedSelectedExponent_of_roundRepresentatives
      π hπ hsurj hreg hg hη hψ hrψ hrχ hrψ₀ hrχ₀) hg

end SphericalNormalization
