/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.BamlerKleinerSmale.Normalization.FiniteCoverMinimum
import RicciFlow.BamlerKleinerSmale.Normalization.FixedPoints

/-!
# Intrinsic fixed points and naturality on spherical quotients

Two fixed covers need not carry a lift of the base diffeomorphism. Actual
admissibility and intrinsic minimality determine the transported exponent.
All constructions retain their supplied conformal round representatives.
-/

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry RoundThreeSphere

namespace SphericalNormalization

private local instance : Fact (Module.finrank ℝ Ambient = 3 + 1) := ⟨by simp [Ambient]⟩

variable {E M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [CompactSpace M]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]

section FixedPoints

variable (π : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
  (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π)
  (hsurj : Function.Surjective π) (hreg : deck.FiberTransitive π)
  (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
  (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
  (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ =
    conformalMetric (localPullMetric g π hπ) η)

/-- Curvature one downstairs forces the actual descended selected exponent to vanish. -/
theorem descendedSelectedExponent_eq_zero_of_curvature_one
    (hK : ∀ x (v w : TangentSpace 𝓘(ℝ, E) x), LinearIndependent ℝ ![v, w] →
      Riemannian.sectionalCurvature g x v w = 1) :
    descendedSelectedExponent π hπ hsurj hreg g η ψ hψ = 0 := by
  have hup := (Curvature.sectionalCurvature_localPullMetric_iff π hπ hsurj g 1).mpr hK
  have hz := selectedExponent_eq_zero_of_curvature_one _ η ψ hψ hup
  ext y
  obtain ⟨x, rfl⟩ := hsurj y
  rw [descendedSelectedExponent_apply]
  exact DFunLike.congr_fun hz x

/-- The actual conditional quotient normalization fixes every curvature-one input. -/
theorem descendedCandidateMetric_eq_of_curvature_one
    (hK : ∀ x (v w : TangentSpace 𝓘(ℝ, E) x), LinearIndependent ℝ ![v, w] →
      Riemannian.sectionalCurvature g x v w = 1) :
    descendedCandidateMetric π hπ hsurj hreg g η ψ hψ = g := by
  rw [descendedCandidateMetric,
    descendedSelectedExponent_eq_zero_of_curvature_one π hπ hsurj hreg g η ψ hψ hK,
    conformalMetric_zero]

omit [T2Space N] in
/-- The normalized quotient has an actual, explicitly constructed upstairs round isometry. -/
theorem descendedCandidateMetric_roundPullback :
    Diffeomorph.pullbackMetricCross (roundMetric (n := 3))
      (ψ.trans (SphereLorentz.diffeomorph
        (selectedParameter (localPullMetric g π hπ) η (coordinatesOfDiffeomorph ψ)))) =
      localPullMetric (descendedCandidateMetric π hπ hsurj hreg g η ψ hψ) π hπ := by
  rw [localPullMetric_descendedCandidateMetric]
  exact (candidateMetric_eq_lorentz_pullback _ η ψ hψ).symm

/-- Reapplication selects zero for every valid representative of the normalized quotient. -/
theorem descendedSelectedExponent_descendedCandidateMetric_eq_zero
    (θ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (χ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hχ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) χ =
      conformalMetric
        (localPullMetric (descendedCandidateMetric π hπ hsurj hreg g η ψ hψ) π hπ) θ) :
    descendedSelectedExponent π hπ hsurj hreg
      (descendedCandidateMetric π hπ hsurj hreg g η ψ hψ) θ χ hχ = 0 :=
  descendedSelectedExponent_eq_zero_of_curvature_one π hπ hsurj hreg _ θ χ hχ
    (descendedCandidateMetric_sectionalCurvature π hπ hsurj hreg g η ψ hψ)

/-- Reapplication returns the same actual quotient metric for every valid new representative. -/
theorem descendedCandidateMetric_descendedCandidateMetric
    (θ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (χ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hχ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) χ =
      conformalMetric
        (localPullMetric (descendedCandidateMetric π hπ hsurj hreg g η ψ hψ) π hπ) θ) :
    descendedCandidateMetric π hπ hsurj hreg
      (descendedCandidateMetric π hπ hsurj hreg g η ψ hψ) θ χ hχ =
      descendedCandidateMetric π hπ hsurj hreg g η ψ hψ :=
  descendedCandidateMetric_eq_of_curvature_one π hπ hsurj hreg _ θ χ hχ
    (descendedCandidateMetric_sectionalCurvature π hπ hsurj hreg g η ψ hψ)

end FixedPoints

section Pullback

variable {F M' N' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [CompactSpace N]
  [TopologicalSpace M'] [ChartedSpace F M'] [IsManifold 𝓘(ℝ, F) ∞ M'] [T2Space M']
  [CompactSpace M']
  [TopologicalSpace N'] [ChartedSpace F N'] [IsManifold 𝓘(ℝ, F) ∞ N'] [T2Space N']
  [CompactSpace N']
  (π : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, E), N⟯)
  (hπ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π)
  (hsurj : Function.Surjective π) (hreg : deck.FiberTransitive π)
  (k : ℕ) (hkpos : 0 < k) (hk : ∀ y, {x : M | π x = y}.encard = (k : ℕ∞))
  (π' : C^∞⟮𝓘(ℝ, F), M'; 𝓘(ℝ, F), N'⟯)
  (hπ' : IsLocalDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ π')
  (hsurj' : Function.Surjective π') (hreg' : deck.FiberTransitive π')
  (k' : ℕ) (hkpos' : 0 < k') (hk' : ∀ y, {x : M' | π' x = y}.encard = (k' : ℕ∞))
  (Φ : N' ≃ₘ⟮𝓘(ℝ, F), 𝓘(ℝ, E)⟯ N)

include hsurj hreg k hkpos hk k' hkpos' hk'

/-- Intrinsic uniqueness transports the actual quotient exponent without a lift between covers. -/
theorem descendedSelectedExponent_pullback
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ =
      conformalMetric (localPullMetric g π hπ) η)
    (θ : C^∞⟮𝓘(ℝ, F), M'; ℝ⟯) (χ : M' ≃ₘ⟮𝓘(ℝ, F), 𝓡 3⟯ Carrier)
    (hχ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) χ =
      conformalMetric (localPullMetric (Diffeomorph.pullbackMetricCross g Φ) π' hπ') θ) :
    descendedSelectedExponent π' hπ' hsurj' hreg' (Diffeomorph.pullbackMetricCross g Φ)
      θ χ hχ = (descendedSelectedExponent π hπ hsurj hreg g η ψ hψ).comp
        Φ.toContMDiffMap := by
  apply Eq.symm
  apply (isMinOn_intrinsicObjective_descended_iff
    π' hπ' hsurj' hreg' k' hkpos' hk' _ θ χ hχ _).mp
  apply (intrinsicMinimum_pullback_iff g Φ _).mpr
  exact (isMinOn_intrinsicObjective_descended_iff
    π hπ hsurj hreg k hkpos hk g η ψ hψ _).mpr rfl

/-- The actual normalized quotient metric is natural without any chosen lift of the base map. -/
theorem descendedCandidateMetric_pullback
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (η : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (ψ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier)
    (hψ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ =
      conformalMetric (localPullMetric g π hπ) η)
    (θ : C^∞⟮𝓘(ℝ, F), M'; ℝ⟯) (χ : M' ≃ₘ⟮𝓘(ℝ, F), 𝓡 3⟯ Carrier)
    (hχ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) χ =
      conformalMetric (localPullMetric (Diffeomorph.pullbackMetricCross g Φ) π' hπ') θ) :
    descendedCandidateMetric π' hπ' hsurj' hreg' (Diffeomorph.pullbackMetricCross g Φ)
      θ χ hχ = Diffeomorph.pullbackMetricCross
        (descendedCandidateMetric π hπ hsurj hreg g η ψ hψ) Φ := by
  rw [descendedCandidateMetric, descendedSelectedExponent_pullback
    π hπ hsurj hreg k hkpos hk π' hπ' hsurj' hreg' k' hkpos' hk' Φ g η ψ hψ θ χ hχ,
    descendedCandidateMetric, SmoothRiemannianMetric.pullback_conformalMetric]
  rfl

/-- Fixed-map quotient exponent continuity needs only one continuous valid base family. -/
theorem continuous_descendedSelectedExponent_pullback
    {P : Type*} [TopologicalSpace P]
    {g : P → SmoothRiemannianMetric 𝓘(ℝ, E) N}
    {η : P → C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {ψ : P → M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier}
    {θ : P → C^∞⟮𝓘(ℝ, F), M'; ℝ⟯} {χ : P → M' ≃ₘ⟮𝓘(ℝ, F), 𝓡 3⟯ Carrier}
    (hg : Continuous g) (hη : Continuous η)
    (hψ : Continuous (fun p => coordinatesOfDiffeomorph (ψ p)))
    (hrψ : ∀ p, Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) (ψ p) =
      conformalMetric (localPullMetric (g p) π hπ) (η p))
    (hrχ : ∀ p, Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) (χ p) =
      conformalMetric (localPullMetric (Diffeomorph.pullbackMetricCross (g p) Φ) π' hπ')
        (θ p)) :
    Continuous (fun p => descendedSelectedExponent π' hπ' hsurj' hreg'
      (Diffeomorph.pullbackMetricCross (g p) Φ) (θ p) (χ p) (hrχ p)) := by
  have hc := continuous_descendedSelectedExponent_of_roundRepresentatives
    π hπ hsurj hreg hg hη hψ hrψ hrψ
  exact ((SmoothMapTopology.continuous_precomp Φ.toContMDiffMap).comp hc).congr
    (fun p => (descendedSelectedExponent_pullback
      π hπ hsurj hreg k hkpos hk π' hπ' hsurj' hreg' k' hkpos' hk' Φ
      (g p) (η p) (ψ p) (hrψ p) (θ p) (χ p) (hrχ p)).symm)

/-- Fixed-map quotient metric continuity needs only one continuous valid base family. -/
theorem continuous_descendedCandidateMetric_pullback
    {P : Type*} [TopologicalSpace P]
    {g : P → SmoothRiemannianMetric 𝓘(ℝ, E) N}
    {η : P → C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {ψ : P → M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier}
    {θ : P → C^∞⟮𝓘(ℝ, F), M'; ℝ⟯} {χ : P → M' ≃ₘ⟮𝓘(ℝ, F), 𝓡 3⟯ Carrier}
    (hg : Continuous g) (hη : Continuous η)
    (hψ : Continuous (fun p => coordinatesOfDiffeomorph (ψ p)))
    (hrψ : ∀ p, Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) (ψ p) =
      conformalMetric (localPullMetric (g p) π hπ) (η p))
    (hrχ : ∀ p, Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) (χ p) =
      conformalMetric (localPullMetric (Diffeomorph.pullbackMetricCross (g p) Φ) π' hπ')
        (θ p)) :
    Continuous (fun p => descendedCandidateMetric π' hπ' hsurj' hreg'
      (Diffeomorph.pullbackMetricCross (g p) Φ) (θ p) (χ p) (hrχ p)) := by
  have hc := continuous_descendedCandidateMetric_of_roundRepresentatives
    π hπ hsurj hreg hg hη hψ hrψ hrψ
  exact (((SmoothRiemannianMetric.pullbackHomeomorph Φ).continuous).comp hc).congr
    (fun p => (descendedCandidateMetric_pullback
      π hπ hsurj hreg k hkpos hk π' hπ' hsurj' hreg' k' hkpos' hk' Φ
      (g p) (η p) (ψ p) (hrψ p) (θ p) (χ p) (hrχ p)).symm)

/-- Fixed-map quotient exponent convergence permits arbitrary valid target representatives. -/
theorem tendsto_descendedSelectedExponent_pullback
    {P : Type*} {l : Filter P}
    {g : P → SmoothRiemannianMetric 𝓘(ℝ, E) N} {g₀ : SmoothRiemannianMetric 𝓘(ℝ, E) N}
    {η : P → C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {η₀ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    {ψ : P → M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier} {ψ₀ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier}
    {θ : P → C^∞⟮𝓘(ℝ, F), M'; ℝ⟯} {θ₀ : C^∞⟮𝓘(ℝ, F), M'; ℝ⟯}
    {χ : P → M' ≃ₘ⟮𝓘(ℝ, F), 𝓡 3⟯ Carrier} {χ₀ : M' ≃ₘ⟮𝓘(ℝ, F), 𝓡 3⟯ Carrier}
    (hg : Tendsto g l (𝓝 g₀)) (hη : Tendsto η l (𝓝 η₀))
    (hψ : Tendsto (fun p => coordinatesOfDiffeomorph (ψ p)) l
      (𝓝 (coordinatesOfDiffeomorph ψ₀)))
    (hrψ : ∀ p, Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) (ψ p) =
      conformalMetric (localPullMetric (g p) π hπ) (η p))
    (hrχ : ∀ p, Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) (χ p) =
      conformalMetric (localPullMetric (Diffeomorph.pullbackMetricCross (g p) Φ) π' hπ')
        (θ p))
    (hrψ₀ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ₀ =
      conformalMetric (localPullMetric g₀ π hπ) η₀)
    (hrχ₀ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) χ₀ =
      conformalMetric (localPullMetric (Diffeomorph.pullbackMetricCross g₀ Φ) π' hπ') θ₀) :
    Tendsto (fun p => descendedSelectedExponent π' hπ' hsurj' hreg'
      (Diffeomorph.pullbackMetricCross (g p) Φ) (θ p) (χ p) (hrχ p)) l
      (𝓝 (descendedSelectedExponent π' hπ' hsurj' hreg'
        (Diffeomorph.pullbackMetricCross g₀ Φ) θ₀ χ₀ hrχ₀)) := by
  have hc := tendsto_descendedSelectedExponent_of_roundRepresentatives
    π hπ hsurj hreg hg hη hψ hrψ hrψ hrψ₀ hrψ₀
  have he : (fun p => descendedSelectedExponent π' hπ' hsurj' hreg'
      (Diffeomorph.pullbackMetricCross (g p) Φ) (θ p) (χ p) (hrχ p)) =
      fun p => (descendedSelectedExponent π hπ hsurj hreg (g p) (η p) (ψ p) (hrψ p)).comp
        Φ.toContMDiffMap := by
    funext p
    exact descendedSelectedExponent_pullback
      π hπ hsurj hreg k hkpos hk π' hπ' hsurj' hreg' k' hkpos' hk' Φ
      (g p) (η p) (ψ p) (hrψ p) (θ p) (χ p) (hrχ p)
  rw [he, descendedSelectedExponent_pullback
    π hπ hsurj hreg k hkpos hk π' hπ' hsurj' hreg' k' hkpos' hk' Φ g₀ η₀ ψ₀ hrψ₀ θ₀ χ₀ hrχ₀]
  exact ((SmoothMapTopology.continuous_precomp Φ.toContMDiffMap).tendsto _).comp hc

/-- Fixed-map quotient metric convergence permits arbitrary valid target representatives. -/
theorem tendsto_descendedCandidateMetric_pullback
    {P : Type*} {l : Filter P}
    {g : P → SmoothRiemannianMetric 𝓘(ℝ, E) N} {g₀ : SmoothRiemannianMetric 𝓘(ℝ, E) N}
    {η : P → C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {η₀ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    {ψ : P → M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier} {ψ₀ : M ≃ₘ⟮𝓘(ℝ, E), 𝓡 3⟯ Carrier}
    {θ : P → C^∞⟮𝓘(ℝ, F), M'; ℝ⟯} {θ₀ : C^∞⟮𝓘(ℝ, F), M'; ℝ⟯}
    {χ : P → M' ≃ₘ⟮𝓘(ℝ, F), 𝓡 3⟯ Carrier} {χ₀ : M' ≃ₘ⟮𝓘(ℝ, F), 𝓡 3⟯ Carrier}
    (hg : Tendsto g l (𝓝 g₀)) (hη : Tendsto η l (𝓝 η₀))
    (hψ : Tendsto (fun p => coordinatesOfDiffeomorph (ψ p)) l
      (𝓝 (coordinatesOfDiffeomorph ψ₀)))
    (hrψ : ∀ p, Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) (ψ p) =
      conformalMetric (localPullMetric (g p) π hπ) (η p))
    (hrχ : ∀ p, Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) (χ p) =
      conformalMetric (localPullMetric (Diffeomorph.pullbackMetricCross (g p) Φ) π' hπ')
        (θ p))
    (hrψ₀ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) ψ₀ =
      conformalMetric (localPullMetric g₀ π hπ) η₀)
    (hrχ₀ : Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) χ₀ =
      conformalMetric (localPullMetric (Diffeomorph.pullbackMetricCross g₀ Φ) π' hπ') θ₀) :
    Tendsto (fun p => descendedCandidateMetric π' hπ' hsurj' hreg'
      (Diffeomorph.pullbackMetricCross (g p) Φ) (θ p) (χ p) (hrχ p)) l
      (𝓝 (descendedCandidateMetric π' hπ' hsurj' hreg'
        (Diffeomorph.pullbackMetricCross g₀ Φ) θ₀ χ₀ hrχ₀)) := by
  have hc := tendsto_descendedCandidateMetric_of_roundRepresentatives
    π hπ hsurj hreg hg hη hψ hrψ hrψ hrψ₀ hrψ₀
  have he : (fun p => descendedCandidateMetric π' hπ' hsurj' hreg'
      (Diffeomorph.pullbackMetricCross (g p) Φ) (θ p) (χ p) (hrχ p)) =
      fun p => Diffeomorph.pullbackMetricCross
        (descendedCandidateMetric π hπ hsurj hreg (g p) (η p) (ψ p) (hrψ p)) Φ := by
    funext p
    exact descendedCandidateMetric_pullback
      π hπ hsurj hreg k hkpos hk π' hπ' hsurj' hreg' k' hkpos' hk' Φ
      (g p) (η p) (ψ p) (hrψ p) (θ p) (χ p) (hrχ p)
  rw [he, descendedCandidateMetric_pullback
    π hπ hsurj hreg k hkpos hk π' hπ' hsurj' hreg' k' hkpos' hk' Φ g₀ η₀ ψ₀ hrψ₀ θ₀ χ₀ hrχ₀]
  exact (((SmoothRiemannianMetric.pullbackHomeomorph Φ).continuous).tendsto _).comp hc

end Pullback

end SphericalNormalization
