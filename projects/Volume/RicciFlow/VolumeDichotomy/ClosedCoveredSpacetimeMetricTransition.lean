/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCoveredSpacetimeCompatibility
import RicciFlow.VolumeDichotomy.ClosedCoveredSpacetimeChart

/-! # The literal metric transition as a germ of actual inverse maps

The transition is the actual inverse chart composed with the original chart.
Its physical clock and spatial component agree locally with time and the
native time-independent isometry. No replacement transition is selected.
-/
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.SpacetimeChart
universe u
variable {I : Set ℝ} {X : Type u} [TopologicalSpace X] {time : X → ℝ}
  {A : Set (SpacetimeChart I X time)} {n : ℕ}

/-- Native metric compatibility holds for the germ of the actual coordinate
transition, including the unchanged physical clock. -/
theorem exists_characteristic_metric_transition_germ
    (φ ψ : SpacetimeChart I X time) (hφ : φ ∈ A) (hψ : ψ ∈ A)
    (hnφ : φ.dim = n) (hnψ : ψ.dim = n) (compatible : φ.Compatible ψ)
    (p : φ.interiorTimeDomain × φ.Carrier) (q : ψ.interiorTimeDomain × ψ.Carrier)
    (same : φ.toCoveredSpacetime hφ hnφ p = ψ.toCoveredSpacetime hψ hnψ q) :
    letI : Nonempty (ψ.interiorTimeDomain × ψ.Carrier) := ⟨q⟩
    let Γ := fun w : φ.interiorTimeDomain × φ.Carrier =>
      (ψ.coveredPartialHomeomorph hψ hnψ).symm (φ.toCoveredSpacetime hφ hnφ w)
    ∃ (χ : φ.Carrier → ψ.Carrier) (U : Set φ.Carrier) (J : Set ℝ),
      IsOpen U ∧ p.2 ∈ U ∧ χ p.2 = q.2 ∧ J ∈ 𝓝 (p.1 : ℝ) ∧
      J ⊆ interior φ.times ∧ J ⊆ interior ψ.times ∧
      IsLocalDiffeomorphOn (𝓡 φ.dim) (𝓡 ψ.dim) ∞ χ U ∧
      (∀ t ∈ J, ∀ y ∈ U, ∀ v w : TangentSpace (𝓡 φ.dim) y,
        (ψ.metric t).inner (χ y) (mfderiv (𝓡 φ.dim) (𝓡 ψ.dim) χ y v)
          (mfderiv (𝓡 φ.dim) (𝓡 ψ.dim) χ y w) = (φ.metric t).inner y v w) ∧
      ∀ᶠ w in 𝓝 p, ((Γ w).1 : ℝ) = (w.1 : ℝ) ∧ (Γ w).2 = χ w.2 := by
  let : Nonempty (ψ.interiorTimeDomain × ψ.Carrier) := ⟨q⟩
  dsimp only
  let Γ := fun w : φ.interiorTimeDomain × φ.Carrier =>
    (ψ.coveredPartialHomeomorph hψ hnψ).symm (φ.toCoveredSpacetime hφ hnφ w)
  obtain ⟨χ, U, J, openU, pointU, hit, near, intoφ, intoψ, smooth, metric, agree⟩ :=
    exists_covered_transition φ ψ hφ hψ hnφ hnψ compatible p q same
  refine ⟨χ, U, J, openU, pointU, hit, near, intoφ, intoψ, smooth, metric, ?_⟩
  have clockContinuous : Continuous (fun w : φ.interiorTimeDomain × φ.Carrier => (w.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have imageNear : ∀ᶠ w in 𝓝 p,
      φ.toCoveredSpacetime hφ hnφ w ∈ range (ψ.toCoveredSpacetime hψ hnψ) :=
    (φ.continuous_toCoveredSpacetime hφ hnφ).continuousAt
      ((ψ.isOpenEmbedding_toCoveredSpacetime hψ hnψ).isOpen_range.mem_nhds ⟨q, same.symm⟩)
  filter_upwards [clockContinuous.continuousAt near,
    continuousAt_snd (openU.mem_nhds pointU), imageNear] with w timeJ spatialU image
  have inverse : ψ.toCoveredSpacetime hψ hnψ (Γ w) = φ.toCoveredSpacetime hφ hnφ w :=
    ψ.toCovered_coveredPartialHomeomorph_symm_apply hψ hnψ image
  have clock : ((Γ w).1 : ℝ) = (w.1 : ℝ) := by
    simpa only [clock_toCoveredSpacetime] using congrArg CoveredSpacetime.clock inverse
  have admitted : (w.1 : ℝ) ∈ ψ.interiorTimeDomain := clock ▸ (Γ w).1.2
  have both := agree w.2 spatialU (w.1 : ℝ) w.1.2 admitted timeJ
  have spatial := congrArg Prod.snd
    ((ψ.isOpenEmbedding_toCoveredSpacetime hψ hnψ).injective (inverse.trans both))
  exact ⟨clock, spatial⟩

end RicciFlow.Geometry.SpacetimeChart
