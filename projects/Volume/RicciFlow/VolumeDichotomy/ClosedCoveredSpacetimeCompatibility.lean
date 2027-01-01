/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCoveredSpacetimeTopology

/-! # Literal interior product transitions on a chosen covered spacetime locus -/
noncomputable section
open Set Filter Topology Manifold
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.SpacetimeChart
universe u
variable {I : Set ℝ} {X : Type u} [TopologicalSpace X] {time : X → ℝ}
  {A : Set (SpacetimeChart I X time)} {n : ℕ}

/-- Existing spacetime compatibility gives an actual spatial diffeomorphism
times the unchanged physical clock, on a genuinely open time neighborhood.
The metric pullback is retained at every one of those physical times. -/
theorem exists_covered_transition
    (φ ψ : SpacetimeChart I X time) (hφ : φ ∈ A) (hψ : ψ ∈ A)
    (hnφ : φ.dim = n) (hnψ : ψ.dim = n) (hc : φ.Compatible ψ)
    (p : φ.interiorTimeDomain × φ.Carrier) (q : ψ.interiorTimeDomain × ψ.Carrier)
    (hpq : φ.toCoveredSpacetime hφ hnφ p = ψ.toCoveredSpacetime hψ hnψ q) :
    ∃ (χ : φ.Carrier → ψ.Carrier) (U : Set φ.Carrier) (J : Set ℝ),
      IsOpen U ∧ p.2 ∈ U ∧ χ p.2 = q.2 ∧ J ∈ 𝓝 (p.1 : ℝ) ∧
      J ⊆ interior φ.times ∧ J ⊆ interior ψ.times ∧
      IsLocalDiffeomorphOn (𝓡 φ.dim) (𝓡 ψ.dim) ∞ χ U ∧
      (∀ t ∈ J, ∀ y ∈ U, ∀ v w : TangentSpace (𝓡 φ.dim) y,
        (ψ.metric t).inner (χ y) (mfderiv (𝓡 φ.dim) (𝓡 ψ.dim) χ y v)
          (mfderiv (𝓡 φ.dim) (𝓡 ψ.dim) χ y w) = (φ.metric t).inner y v w) ∧
      ∀ y ∈ U, ∀ (t : ℝ) (htφ : t ∈ φ.interiorTimeDomain)
        (htψ : t ∈ ψ.interiorTimeDomain), t ∈ J →
        φ.toCoveredSpacetime hφ hnφ (⟨t, htφ⟩, y) =
          ψ.toCoveredSpacetime hψ hnψ (⟨t, htψ⟩, χ y) := by
  have hraw : φ.interiorChartMap p = ψ.interiorChartMap q :=
    congrArg CoveredSpacetime.val hpq
  have htime : (p.1 : ℝ) = (q.1 : ℝ) :=
    (φ.time_interiorChartMap p).symm.trans
      ((congrArg time hraw).trans (ψ.time_interiorChartMap q))
  obtain ⟨χ, U, J, hU, hpU, hχp, hJ, _, _, hχ, hiso, heq⟩ :=
    hc (p.2, ⟨p.1, interior_subset p.1.2⟩)
      (q.2, ⟨q.1, interior_subset q.1.2⟩) hraw
  have hpI : (p.1 : ℝ) ∈ interior I := interior_mono φ.times_subset p.1.2
  have hfilter : 𝓝[I] (p.1 : ℝ) = 𝓝 (p.1 : ℝ) :=
    nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hpI)
  have hJr : J ∈ 𝓝 (p.1 : ℝ) := by simpa only [hfilter] using hJ
  have hφr : interior φ.times ∈ 𝓝 (p.1 : ℝ) :=
    isOpen_interior.mem_nhds p.1.2
  have hψr : interior ψ.times ∈ 𝓝 (p.1 : ℝ) := by
    rw [htime]
    exact isOpen_interior.mem_nhds q.1.2
  let J' := J ∩ interior φ.times ∩ interior ψ.times
  refine ⟨χ, U, J', hU, hpU, hχp, inter_mem (inter_mem hJr hφr) hψr,
    (fun _ ht => ht.1.2), (fun _ ht => ht.2), hχ, ?_, ?_⟩
  · intro t ht y hy v w
    exact hiso t ht.1.1 y hy v w
  · intro y hy t htφ htψ ht
    apply CoveredSpacetime.val_injective
    exact heq y hy t (interior_subset htφ) (interior_subset htψ) ht.1.1

end RicciFlow.Geometry.SpacetimeChart
