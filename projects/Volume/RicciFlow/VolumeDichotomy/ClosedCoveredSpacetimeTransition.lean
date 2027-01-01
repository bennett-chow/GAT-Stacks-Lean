/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCoveredSpacetimeChart
import RicciFlow.VolumeDichotomy.ClosedCoveredSpacetimeCompatibility

/-! # Smooth actual product transitions before choosing the global smooth atlas -/
noncomputable section
open Set Filter Topology Manifold
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.SpacetimeChart
universe u
variable {I : Set ℝ} {X : Type u} [TopologicalSpace X] {time : X → ℝ}
  {A : Set (SpacetimeChart I X time)} {n : ℕ}

/-- The inverse of one actual covered product map composed with another is
jointly smooth on their overlap. The spatial transition is time independent;
the first component is exactly the physical clock. -/
theorem contMDiffAt_symm_comp_toCovered
    (φ ψ : SpacetimeChart I X time) (hφ : φ ∈ A) (hψ : ψ ∈ A)
    (hnφ : φ.dim = n) (hnψ : ψ.dim = n) (hc : φ.Compatible ψ)
    [Nonempty (ψ.interiorTimeDomain × ψ.Carrier)]
    {p : φ.interiorTimeDomain × φ.Carrier}
    (hp : φ.toCoveredSpacetime hφ hnφ p ∈ range (ψ.toCoveredSpacetime hψ hnψ)) :
    ContMDiffAt ((𝓘(ℝ)).prod (𝓡 φ.dim)) ((𝓘(ℝ)).prod (𝓡 ψ.dim)) ∞
      ((ψ.coveredPartialHomeomorph hψ hnψ).symm ∘ φ.toCoveredSpacetime hφ hnφ) p := by
  obtain ⟨q, hq⟩ := hp
  obtain ⟨χ, U, J, hU, hpU, _, hJ, _, hJψ, hχ, _, heq⟩ :=
    exists_covered_transition φ ψ hφ hψ hnφ hnψ hc p q hq.symm
  let g := (ψ.coveredPartialHomeomorph hψ hnψ).symm ∘ φ.toCoveredSpacetime hφ hnφ
  have hu : ∀ᶠ z : φ.interiorTimeDomain × φ.Carrier in 𝓝 p, z.2 ∈ U :=
    (continuous_snd.tendsto p).eventually (hU.mem_nhds hpU)
  have hj : ∀ᶠ z : φ.interiorTimeDomain × φ.Carrier in 𝓝 p, (z.1 : ℝ) ∈ J :=
    ((continuous_subtype_val.comp continuous_fst).tendsto p).eventually hJ
  have hevent : ∀ᶠ z : φ.interiorTimeDomain × φ.Carrier in 𝓝 p,
      (g z).2 = χ z.2 ∧ ((g z).1 : ℝ) = (z.1 : ℝ) := by
    filter_upwards [hu, hj] with z hzU hzJ
    let w : ψ.interiorTimeDomain × ψ.Carrier := (⟨z.1, hJψ hzJ⟩, χ z.2)
    have hm : φ.toCoveredSpacetime hφ hnφ z = ψ.toCoveredSpacetime hψ hnψ w :=
      heq z.2 hzU z.1 z.1.2 (hJψ hzJ) hzJ
    have hg : g z = w := by
      dsimp only [g, Function.comp_apply]
      rw [hm]
      exact ψ.coveredPartialHomeomorph_symm_apply_toCovered hψ hnψ w
    exact ⟨by rw [hg], by rw [hg]⟩
  have hsnd : ContMDiffAt ((𝓘(ℝ)).prod (𝓡 φ.dim)) (𝓡 ψ.dim) ∞
      (fun z => (g z).2) p :=
    ((hχ ⟨p.2, hpU⟩).contMDiffAt.comp p contMDiffAt_snd).congr_of_eventuallyEq
      (hevent.mono fun _ hz => hz.1)
  have hreal : ContMDiffAt ((𝓘(ℝ)).prod (𝓡 φ.dim)) 𝓘(ℝ) ∞
      (fun z => ((g z).1 : ℝ)) p :=
    (contMDiff_subtype_val.contMDiffAt.comp p contMDiffAt_fst).congr_of_eventuallyEq
      (hevent.mono fun _ hz => hz.2)
  have hfst : ContMDiffAt ((𝓘(ℝ)).prod (𝓡 φ.dim)) 𝓘(ℝ) ∞
      (fun z => (g z).1) p :=
    (ContMDiffAt.subtypeVal_comp_iff ψ.interiorTimeDomain (fun z => (g z).1) p).mp hreal
  simpa only [Prod.eta] using hfst.prodMk hsnd

end RicciFlow.Geometry.SpacetimeChart
