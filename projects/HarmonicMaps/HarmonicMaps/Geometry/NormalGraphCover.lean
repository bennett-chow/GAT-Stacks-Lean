/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.CountableLipschitzCover
import HarmonicMaps.Geometry.NormalGraphMass
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Countable Lipschitz images from local normal graphs

Actual Lipschitz normal graph patches of fixed rank give an exact countable
cover by global Euclidean images of that rank. Ambient truncation and rank zero
are included; neither a uniform mass bound nor a zero-cutoff graph is assumed.
Source: Chapter8's positive-cutoff rectifiability remark, working book v60.
-/
open Set Metric
open scoped NNReal Topology
noncomputable section

namespace Set
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A set locally contained in Lipschitz normal graphs of a fixed dimension
is covered by countably many globally Lipschitz images of Euclidean space
of that dimension. Ambient truncation and nonmeasurable sets are allowed. -/
theorem exists_countable_lipschitz_cover_of_locally_normalGraph {s : Set E} (k : ℕ)
    (hlocal : ∀ x ∈ s, ∃ r > 0, ∃ P : Submodule ℝ E,
      Module.finrank ℝ P = k ∧ ∃ q : E, ∃ g : P → Pᗮ, ∃ U : Set P, ∃ K : ℝ≥0,
        LipschitzOnWith K g U ∧
        s ∩ ball x r ⊆ (fun v : P => q + (v : E) + (g v : E)) '' U) :
    ∃ C : Set (EuclideanSpace ℝ (Fin k) → E), C.Countable ∧
      (∀ f ∈ C, ∃ K : ℝ≥0, LipschitzWith K f) ∧
      s ⊆ ⋃ f ∈ C, range f := by
  apply exists_countable_lipschitz_cover_of_locally_image
  intro x hx
  obtain ⟨r, hr, P, hdim, q, g, U, K, hg, hcover⟩ := hlocal x hx
  let J : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] P :=
    ((stdOrthonormalBasis ℝ P).reindex (finCongr hdim)).repr.symm
  let G : P → E := fun v => q + (v : E) + (g v : E)
  have hG : LipschitzOnWith (1 + K) G U := P.lipschitzOnWith_normalGraph q hg
  refine ⟨ball x r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr),
    (1 + K) * 1, G ∘ J, J ⁻¹' U,
    hG.comp J.lipschitzWith.lipschitzOnWith (fun _ hy => hy), ?_⟩
  intro y hy
  obtain ⟨v, hv, hvy⟩ := hcover hy
  refine ⟨J.symm v, ?_, ?_⟩
  · simpa only [mem_preimage, J.apply_symm_apply] using hv
  · simpa only [Function.comp_apply, J.apply_symm_apply] using hvy

end Set

