/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Bases

/-!
# Countable global Lipschitz images from local parametrizations

Finite-dimensional target coordinates extend Lipschitz restrictions to globally
Lipschitz maps, with no claim of a sharp extension constant. Countable local
covers then give exact image coverage, including for nonmeasurable covered sets.
Source: Chow--Jiang--Naber, Chapter2 `def 2.5 04112025` and the positive-cutoff
remarks in Chapters6 and8, working book v60. Global parameter domains satisfy the
book's measurable-domain requirement; no Hausdorff normalization is used.
-/
open Set Metric
open scoped NNReal Topology
noncomputable section

namespace LipschitzOnWith

variable {X E : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A Lipschitz map on any subset has a globally Lipschitz extension when
its target is a finite-dimensional real normed space. No preservation of
the Lipschitz constant is asserted. -/
theorem exists_lipschitz_extension {f : X → E} {s : Set X} {K : ℝ≥0}
    (hf : LipschitzOnWith K f s) :
    ∃ g : X → E, (∃ K' : ℝ≥0, LipschitzWith K' g) ∧ EqOn f g s := by
  let e := (Module.finBasis ℝ E).equivFunL
  obtain ⟨g, hg, heq⟩ := (e.lipschitzWith.comp_lipschitzOnWith hf).extend_pi
  refine ⟨e.symm ∘ g, ⟨_, e.symm.lipschitzWith.comp hg⟩, ?_⟩
  intro x hx
  change f x = e.symm (g x)
  rw [← heq hx]
  exact (e.symm_apply_apply (f x)).symm

end LipschitzOnWith

namespace Set

variable {X E : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Local coverage by Lipschitz images yields a countable cover by globally
Lipschitz images of the same parameter space. The covered set need not be
measurable or closed. -/
theorem exists_countable_lipschitz_cover_of_locally_image {s : Set E}
    (hlocal : ∀ x ∈ s, ∃ U : Set E, U ∈ 𝓝[s] x ∧
      ∃ K : ℝ≥0, ∃ f : X → E, ∃ D : Set X,
        LipschitzOnWith K f D ∧ s ∩ U ⊆ f '' D) :
    ∃ C : Set (X → E), C.Countable ∧
      (∀ f ∈ C, ∃ K : ℝ≥0, LipschitzWith K f) ∧
      s ⊆ ⋃ f ∈ C, range f := by
  classical
  choose U hU K f D hf hcover using (fun x : s => hlocal x x.property)
  choose F hF hEq using (fun x : s => (hf x).exists_lipschitz_extension)
  have hnhds (x : s) : (Subtype.val : s → E) ⁻¹' U x ∈ 𝓝 x :=
    preimage_coe_mem_nhds_subtype.mpr (hU x)
  obtain ⟨A, hA, hAcov⟩ := countable_cover_nhds hnhds
  refine ⟨F '' A, hA.image F, ?_, ?_⟩
  · rintro g ⟨x, hx, rfl⟩
    exact hF x
  · intro y hy
    have hymem : (⟨y, hy⟩ : s) ∈ ⋃ x ∈ A,
        (Subtype.val : s → E) ⁻¹' U x := by
      rw [hAcov]
      exact mem_univ _
    obtain ⟨x, hx, hyU⟩ := mem_iUnion₂.mp hymem
    obtain ⟨z, hz, hzy⟩ := hcover x ⟨hy, hyU⟩
    refine mem_iUnion₂.mpr ⟨F x, ⟨x, hx, rfl⟩, ?_⟩
    exact ⟨z, (hEq x hz).symm.trans hzy⟩

end Set

namespace Set
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [SecondCountableTopology X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The image of a set on which a map is locally C¹ is covered by countably
many globally Lipschitz maps of the original parameter space. The constants
may vary from patch to patch. No global volume or injectivity is asserted. -/
theorem exists_countable_lipschitz_cover_image_of_contDiffAt
    {f : X → E} {s : Set X} (hf : ∀ x ∈ s, ContDiffAt ℝ 1 f x) :
    ∃ C : Set (X → E), C.Countable ∧
      (∀ g ∈ C, ∃ K : ℝ≥0, LipschitzWith K g) ∧
      f '' s ⊆ ⋃ g ∈ C, range g := by
  classical
  choose K U hU hLip using (fun x : s => (hf x x.property).exists_lipschitzOnWith)
  choose F hF hEq using (fun x : s => (hLip x).exists_lipschitz_extension)
  have hnhds (x : s) : (Subtype.val : s → X) ⁻¹' U x ∈ 𝓝 x :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds (hU x)
  obtain ⟨A, hA, hAcov⟩ := countable_cover_nhds hnhds
  refine ⟨F '' A, hA.image F, ?_, ?_⟩
  · rintro g ⟨x, hx, rfl⟩
    exact hF x
  · rintro y ⟨x, hx, rfl⟩
    have hxmem : (⟨x, hx⟩ : s) ∈ ⋃ z ∈ A,
        (Subtype.val : s → X) ⁻¹' U z := by
      rw [hAcov]
      exact mem_univ _
    obtain ⟨z, hz, hxU⟩ := mem_iUnion₂.mp hxmem
    refine mem_iUnion₂.mpr ⟨F z, ⟨z, hz, rfl⟩, ?_⟩
    exact ⟨x, (hEq z hxU).symm⟩

end Set
