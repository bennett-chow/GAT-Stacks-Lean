/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/

import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.SpacetimeAscoli
import DifferentialGeometry.Analysis.Calculus.Cutoff.Compact

/-! # Smooth extensions on an exhausting sequence of spacetime charts

For maps known to be smooth only on varying open domains, a subsequence
admits smooth extensions to the ambient Euclidean space. On each compact
part of the limiting domain the extension eventually agrees with the
original map throughout a fixed open neighborhood of that compact set.
-/

noncomputable section
open Set Filter Topology Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry
namespace BryantLaw
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem smooth_extension_on_compact {U K : Set E} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) (f : E → F) (hf : ContDiffOn ℝ ∞ f U) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ EqOn g f K := by
  obtain ⟨χ,hχ,_,hχK,hχU,_⟩ := Analysis.exists_mfd_bump (I := 𝓘(ℝ,E)) hK hU hKU
  refine ⟨fun x => χ x • f x, contDiff_iff_contDiffAt.mpr (fun x => ?_), fun x hx => ?_⟩
  · by_cases hx : x ∈ U
    · exact hχ.contDiff.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hx))
    · have hs : x ∉ tsupport χ := fun h => hx (hχU h)
      apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hs] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
  · change χ x • f x = f x
    rw [show χ x = 1 from hχK.self_of_nhdsSet hx, one_smul]

/-- Simultaneous smooth global realization along a subsequence for an
exhausting family of open domains. Compact sets may include a whole time
interval, a whole angular sphere, or both. -/
theorem smooth_extensions_on_exhausting_domains {D : Set E} (hD : IsOpen D)
    (U : ℕ → Set E) (hU : ∀ n, IsOpen (U n)) (f : ℕ → E → F)
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (U n))
    (hcover : ∀ K : Set E, IsCompact K → K ⊆ D → ∀ᶠ n in atTop, K ⊆ U n) :
    ∃ (σ : ℕ → ℕ) (g : ℕ → E → F), StrictMono σ ∧ (∀ n, ContDiff ℝ ∞ (g n)) ∧
      ∀ K : Set E, IsCompact K → K ⊆ D → ∃ O : Set E, IsOpen O ∧ K ⊆ O ∧ O ⊆ D ∧
        ∀ᶠ n in atTop, EqOn (g n) (f (σ n)) O := by
  classical
  let : LocallyCompactSpace D := hD.locallyCompactSpace
  let L := CompactExhaustion.choice D
  let K (n : ℕ) := Subtype.val '' (L n)
  have hK n : IsCompact (K n) := (L.isCompact n).image continuous_subtype_val
  have hKD n : K n ⊆ D := fun _ ⟨x,_,he⟩ => he ▸ x.property
  choose N hN using fun n => eventually_atTop.mp (hcover (K n) (hK n) (hKD n))
  let σ : ℕ → ℕ := Nat.rec (N 0) (fun n j => max (j+1) (N (n+1)))
  have hσ : StrictMono σ := strictMono_nat_of_lt_succ fun n =>
    (Nat.lt_succ_self (σ n)).trans_le (le_max_left _ _)
  have hindex : ∀ n, N n ≤ σ n
    | 0 => le_rfl
    | n+1 => le_max_right _ _
  choose g hg he using fun n => smooth_extension_on_compact (hU (σ n)) (hK n)
    (hN n (σ n) (hindex n)) (f (σ n)) (hf (σ n))
  refine ⟨σ,g,hσ,hg,fun C hC hCD => ?_⟩
  have hpre : IsCompact ((Subtype.val : D → E) ⁻¹' C) :=
    IsInducing.subtypeVal.isCompact_preimage' hC (by simpa using hCD)
  obtain ⟨j,hj⟩ := L.exists_superset_of_isCompact hpre
  let O := Subtype.val '' interior (L (j+1))
  refine ⟨O, hD.isOpenMap_subtype_val _ isOpen_interior, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨⟨x,hCD hx⟩, L.subset_interior_succ j (hj hx), rfl⟩
  · exact fun _ ⟨x,_,he⟩ => he ▸ x.property
  · filter_upwards [eventually_ge_atTop (j+1)] with n hn
    apply (he n).mono
    exact image_mono (interior_subset.trans (L.subset hn))

end BryantLaw
