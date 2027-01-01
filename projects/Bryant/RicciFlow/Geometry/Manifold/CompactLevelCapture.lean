/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.Sequences
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.Basic

/-! # Locating whole compact level components using finite convergent local charts

Chart cores need only meet along genuinely represented stage points. A level
that meets a patch boundary is captured by the interior of another patch
whenever the marked limit level has this property. This prevents a component
from escaping through artificial patch boundaries.
-/
noncomputable section
open Set Filter Topology
open scoped Topology
namespace Topology
variable {ι Z : Type*} [Finite ι] {X : ι → Type*}
  [∀ i, TopologicalSpace (X i)] [∀ i, FirstCountableTopology (X i)]
  {Y : ℕ → Type*} [∀ n, TopologicalSpace (Y n)]

/-- If all limiting points at the marked height are covered by interiors,
exact overlap of approximating charts forces the same interior containment for
the entire varying level inside their finite union of compact cores. -/
theorem eventually_level_subset_interior_of_chart_cores
    (K : ∀ i, Set (X i)) (hK : ∀ i, IsCompact (K i)) (π : ∀ i, X i → Z)
    (P : ∀ n i, X i → Y n) (hop : ∀ i, ∀ᶠ n in atTop, IsOpenMap (P n i))
    (height : ∀ n, Y n → ℝ) (h : ∀ i, X i → ℝ) {levels : ℕ → ℝ} {c : ℝ}
    (hc : Tendsto levels atTop (𝓝 c))
    (hh : ∀ i, ∀ {σ : ℕ → ℕ}, StrictMono σ → ∀ {p : X i} {ps : ℕ → X i},
      (∀ n, ps n ∈ K i) → Tendsto ps atTop (𝓝 p) →
        Tendsto (fun n => height (σ n) (P (σ n) i (ps n))) atTop (𝓝 (h i p)))
    (hcover : ∀ i, ∀ p ∈ K i, h i p = c → ∃ j, ∃ q ∈ interior (K j), π i p = π j q)
    (hsync : ∀ i j, ∀ {p : X i} {q : X j}, π i p = π j q →
      ∀ {σ : ℕ → ℕ}, StrictMono σ → ∀ {ps : ℕ → X i}, Tendsto ps atTop (𝓝 p) →
        ∃ qs : ℕ → X j, Tendsto qs atTop (𝓝 q) ∧
          ∀ᶠ n in atTop, P (σ n) j (qs n) = P (σ n) i (ps n)) :
    ∀ᶠ n in atTop, let B := ⋃ i, P n i '' K i
      B ∩ {y | height n y = levels n} ⊆ interior B := by
  classical
  have hi (i : ι) : ∀ᶠ n in atTop, ∀ p ∈ K i, height n (P n i p) = levels n →
      P n i p ∈ interior (⋃ j, P n j '' K j) := by
    by_contra! hn
    obtain ⟨σ, hσ, hs⟩ := extraction_of_frequently_atTop hn
    choose ps hps hval hbad using hs
    obtain ⟨p, hp, θ, hθ, hθp⟩ := (hK i).isSeqCompact hps
    have hv := hh i (hσ.comp hθ) (fun n => hps (θ n)) hθp
    have heq : h i p = c := tendsto_nhds_unique hv
      ((hc.comp (hσ.comp hθ).tendsto_atTop).congr
        (fun n => (hval (θ n)).symm))
    obtain ⟨j, q, hq, hpq⟩ := hcover i p hp heq
    obtain ⟨qs, hqs, he⟩ := hsync i j hpq (hσ.comp hθ) hθp
    have hmem := hqs.eventually (isOpen_interior.mem_nhds hq)
    obtain ⟨n, he', hmem', ho⟩ := (he.and
      (hmem.and ((hσ.comp hθ).tendsto_atTop.eventually (hop j)))).exists
    apply hbad (θ n)
    change P (σ (θ n)) j (qs n) = P (σ (θ n)) i (ps (θ n)) at he'
    rw [← he']
    apply interior_maximal (t := P (σ (θ n)) j '' interior (K j))
      ((image_mono interior_subset).trans (subset_iUnion (fun k => P (σ (θ n)) k '' K k) j))
      (ho _ isOpen_interior)
    exact mem_image_of_mem _ hmem'
  filter_upwards [Filter.eventually_all.mpr hi] with n hn
  dsimp only
  rintro y ⟨hy, hl⟩
  obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.mp hy
  exact hn i p hp hl

/-- A finite union of compact chart cores captures a compact, relatively
open portion of the exact level whenever that portion lies in its interior.
Each connected component of the full level meeting it is compact. -/
theorem isCompact_connectedComponent_of_level_subset_interior {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] {B : Set Y} (hB : IsCompact B)
    {f : Y → ℝ} (hf : Continuous f) (c : ℝ)
    (hi : B ∩ {y | f y = c} ⊆ interior B) (p : {y : Y | f y = c}) (hp : p.val ∈ B) :
    IsCompact (connectedComponent p) := by
  let L := {y : Y | f y = c}
  have hL : IsClosed L := isClosed_eq hf continuous_const
  let W : Set L := Subtype.val ⁻¹' B
  have hW : W = Subtype.val ⁻¹' interior B := by
    ext z
    change z.val ∈ B ↔ z.val ∈ interior B
    exact ⟨fun hz => hi ⟨hz, z.2⟩, fun hz => interior_subset hz⟩
  have hcl : IsClopen W := ⟨hB.isClosed.preimage continuous_subtype_val,
    hW ▸ isOpen_interior.preimage continuous_subtype_val⟩
  have hsmall : connectedComponent p ⊆ W := hcl.connectedComponent_subset hp
  exact (hL.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage hB).of_isClosed_subset
    isClosed_connectedComponent hsmall

end Topology
