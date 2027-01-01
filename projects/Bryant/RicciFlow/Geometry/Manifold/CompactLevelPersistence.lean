/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.CompactLevelCapture
import Mathlib.Topology.Compactness.LocallyCompact

/-! # Persistence of a compact marked level under local convergence -/
noncomputable section
open Set Filter Topology
open scoped Topology
namespace Topology

/-- Suppose the full limiting level through a marked point is compact and covered
by charts with locally compact domains. Suppose local heights converge and the
same stage points can be represented in overlapping limit charts. Then the exact
stage level through the marked point has a compact connected component. Only
regularity in the covering charts is used. -/
theorem eventually_isCompact_level_component_of_marked_charts
    {ι Z : Type*} [TopologicalSpace Z] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, FirstCountableTopology (X i)]
    [∀ i, LocallyCompactSpace (X i)] {Y : ℕ → Type*}
    [∀ n, TopologicalSpace (Y n)] [∀ n, T2Space (Y n)]
    (π : ∀ i, X i → Z) (hπ : ∀ i, IsOpenMap (π i))
    (P : ∀ n i, X i → Y n) (hop : ∀ i, ∀ᶠ n in atTop, IsOpenMap (P n i))
    (hcont : ∀ i, ∀ᶠ n in atTop, Continuous (P n i))
    (h : Z → ℝ) (H : ∀ n, Y n → ℝ) (hH : ∀ n, Continuous (H n))
    (s : ι) (a : X s) (hK : IsCompact {z | h z = h (π s a)})
    (hcov : ∀ z, h z = h (π s a) → ∃ i p, π i p = z)
    (hh : ∀ i, ∀ {σ : ℕ → ℕ}, StrictMono σ → ∀ {p : X i} {ps : ℕ → X i},
      Tendsto ps atTop (𝓝 p) → Tendsto (fun n => H (σ n) (P (σ n) i (ps n))) atTop (𝓝 (h (π i p))))
    (hsync : ∀ i j, ∀ {p : X i} {q : X j}, π i p = π j q →
      ∀ {σ : ℕ → ℕ}, StrictMono σ → ∀ {ps : ℕ → X i}, Tendsto ps atTop (𝓝 p) →
        ∃ qs : ℕ → X j, Tendsto qs atTop (𝓝 q) ∧
          ∀ᶠ n in atTop, P (σ n) j (qs n) = P (σ n) i (ps n)) :
    ∀ᶠ n in atTop, IsCompact (connectedComponent
      (⟨P n s a, rfl⟩ : {y : Y n | H n y = H n (P n s a)})) := by
  classical
  let D := {z | h z = h (π s a)}
  choose i p hi using fun z : D => hcov z z.2
  choose K hKc hpK _ using fun z : D =>
    exists_compact_subset (isOpen_univ : IsOpen (univ : Set (X (i z)))) (mem_univ (p z))
  let O (z : D) := π (i z) '' interior (K z)
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover O
    (fun z => hπ (i z) _ isOpen_interior)
    (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, p _, hpK _, hi _⟩)
  have hc : Tendsto (fun n => H n (P n s a)) atTop (𝓝 (h (π s a))) :=
    hh s strictMono_id tendsto_const_nhds
  let B (n : ℕ) := ⋃ z : T, P n (i z.val) '' K z.val
  have hsmall := eventually_level_subset_interior_of_chart_cores
    (ι := T) (X := fun z => X (i z.val)) (fun z => K z.val)
    (fun z => hKc z.val) (fun z => π (i z.val)) (fun n z => P n (i z.val))
    (fun z => hop (i z.val)) H (fun z x => h (π (i z.val) x)) hc
    (fun z _ hσ _ _ _ hps => hh (i z.val) hσ hps)
    (fun z x _ heq => by
      obtain ⟨y, hy, b, hb, he⟩ := mem_iUnion₂.mp (hT heq)
      exact ⟨⟨y, hy⟩, b, hb, he.symm⟩)
    (fun z w _ _ hpq _ hσ _ hps => hsync (i z.val) (i w.val) hpq hσ hps)
  obtain ⟨z, hz, b, hb, he⟩ := mem_iUnion₂.mp (hT (show π s a ∈ D from rfl))
  obtain ⟨qs, hqs, hsame⟩ := hsync s (i z) he.symm strictMono_id (tendsto_const_nhds (x := a))
  have hcont' : ∀ᶠ n in atTop, ∀ w : T, Continuous (P n (i w.val)) :=
    Filter.eventually_all.mpr fun w => hcont (i w.val)
  filter_upwards [hsmall, hsame, hqs.eventually (isOpen_interior.mem_nhds hb), hcont']
    with n hn hs hq hP
  apply isCompact_connectedComponent_of_level_subset_interior
    (B := B n) (isCompact_iUnion fun w => (hKc w.val).image (hP w)) (hH n) _ hn
  apply mem_iUnion.mpr
  exact ⟨⟨z, hz⟩, qs n, interior_subset hq, hs⟩

end Topology
