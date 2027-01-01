/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Basic
import Mathlib.Topology.Compactness.LocallyCompact

/-! # Compact smooth convergence is local on an open cover -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology
namespace RicciFlow.Analysis.Calculus.Compactness
open DifferentialGeometry.CheegerGromovCompactness
variable {E F κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [LocallyCompactSpace E]

/-- Compact smooth convergence on an open cover gives compact smooth convergence
on the covered set. Only finitely many local prefixes are combined for each
compact set and derivative order. -/
theorem mapCInfConvergenceOnCompacts_of_open_cover
    (U : Set E) (V : κ → Set E) (hV : ∀ i, IsOpen (V i))
    (hcover : U ⊆ ⋃ i, V i) (f : ℕ → E → F) (g : E → F)
    (hconv : ∀ i, MapCInfConvergenceOnCompacts (V i) f g) :
    MapCInfConvergenceOnCompacts U f g := by
  classical
  intro K hK hKU p ε hε
  have hloc (x : K) : ∃ i L, IsCompact L ∧ x.val ∈ interior L ∧ L ⊆ V i := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover (hKU x.property))
    obtain ⟨L, hLc, hxL, hLV⟩ := exists_compact_subset (hV i) hi
    exact ⟨i, L, hLc, hxL, hLV⟩
  choose idx L hLc hxL hLV using hloc
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K => interior (L x))
    (fun _ => isOpen_interior) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxL ⟨x, hx⟩⟩)
  have hb (x : K) : ∀ᶠ n in atTop, ∀ r ≤ p, ∀ y ∈ L x, mapDerivNorm r (f n) g y ≤ ε := by
    obtain ⟨N, hN⟩ := hconv (idx x) (L x) (hLc x) (hLV x) p ε hε
    exact eventually_atTop.mpr ⟨N, hN⟩
  have hfinite : ∀ᶠ n in atTop, ∀ x ∈ s, ∀ r ≤ p, ∀ y ∈ L x,
      mapDerivNorm r (f n) g y ≤ ε :=
    s.eventually_all.mpr (fun x _ => hb x)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hfinite
  refine ⟨N, ?_⟩
  intro n hn r hr y hy
  obtain ⟨x, hx, hyL⟩ := mem_iUnion₂.mp (hs hy)
  exact hN n hn x hx r hr y (interior_subset hyL)

end RicciFlow.Analysis.Calculus.Compactness
