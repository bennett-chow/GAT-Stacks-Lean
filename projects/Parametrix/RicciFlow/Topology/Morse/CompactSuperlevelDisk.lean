/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.Morse.SuperlevelDisk
import RicciFlow.Topology.Connected.Superlevel
import DifferentialGeometry.Topology.Morse.CriticalExtrema

/-! # Whole compact superlevels with one nondegenerate critical point -/

open Set Metric
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.Morse

/-- A compact whole superlevel with a unique critical point, lying strictly above
its threshold, is a smooth closed disk when that point is nondegenerate. The local maximum is
derived from compactness and critical uniqueness, rather than assumed. -/
theorem exists_partialDiffeomorph_closedBall_of_compact_superlevel
    {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {p : M}
    (hnd : IsNondegenerateCriticalPointAt I f p)
    {a : ℝ} (ha : a < f p) (hcompact : IsCompact {x | a ≤ f x})
    (hunique : ∀ x, a ≤ f x → IsCriticalPointAt I f x → x = p) :
    let V := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
    ∃ r : ℝ, 0 < r ∧ ∃ Ψ : PartialDiffeomorph 𝓘(ℝ, V) I V M ∞,
      closedBall 0 r ⊆ Ψ.source ∧
      Ψ '' closedBall 0 r = {x | a ≤ f x} ∧
      Ψ '' ball 0 r = interior {x | a ≤ f x} ∧
      Ψ '' ball 0 r = {x | a < f x} ∧
      Ψ '' sphere 0 r = frontier {x | a ≤ f x} ∧
      Ψ '' sphere 0 r = {x | f x = a} ∧
      p ∈ Ψ '' ball 0 r := by
  dsimp only
  have : LocallyConnectedSpace H := I.toHomeomorph.locallyConnectedSpace
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  obtain ⟨q, hq, hqmax⟩ := hcompact.exists_isMaxOn ⟨p, ha.le⟩ hf.continuous.continuousOn
  have hpq : f p ≤ f q := hqmax ha.le
  have hqglobal : ∀ x, f x ≤ f q := by
    intro x
    by_cases hx : a ≤ f x
    · exact hqmax hx
    · exact (lt_of_not_ge hx).le.trans (ha.le.trans hpq)
  have hqmax' : IsLocalMax f q := Filter.Eventually.of_forall hqglobal
  have hqp : q = p := hunique q hq
    (isCriticalPointAt_of_isLocalMax hqmax' BoundarylessManifold.isInteriorPoint)
  have hmax : IsLocalMax f p := hqp ▸ hqmax'
  have hpre : IsPreconnected {x | a ≤ f x} := by
    apply hf.continuous.isPreconnected_ge_of_subsingleton_localMax hcompact
    intro x hx y hy
    have hx' := hunique x hx.1
      (isCriticalPointAt_of_isLocalMax hx.2 BoundarylessManifold.isInteriorPoint)
    have hy' := hunique y hy.1
      (isCriticalPointAt_of_isLocalMax hy.2 BoundarylessManifold.isInteriorPoint)
    exact hx'.trans hy'.symm
  have hc : connectedComponentIn {x | a ≤ f x} p = {x | a ≤ f x} := by
    apply Subset.antisymm (connectedComponentIn_subset _ _)
    exact hpre.subset_connectedComponentIn ha.le subset_rfl
  have hband : IsCompact (f ⁻¹' Icc a (f p)) :=
    hcompact.of_isClosed_subset (isClosed_Icc.preimage hf.continuous) (fun _ hx => hx.1)
  have hregular : ∀ x, f x ∈ Ico a (f p) → ¬ IsCriticalPointAt I f x := by
    intro x hx hcrit
    have heq := hunique x hx.1 hcrit
    exact (lt_irrefl (f p)) (heq ▸ hx.2)
  obtain ⟨r, hr, Ψ, hs, hclosed, hinterior, hopen, hfrontier, hlevel, hp⟩ :=
    exists_partialDiffeomorph_closedBall_superlevel_component hf hnd hmax ha hband hregular
  rw [hc] at hclosed hinterior hopen hfrontier hlevel
  have hgt : {x | a ≤ f x} ∩ {x | a < f x} = {x | a < f x} := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq]
    exact and_iff_right_of_imp (fun h => h.le)
  have heq : {x | a ≤ f x} ∩ {x | f x = a} = {x | f x = a} := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq]
    exact and_iff_right_of_imp (fun h => h.ge)
  rw [hgt] at hopen
  rw [heq] at hlevel
  exact ⟨r, hr, Ψ, hs, hclosed, hinterior, hopen, hfrontier, hlevel, hp⟩

end DifferentialGeometry.Topology.Morse
