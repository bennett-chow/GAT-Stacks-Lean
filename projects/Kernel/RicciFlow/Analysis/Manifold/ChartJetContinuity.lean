/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.ChartJetComparison
import RicciFlow.Analysis.Manifold.ChartJetSub
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Compactness.LocallyCompact

/-!
# Continuity of actual finite jets from a covering observation norm

Convergence in one covering finite chart observation implies convergence on any
other finite family. Continuity in that norm then yields joint continuity of the
actual spatial derivatives on every full open preferred-chart target. No time
or parameter derivative, extra spatial derivative, or interior-core cover is
assumed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter
open scoped ContDiff Topology Manifold
namespace ChartedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]

/-- Actual finite-jet convergence transfers from one covering finite family
of cores to any other finite family, without a loss of spatial derivatives. -/
theorem tendsto_finiteChartJetObservation_of_cover
    {ι κ P : Type*} [Finite ι] [Finite κ]
    (A : ι → CompactPreferredChartCore I M) (B : κ → CompactPreferredChartCore I M)
    (hcover : ∀ y : M, ∃ j, y ∈ (extChartAt I (B j).center).symm '' (B j).carrier)
    (m : ℕ) [IsManifold I m M] {l : Filter P}
    (φ : P → M → ℝ) (hφ : ∀ p, ContMDiff I 𝓘(ℝ, ℝ) m (φ p))
    (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ, ℝ) m ψ)
    (hlim : Tendsto (fun p => finiteChartJetObservation B m (φ p) (hφ p)) l
      (𝓝 (finiteChartJetObservation B m ψ hψ))) :
    Tendsto (fun p => finiteChartJetObservation A m (φ p) (hφ p)) l
      (𝓝 (finiteChartJetObservation A m ψ hψ)) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let : Fintype κ := Fintype.ofFinite κ
  obtain ⟨D, _, hb⟩ := exists_finiteChartJetObservation_norm_le A B hcover m
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hbound (p : P) :
      ‖finiteChartJetObservation A m (φ p) (hφ p) - finiteChartJetObservation A m ψ hψ‖ ≤
        D * ‖finiteChartJetObservation B m (φ p) (hφ p) -
          finiteChartJetObservation B m ψ hψ‖ := by
    have hb0 := hb (φ p - ψ) ((hφ p).sub hψ)
    rw [finiteChartJetObservation_sub A m (φ p) ψ (hφ p) hψ,
      finiteChartJetObservation_sub B m (φ p) ψ (hφ p) hψ] at hb0
    exact hb0
  apply squeeze_zero (fun _ => norm_nonneg _) hbound
  simpa only [sub_self, norm_zero, mul_zero] using
    (tendsto_const_nhds (x := D)).mul
      ((hlim.sub (tendsto_const_nhds (x := finiteChartJetObservation B m ψ hψ))).norm)

/-- Continuity in a covering finite observation norm produces joint continuity
of the actual spatial derivatives on every full open preferred-chart target.
Only the same finite order is needed; parameter spaces are arbitrary topological. -/
theorem continuousOn_chart_jets_of_finiteChartObservation
    [FiniteDimensional ℝ E] {ι P : Type*} [Finite ι] [TopologicalSpace P]
    (K : ι → CompactPreferredChartCore I M)
    (hcover : ∀ y : M, ∃ i, y ∈ (extChartAt I (K i).center).symm '' (K i).carrier)
    (m : ℕ) [IsManifold I m M]
    (φ : P → M → ℝ) (hφ : ∀ p, ContMDiff I 𝓘(ℝ, ℝ) m (φ p))
    (hc : Continuous (fun p => finiteChartJetObservation K m (φ p) (hφ p)))
    (x₀ : M) (q : ℕ) (hq : q ≤ m) :
    ContinuousOn (fun z : P × E =>
      iteratedFDeriv ℝ q (φ z.1 ∘ (extChartAt I x₀).symm) z.2)
      (univ ×ˢ (extChartAt I x₀).target) := by
  intro z hz
  obtain ⟨L, hL, hzL, hLt⟩ := exists_compact_subset (isOpen_extChartAt_target x₀) hz.2
  let : CompactSpace L := isCompact_iff_compactSpace.mp hL
  let A : Unit → CompactPreferredChartCore I M := fun _ => ⟨x₀, L, hL, hLt⟩
  have hA : Continuous (fun p => finiteChartJetObservation A m (φ p) (hφ p)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact tendsto_finiteChartJetObservation_of_cover A K hcover m φ hφ (φ p) (hφ p)
      hc.continuousAt.tendsto
  have hqA : Continuous (fun p => finiteChartJetObservation A m (φ p) (hφ p)
      () (⟨q, by omega⟩ : Fin (m + 1))) := (continuous_apply _).comp ((continuous_apply ()).comp hA)
  have heval : Continuous (fun w : P × L =>
      iteratedFDeriv ℝ q (φ w.1 ∘ (extChartAt I x₀).symm) w.2.val) := by
    exact continuous_eval.comp ((hqA.comp continuous_fst).prodMk continuous_snd)
  have hlocal : ContinuousOn (fun w : P × E =>
      iteratedFDeriv ℝ q (φ w.1 ∘ (extChartAt I x₀).symm) w.2) (univ ×ˢ L) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact heval.comp (continuous_subtype_val.fst.prodMk
      (continuous_subtype_val.snd.subtype_mk (fun w => w.property.2)))
  exact (hlocal.continuousAt
    (prod_mem_nhds univ_mem (mem_interior_iff_mem_nhds.mp hzL))).continuousWithinAt

end ChartedSpace
