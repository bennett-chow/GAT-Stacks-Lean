/-
Copyright (c) 2026 Bennett Chow, Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted), Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.ChartJetComparison
import RicciFlow.Analysis.Manifold.ChartJetSub
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Analysis.Normed.Group.Uniform

/-!
# Continuity of actual finite jets from a covering observation norm

Convergence in one covering finite chart observation implies convergence on any
other finite family. Continuity in that norm then yields joint continuity of the
actual spatial derivatives on every full open preferred-chart target. No time
or parameter derivative, extra spatial derivative, or interior-core cover is
assumed.

## Recovering actual local jet continuity from finite observations

Continuity of actual observations in one covering finite family transfers
to every finite compact chart family. Evaluation then recovers joint
continuity of the actual spatial jets on open core interiors.

## Provenance
This path was added independently on two lineages. The first part is the
main lineage text; the second part is the KernelFoundations text at
the earlier revision. The two parts share no declaration name, and each keeps its own
section, namespace and variables.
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

end

noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
namespace ChartedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
variable {P : Type*} [TopologicalSpace P]

/-- Continuity of actual Cm observations in a covering family transfers to
any finite compact-core family, without an extra spatial derivative. -/
theorem continuous_finiteChartJetObservation_of_cover
    {ι κ : Type*} [Finite ι] [Finite κ]
    (A : ι → CompactPreferredChartCore I M) (B : κ → CompactPreferredChartCore I M)
    (hcover : ∀ y : M, ∃ j, y ∈ (extChartAt I (B j).center).symm '' (B j).carrier)
    (m : ℕ) (f : P → M → ℝ) (hf : ∀ p, ContMDiff I 𝓘(ℝ, ℝ) m (f p))
    (hc : Continuous (fun p => finiteChartJetObservation B m (f p) (hf p))) :
    Continuous (fun p => finiteChartJetObservation A m (f p) (hf p)) := by
  let : Fintype ι := Fintype.ofFinite ι
  let : Fintype κ := Fintype.ofFinite κ
  obtain ⟨D, _, hD⟩ := exists_finiteChartJetObservation_norm_le A B hcover m
  let a (p : P) := finiteChartJetObservation A m (f p) (hf p)
  let b (p : P) := finiteChartJetObservation B m (f p) (hf p)
  have hb (p q : P) : ‖a p - a q‖ ≤ D * ‖b p - b q‖ := by
    have h := hD (f p - f q) ((hf p).sub (hf q))
    simp only [finiteChartJetObservation_sub A m (f p) (f q) (hf p) (hf q),
      finiteChartJetObservation_sub B m (f p) (f q) (hf p) (hf q)] at h
    exact h
  apply continuous_iff_continuousAt.mpr
  intro p
  have hbcont : Tendsto b (𝓝 p) (𝓝 (b p)) := hc.continuousAt
  have hbn := (tendsto_iff_norm_sub_tendsto_zero (f := b) (a := 𝓝 p) (b := b p)).mp hbcont
  have ht : Tendsto (fun q => D * ‖b q - b p‖) (𝓝 p) (𝓝 0) := by
    have h := (tendsto_const_nhds (x := D)).mul hbn
    simpa only [mul_zero] using h
  have hn : Tendsto (fun q => ‖a q - a p‖) (𝓝 p) (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) (fun q => hb q p) ht
  have ha := (tendsto_iff_norm_sub_tendsto_zero (f := a) (a := 𝓝 p) (b := a p)).mpr hn
  exact ha

omit [T2Space M] in
/-- The actual jet fields on a compact core are jointly continuous when their
observation family is continuous. -/
theorem continuous_iteratedFDeriv_chart_core_of_observation
    {ι : Type*} (K : ι → CompactPreferredChartCore I M)
    (m : ℕ) (f : P → M → ℝ) (hf : ∀ p, ContMDiff I 𝓘(ℝ, ℝ) m (f p))
    (hc : Continuous (fun p => finiteChartJetObservation K m (f p) (hf p)))
    (i : ι) {q : ℕ} (hq : q ≤ m) :
    Continuous (fun z : P × (K i).carrier => iteratedFDeriv ℝ q
      (fun x => f z.1 ((extChartAt I (K i).center).symm x)) z.2.val) := by
  let j : Fin (m + 1) := ⟨q, by omega⟩
  have hh : Continuous (fun p => finiteChartJetObservation K m (f p) (hf p) i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hc)
  have he := continuous_eval.comp ((hh.comp continuous_fst).prodMk continuous_snd)
  exact he

omit [T2Space M] in
/-- On open core interiors these are actual derivatives on the original open
chart domain; they remain jointly continuous in the arbitrary parameter. -/
theorem continuousOn_iteratedFDeriv_chart_interior_of_observation
    {ι : Type*} (K : ι → CompactPreferredChartCore I M)
    (m : ℕ) (f : P → M → ℝ) (hf : ∀ p, ContMDiff I 𝓘(ℝ, ℝ) m (f p))
    (hc : Continuous (fun p => finiteChartJetObservation K m (f p) (hf p)))
    (i : ι) {q : ℕ} (hq : q ≤ m) :
    ContinuousOn (fun z : P × E => iteratedFDeriv ℝ q
      (fun x => f z.1 ((extChartAt I (K i).center).symm x)) z.2)
      (univ ×ˢ interior (K i).carrier) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hmap : Continuous (fun z : (univ : Set P) ×ˢ interior (K i).carrier =>
      (z.val.1, (⟨z.val.2, interior_subset z.property.2⟩ : (K i).carrier))) :=
    continuous_subtype_val.fst.prodMk (continuous_subtype_val.snd.subtype_mk _)
  exact (continuous_iteratedFDeriv_chart_core_of_observation K m f hf hc i hq).comp hmap

omit [T2Space M] in
/-- A covering actual observation family controls continuity at every manifold
point, using only its order-zero component. -/
theorem continuous_apply_of_finiteChartObservation
    {ι : Type*} (K : ι → CompactPreferredChartCore I M)
    (hcover : ∀ y : M, ∃ i, y ∈ (extChartAt I (K i).center).symm '' (K i).carrier)
    (m : ℕ) (f : P → M → ℝ) (hf : ∀ p, ContMDiff I 𝓘(ℝ, ℝ) m (f p))
    (hc : Continuous (fun p => finiteChartJetObservation K m (f p) (hf p))) (x : M) :
    Continuous (fun p => f p x) := by
  obtain ⟨i, y, hy, rfl⟩ := hcover x
  have hj := continuous_iteratedFDeriv_chart_core_of_observation K m f hf hc i
    (q := 0) (Nat.zero_le m)
  have hh := hj.comp (continuous_id.prodMk
    (continuous_const : Continuous (fun _ : P => (⟨y, hy⟩ : (K i).carrier))))
  have he := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => E) ℝ
    (fun _ => 0)).continuous.comp hh
  simp only [Function.comp_def, id_eq, ContinuousMultilinearMap.apply_apply,
    iteratedFDeriv_zero_apply] at he
  exact he

end ChartedSpace

end
