/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitRowMaximalSlice
import RicciFlow.Bamler.Entropy.Signs

/-! # The presentation child of the row-maximal slice, over its geometric child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Thm_limit_from_almost_cone`
(line 5742): "after passing to a subsequence" the regular part of the limit slice is
presented by the diagonal charts of Bamler II, Theorems 9.31 and 9.58.

The frozen child `RowSlicePresentationStatement` of `ConeLimitRowMaximalSlice.lean` is
closed here over one named child, `RowSliceDiagonalChartsStatement`, which is the same
statement *hereditary along subsequences*: along any subsequence on which the unit
entropies and the slice ages already converge, a further subsequence carries a
presentation. Proved here:

* `SplitStaticRows.entropy_mem`: the unit entropies of split static rows lie in
  `[-A, 0]` (`pointedNashEntropy_nonpos` on the regular kernel slab of length `≥ 4`);
* the Bolzano–Weierstrass extraction of the entropies and of the ages in `[1, 2]`;
* the assembly `rowSlicePresentation_of_diagonalCharts`.

**Truth and vacuity.** The presentation is not vacuous: the field `covers` excludes
an empty or partial `Limit` as soon as the rows have points of curvature radius `≥ ρ`
and potential `≤ G` at the slices (as near the `H`-centres of almost Gaussian rows).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The unit entropies of split static rows lie in `[-A, 0]`. -/
theorem SplitStaticRows.entropy_mem [NeZero (Module.finrank ℝ E)] {k : ℕ} {A : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} (hrows : SplitStaticRows k A X δ y) (i : ℕ) :
    (X i).entropy ∈ Icc (-A) 0 := by
  refine ⟨hrows.entropy i, ?_⟩
  have hJ := hrows.regular i
  have hJT : Icc (X i).kernelStart (X i).time ⊆ (X i).domain.carrier :=
    hJ.trans (X i).domain.regular_subset
  have hflow : Ioo (X i).kernelStart (X i).time ⊆ (X i).domain.regular :=
    Ioo_subset_Icc_self.trans hJ
  have hg := (X i).data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hδ := hrows.tolerance_pos i
  have h4 : 4 ≤ (δ i)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hδ]
    linarith [hrows.tolerance_le i]
  have hks := hrows.kernel_start i
  simp only [splittingStart, one_pow, mul_one] at hks
  have h1 : (1 : ℝ) ≤ (X i).time - (X i).kernelStart := by linarith
  exact pointedNashEntropy_nonpos (X i).data.S (X i).data.isSolution (X i).isKernel hg le_rfl
    hflow hJT ⟨one_pos, h1⟩ (X i).data.basepoint

/-- **Child (diagonal charts, Bamler II Theorems 9.31 and 9.58).** Along every
subsequence `ψ` of the rows on which the unit entropies converge to `W` and the slice
ages converge to `a ∈ [1, 2]`, a further subsequence carries a `RowSlicePresentation`.

Source: Bamler III, `RF-30-arxiv-2.tex`, the setting of Subsection 15.1 (l.4552–4561,
the diffeomorphisms `ψ_i : U_i → V_i` of Bamler II Theorem 9.31 describing smooth
convergence on `R*`) and the first sentence of the proof of `Thm_limit_from_almost_cone`
(l.5742). Why it is true: every subsequence of the rows again satisfies the hypotheses,
so it has an `𝔽`-converging further subsequence (Bamler II, Theorem 7.6, as in
`exists_kernelSlabPair_limit`). The time `-a` slice of `R*` is a smooth
four-manifold (dimension `n` since the rows are noncollapsed). The charts of
Theorem 9.31, restricted to that slice and composed with the row time `t_i → -a`, give
`chart`, `exhausts`, `metric_converges` (the limit is static on `R` because the rows
are almost static with `δ_i → 0`, so `Ric → 0` locally smoothly), `potential_converges`
and `tests` (smooth convergence of the conjugate heat kernels on `R*`). `covers` is
Theorem 9.58 (`thm924`): good row points with `f ≤ G` stay at bounded distance from the
`H`-centres (Gaussian bounds), subconverge, and their limits lie in `R*` with
`r_Rm ≥ ρ`, which is a compact subset of the slice. -/
def RowSliceDiagonalChartsStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k Δ : ℕ) : Prop :=
  ∀ hdim : Module.finrank ℝ E = 4, WorkingAssumptionStatement.{u} E Δ →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) (hrows : SplitStaticRows k A X δ y),
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  letI : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  KernelSlabPairLimit X hrows.hasRegularKernelSlab →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ W a : ℝ, a ∈ Icc (1 : ℝ) 2 →
    Tendsto (fun i => (X (ψ i)).entropy) atTop (𝓝 W) →
    Tendsto (fun i => (X (ψ i)).time - t (ψ i)) atTop (𝓝 a) →
    ∃ P : RowSlicePresentation X t, ∃ κ : ℕ → ℕ, StrictMono κ ∧ P.subsequence = ψ ∘ κ

/-- **The presentation child over the diagonal-charts child.** The entropies and the
ages subconverge (Bolzano–Weierstrass in `[-A, 0] × [1, 2]`); the diagonal charts along
that subsequence give the presentation. -/
theorem rowSlicePresentation_of_diagonalCharts {k Δ : ℕ}
    (hcharts : RowSliceDiagonalChartsStatement.{u} E k Δ) :
    RowSlicePresentationStatement.{u} E k Δ := by
  intro hdim hWA A X δ y hrows htime hself hpair t hage
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hb : Bornology.IsBounded (Icc (-A) 0 ×ˢ Icc (1 : ℝ) 2) :=
    (isCompact_Icc.prod isCompact_Icc).isBounded
  obtain ⟨⟨W, a⟩, hWa, ψ, hψ, hlim⟩ := tendsto_subseq_of_bounded hb
    (x := fun i => ((X i).entropy, (X i).time - t i))
    (fun i => ⟨hrows.entropy_mem i, hage i⟩)
  have hclosed : IsClosed (Icc (-A) 0 ×ˢ Icc (1 : ℝ) 2) := isClosed_Icc.prod isClosed_Icc
  have hmem : (W, a) ∈ Icc (-A) 0 ×ˢ Icc (1 : ℝ) 2 := hclosed.closure_eq ▸ hWa
  obtain ⟨P, -⟩ := hcharts hdim hWA A X δ y hrows htime hself hpair t hage ψ hψ W a hmem.2
    (hlim.fst_nhds) (hlim.snd_nhds)
  exact ⟨P⟩

end RicciFlow.Bamler.Structure
