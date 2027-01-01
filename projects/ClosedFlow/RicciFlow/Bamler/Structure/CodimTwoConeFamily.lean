/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitFromStrongSplitting
import RicciFlow.Bamler.Entropy.Signs

/-! # The cone family of Prop 16.1 over its limit children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_eps_reg_codim_2`,
lines 5889–5935 (`eq_F_convergence_codim_2` and the application of
`Thm_limit_from_almost_cone`, lines 5742–5776, with `k = n - 1`, `Δ = 1`), in the
model-generic frame `CodimTwoBadRowGen E n Y`, `finrank E = n`.

The frozen child `CodimTwoConeFamilyStatementGen E n` (in `CodimTwoConeSliceLimit.lean`)
is closed here (`codimTwoConeFamilyGen_of_children`) over two named children:

* `CodimTwoConeChartsStatementGen E n` (geometry, lines 5915–5935): along any
  `𝔽`-limit `(φ, R, C)` of the bad rows (`IsBadRowSlabLimit`, produced by the proved
  `exists_isBadRowSlabLimit`) and any further subsequence on which the unit entropies
  converge to `W∞`, after a further subsequence the static selfsimilar cone structure
  of the limit gives, at every age `a ∈ (1, 2)`, charts of the copies `ℝ₊ × ℝ^{n-1}`
  of a finite nonempty link into the rows, with `C^∞` convergence of the coordinates,
  potentials and pulled back metrics, and the exhaustion of the controlled row points
  (`CodimTwoConeChartsGen`);
* `CodimTwoConeChartMassStatementGen E n` (analysis, the area formula): for charts
  with these convergences at one age, the slice measures of chart images of compact
  sets converge to the Gaussian cone mass.

Proved here: the unit entropies lie in `[-Y, 0]` (`CodimTwoBadRowGen.unitEntropy_mem`,
from `pointedNashEntropy_nonpos`), the choice of the entropy subsequence
(Bolzano–Weierstrass), and the assembly.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    MeasurableSpace X.M := borel _
private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    BorelSpace X.M := ⟨rfl⟩

/-- The copy `ℝ × ℝ^k` of the half-space model. -/
abbrev ConeHalfModel (k : ℕ) : Type := ℝ × EuclideanSpace ℝ (Fin k)

/-! ## Metric coordinate expressions on the half-space -/

/-- The coordinate expression `(z, v, w) ↦ g(dψ v, dψ w)` of the metric pulled back by a
map `ψ` of the half-space model. -/
def coneChartMetricCoord {k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (ψ : ConeHalfModel k → M) : ConeHalfModel k × ConeHalfModel k × ConeHalfModel k → ℝ :=
  fun q => g.inner (ψ q.1) (mfderiv 𝓘(ℝ, ConeHalfModel k) 𝓘(ℝ, E) ψ q.1 q.2.1)
    (mfderiv 𝓘(ℝ, ConeHalfModel k) 𝓘(ℝ, E) ψ q.1 q.2.2)

/-- The Euclidean metric `ds² + |dy|²` of the half-space model in coordinates. -/
def coneEuclideanMetricCoord (k : ℕ) :
    ConeHalfModel k × ConeHalfModel k × ConeHalfModel k → ℝ :=
  fun q => q.2.1.1 * q.2.2.1 + inner ℝ q.2.1.2 q.2.2.2

/-! ## The chart data -/

/-- **The cone charts along `σ ∘ subseq`** (lines 5915–5935): the fields of
`CodimTwoConeFamilyGen` except the entropy and the mass, with the base subsequence `σ`
and the entropy limit `W` fixed, and with the `C^∞` convergence of the pulled back
metrics at time `Tᵢ - a` to the Euclidean metric `ds² + |dy|²`. -/
structure CodimTwoConeChartsGen {n : ℕ} {Y : ℝ} (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (σ : ℕ → ℕ) (W : ℝ) where
  /-- The further subsequence. -/
  subseq : ℕ → ℕ
  strictMono : StrictMono subseq
  /-- The `0`-dimensional link. -/
  Link : Type
  [fintype : Fintype Link]
  link_nonempty : Nonempty Link
  /-- The charts at age `a`. -/
  chart : ∀ i, ℝ → Link → ConeHalfModel (codimTwoSplitDim n) → (X (σ (subseq i))).M
  chart_smooth : ∀ i (a : ℝ) (b : Link),
    ContMDiffOn 𝓘(ℝ, ConeHalfModel (codimTwoSplitDim n)) 𝓘(ℝ, E) ∞ (chart i a b)
      {z | 0 < z.1}
  chart_injOn : ∀ a ∈ Ioo (1 : ℝ) 2,
    ∀ K : Set (ConeHalfModel (codimTwoSplitDim n)),
    IsCompact K → K ⊆ {z | 0 < z.1} → ∀ᶠ i in atTop,
      InjOn (fun w : Link × ConeHalfModel (codimTwoSplitDim n) => chart i a w.1 w.2)
        (univ ×ˢ K)
  coordinate_converges : ∀ a ∈ Ioo (1 : ℝ) 2, ∀ (b : Link) (j : Fin (codimTwoSplitDim n)),
    MapCInfConvergenceOnCompacts {z | 0 < z.1}
      (fun i z => y (σ (subseq i)) j ((X (σ (subseq i))).T - a) (chart i a b z))
      (fun z => z.2 j)
  potential_converges : ∀ a ∈ Ioo (1 : ℝ) 2, ∀ b : Link,
    MapCInfConvergenceOnCompacts {z | 0 < z.1}
      (fun i z => (X (σ (subseq i))).potential ((X (σ (subseq i))).T - a) (chart i a b z))
      (fun z => W + (z.1 ^ 2 + ‖z.2‖ ^ 2) / (4 * a))
  /-- `C^∞` convergence of the pulled back metrics at time `Tᵢ - a` to `ds² + |dy|²`. -/
  metric_converges : ∀ a ∈ Ioo (1 : ℝ) 2, ∀ b : Link,
    ∀ K : Set (ConeHalfModel (codimTwoSplitDim n)), IsCompact K → K ⊆ {z | 0 < z.1} →
    ∀ p : ℕ, MapCPConvergenceOn
      (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)) p
      (fun i => coneChartMetricCoord
        ((X (σ (subseq i))).S.base.metric ((X (σ (subseq i))).T - a)) (chart i a b))
      (coneEuclideanMetricCoord (codimTwoSplitDim n))
  exhausts : ∀ a ∈ Ioo (1 : ℝ) 2, ∀ ρ : ℝ, 0 < ρ →
    ∃ K : Set (ConeHalfModel (codimTwoSplitDim n)),
      IsCompact K ∧ K ⊆ {z | 0 < z.1} ∧ ∀ᶠ i in atTop,
        (X (σ (subseq i))).coneGoodSet (y (σ (subseq i))) ((X (σ (subseq i))).T - a) ρ ⊆
          ⋃ b, chart i a b '' K

attribute [instance] CodimTwoConeChartsGen.fintype

/-! ## Children -/

variable (E) in
/-- **Child (the cone charts, lines 5915–5935; `Thm_limit_from_almost_cone`, lines
5742–5776, `k = n - 1`, `Δ = 1`).** Along an `𝔽`-limit `(φ, R, C)` of bad rows with
tolerances tending to zero, strong splitting maps, and almost staticity and
selfsimilarity at `δᵢ → 0`, and along any further subsequence `s` on which the unit
entropies converge to `W`, there are cone charts along a further subsequence. Source
route: `R` is a static selfsimilar flow `(M'∞ × ℝ^{n-1}) × ℝ₋`; after a subsequence the
potentials, coordinates and `qᵢ` converge locally smoothly on the space-time regular part
`ℛ` (Paper II, Theorems 9.31 and 9.58; `Thm_limit_from_strong_splitting`), so one
subsequence serves every age; by the cone theorem (working assumption
`canonicalSplittingRegularity_one`), `{q∞ > 0} ∩ ℛ_{-a}` is `N × ℝ₊ × ℝ^{n-1}` with the
Euclidean metric in `(√q∞, y∞)` over a finite nonempty link `N` (line 5776),
`f∞ = W + (q∞ + |y∞|²)/(4a)`; the charts are the `ψᵢ` composed with the cone map and
smooth compressions onto exhausting boxes. Row points of curvature radius `≥ ρ`,
potential `≤ ρ⁻¹` and `qᵢ ≥ ρ` converge to points of `ℛ_{-a}` with `s ≥ √ρ` and bounded
`(s, y)`. -/
def CodimTwoConeChartsStatementGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (δ : ℕ → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    (∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    (∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C →
      ∀ s : ℕ → ℕ, StrictMono s → ∀ W : ℝ,
        Tendsto (fun i => (X (φ (s i))).unitEntropy) atTop (𝓝 W) →
        Nonempty (CodimTwoConeChartsGen X y (fun i => φ (s i)) W)

variable (E) in
/-- **Child (the Gaussian mass of the chart images; area formula).** For bad rows with
tolerances tending to zero, an age `a ∈ (1, 2)`, finitely many maps `ψᵢ_b` of the
half-space into the rows, smooth on `{s > 0}`, eventually jointly injective on compact
sets, with `fᵢ(Tᵢ - a) ∘ ψᵢ_b → W + (s² + |y|²)/(4a)` and `ψᵢ_b^* g_{Tᵢ - a} → ds² + |dy|²`
in `C^∞` on compact sets, the slice measures of `⋃_b ψᵢ_b(K)` converge to
`#L · ∫_K (4πa)^{-n/2} e^{-W-(s²+|y|²)/(4a)}` for compact `K ⊂ {s > 0}`. Proof: at the
eventually regular time `Tᵢ - a` the density of `νᵢ` is `(4πa)^{-n/2} e^{-fᵢ}` (the kernel
is positive), the images are disjoint and compact, the area formula gives
`νᵢ(ψᵢ_b K) = ∫_K (4πa)^{-n/2} e^{-fᵢ∘ψᵢ_b} √det(ψᵢ_b^* gᵢ)`, and the integrands converge
uniformly on `K`. -/
def CodimTwoConeChartMassStatementGen (n : ℕ) : Prop :=
  Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (Z : ℕ → CodimTwoBadRowGen.{u} E n Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (W a : ℝ), a ∈ Ioo (1 : ℝ) 2 → ∀ (L : Type) [Fintype L]
      (ψ : ∀ i, L → ConeHalfModel (codimTwoSplitDim n) → (Z i).M),
      (∀ i b, ContMDiffOn 𝓘(ℝ, ConeHalfModel (codimTwoSplitDim n)) 𝓘(ℝ, E) ∞ (ψ i b)
        {z | 0 < z.1}) →
      (∀ K : Set (ConeHalfModel (codimTwoSplitDim n)),
        IsCompact K → K ⊆ {z | 0 < z.1} → ∀ᶠ i in atTop,
          InjOn (fun w : L × ConeHalfModel (codimTwoSplitDim n) => ψ i w.1 w.2)
            (univ ×ˢ K)) →
      (∀ b : L, MapCInfConvergenceOnCompacts {z | 0 < z.1}
        (fun i z => (Z i).potential ((Z i).T - a) (ψ i b z))
        (fun z => W + (z.1 ^ 2 + ‖z.2‖ ^ 2) / (4 * a))) →
      (∀ b : L, ∀ K : Set (ConeHalfModel (codimTwoSplitDim n)), IsCompact K →
        K ⊆ {z | 0 < z.1} → ∀ p : ℕ, MapCPConvergenceOn
          (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)) p
          (fun i => coneChartMetricCoord ((Z i).S.base.metric ((Z i).T - a)) (ψ i b))
          (coneEuclideanMetricCoord (codimTwoSplitDim n))) →
      ∀ K : Set (ConeHalfModel (codimTwoSplitDim n)), IsCompact K → K ⊆ {z | 0 < z.1} →
        Tendsto (fun i => (Z i).sliceMeasure ((Z i).T - a) (⋃ b, ψ i b '' K)) atTop
          (𝓝 ((Fintype.card L : ℝ≥0∞) * codimTwoConeGaussian n W a K))

/-! ## The unit entropies are bounded -/

/-- The unit entropy of a bad row lies in `[-Y, 0]`. -/
theorem CodimTwoBadRowGen.unitEntropy_mem [NeZero (Module.finrank ℝ E)] {n : ℕ} {Y : ℝ}
    (Z : CodimTwoBadRowGen.{u} E n Y) : Z.unitEntropy ∈ Icc (-Y) 0 := by
  refine ⟨Z.entropy, ?_⟩
  set L := Z.toLimitRow
  have hε := Z.tolerance_mem
  have h1 : (1 : ℝ) ≤ Z.T - splittingStart Z.T Z.tolerance 1 := by
    simp only [splittingStart, one_pow, mul_one, sub_sub_cancel]
    exact (one_le_inv₀ hε.1).mpr hε.2.le
  exact pointedNashEntropy_nonpos Z.S L.isSolutionOn L.heatKernel L.locallySmooth le_rfl
    L.regularSlab L.window ⟨one_pos, h1⟩ Z.p

/-- Along any sequence of bad rows a subsequence of the unit entropies converges. -/
theorem CodimTwoBadRowGen.exists_unitEntropy_subseq [NeZero (Module.finrank ℝ E)] {n : ℕ}
    {Y : ℝ} (X : ℕ → CodimTwoBadRowGen.{u} E n Y) :
    ∃ W : ℝ, ∃ s : ℕ → ℕ, StrictMono s ∧
      Tendsto (fun i => (X (s i)).unitEntropy) atTop (𝓝 W) := by
  obtain ⟨W, -, s, hs, hlim⟩ :=
    tendsto_subseq_of_bounded (x := fun i => (X i).unitEntropy) (Metric.isBounded_Icc (-Y) 0)
      (fun i => (X i).unitEntropy_mem)
  exact ⟨W, s, hs, hlim⟩

/-! ## The glue -/

/-- **The cone family (lines 5889–5935) over the chart and mass children.** -/
theorem codimTwoConeFamilyGen_of_children {n : ℕ}
    (hCharts : CodimTwoConeChartsStatementGen.{u} E n)
    (hMass : CodimTwoConeChartMassStatementGen.{u} E n) :
    CodimTwoConeFamilyStatementGen.{u} E n := by
  intro hE Y X y δ htol hδ hsplit hst hss
  have hn : 2 ≤ n := by
    by_contra h
    exact (X 0).not_finrank_le_one hE (by omega)
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨φ, R, C, hRC⟩ := exists_isBadRowSlabLimit X htol
  obtain ⟨W, s, hs, hW⟩ := CodimTwoBadRowGen.exists_unitEntropy_subseq (fun i => X (φ i))
  obtain ⟨G⟩ := hCharts hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs W hW
  have hσ : StrictMono fun i => φ (s (G.subseq i)) :=
    hRC.1.comp (hs.comp G.strictMono)
  exact ⟨{
    subsequence := fun i => φ (s (G.subseq i))
    strictMono := hσ
    entropy := W
    entropy_converges := hW.comp G.strictMono.tendsto_atTop
    Link := G.Link
    fintype := G.fintype
    link_nonempty := G.link_nonempty
    chart := G.chart
    chart_smooth := G.chart_smooth
    chart_injOn := G.chart_injOn
    coordinate_converges := G.coordinate_converges
    potential_converges := G.potential_converges
    mass_converges := fun a ha K hK hKs =>
      hMass hE Y (fun i => X (φ (s (G.subseq i)))) (htol.comp hσ.tendsto_atTop) W a ha
        G.Link (fun i => G.chart i a) (fun i b => G.chart_smooth i a b)
        (G.chart_injOn a ha) (G.potential_converges a ha) (G.metric_converges a ha)
        K hK hKs
    exhausts := G.exhausts }⟩

end RicciFlow.Bamler.Structure
