/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoConeDataGoodAgeCharts

/-! # `hConeLimG` at a single age

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_eps_reg_codim_2`
(lines 5876–5976): the `𝔽`-limit and `ν^∞_t(𝒮_t) = 0` for almost every `t` (lines 5889–5895),
the choice of **one** time `t = -a₀ ∈ (-2, -1)` with `ν^∞_t(𝒮_t) = 0` (lines 5944–5949), and
`Thm_limit_from_almost_cone` (lines 5742–5776, `k = n - 1`, `Δ = 1`) with `eq_vol_link`
(lines 5841–5856) on that one slice (lines 5915–5935).

Add-only sibling route to the frozen `CodimTwoConeSliceLimitStatementGen E n` (`hConeLimG`).
`CodimTwoConeSliceGen` has one existential age, and no field needs a second age, so the age
is selected once, jointly: after the `𝔽`-limit `(φ, R, C)` pick `a₀ ∈ (1, 2)` with
`SingularNullAt R (-a₀)` (proved: `codimTwoLimitSingularNullGen`, `exists_mem_Ioo_of_ae`).
Then `ν^∞_{-a₀}(ℛ_{-a₀}) = 1`, so `ℛ_{-a₀} ≠ ∅` (`codimTwoBadRowSliceNonempty_of_singularNull`,
proved here). No every-age family, no every-age cone data, no same-chart transfer, no
worldline survival and no time window is used.

New frozen children (all at the one age `a₀`):

* `CodimTwoConeRadialChartsNullAgeStatementGen E n`: radial cone charts at a null age;
* `CodimTwoConeAgeChartsCompressionStatementGen E n`: compression of radial cone charts at one
  age to smooth cone charts with converging potentials (`CodimTwoConeAgeChartsGen`);
* `CodimTwoConeTightnessNullAgeStatementGen E n`: row tightness at a null age;
* `CodimTwoConeLinkVolumeAtAgeStatementGen E n`: `eq_vol_link` at one age.

Proved: the nonemptiness lemma and the assembly `codimTwoConeSliceLimitGen_of_singleAge`,
which also uses the proved chart mass `codimTwoConeChartMassGen` and the proved gradient bound
`codimTwoSliceGradientBoundGen`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Metric Manifold DifferentialGeometry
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

/-! ## Nonemptiness at a null age -/

/-- **`ℛ_{-a} ≠ ∅` at a null age** (lines 5944–5949): if `ν^∞_{-a}(𝒮_{-a}) = 0`, the
probability measure `ν^∞_{-a}` lives on `ℛ_{-a}`, so some regular point has time `-a`, and it
lies in an `n`-dimensional chart (`limitRowSliceManifold_nonempty_of_regular`). -/
theorem codimTwoBadRowSliceNonempty_of_singularNull [NeZero (Module.finrank ℝ E)] {n : ℕ}
    (hdim : Module.finrank ℝ E = n) (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (htol : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0))
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
        (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ)))
    (hRC : IsBadRowSlabLimit X φ R C) {a : ℝ} (ha : a ∈ Ioo (1 : ℝ) 2)
    (hnull : SingularNullAt R (-a)) :
    Nonempty (MetricFlow.SliceManifold R.flow (-a) n) := by
  have hZ := isLimitRowSlabLimit_of_isBadRowSlabLimit hRC
  have ht : -a ∈ R.times := by
    rw [hRC.2.1]
    exact mem_Iic.mpr (by linarith [ha.1])
  have h0 := hnull ht
  obtain ⟨x, hx⟩ : ∃ x, (⟨⟨-a, ht⟩, x⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart := by
    by_contra hcon
    push Not at hcon
    have huniv : {x | (⟨⟨-a, ht⟩, x⟩ : R.flow.SpaceTime) ∈ R.flow.singularPart} = univ :=
      eq_univ_of_forall fun x => hcon x
    rw [huniv, measure_univ] at h0
    exact one_ne_zero h0
  have h := limitRowSliceManifold_nonempty_of_regular htol hZ (by linarith [ha.1])
    ⟨⟨-a, ht⟩, x⟩ hx rfl
  rw [hdim] at h
  exact h

/-! ## Cone charts at one age -/

/-- **Cone charts at one age `a` along `σ`, with link `Link` and entropy limit `W`**: the
fields of `CodimTwoConeChartsGen` at the single age `a`, along the given sequence `σ`. -/
structure CodimTwoConeAgeChartsGen {n : ℕ} {Y : ℝ} (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (σ : ℕ → ℕ) (Link : Type)
    [Fintype Link] (W a : ℝ) where
  /-- The charts at age `a`. -/
  chart : ∀ i, Link → ConeHalfModel (codimTwoSplitDim n) → (X (σ i)).M
  chart_smooth : ∀ i (b : Link),
    ContMDiffOn 𝓘(ℝ, ConeHalfModel (codimTwoSplitDim n)) 𝓘(ℝ, E) ∞ (chart i b) {z | 0 < z.1}
  chart_injOn : ∀ K : Set (ConeHalfModel (codimTwoSplitDim n)),
    IsCompact K → K ⊆ {z | 0 < z.1} → ∀ᶠ i in atTop,
      InjOn (fun w : Link × ConeHalfModel (codimTwoSplitDim n) => chart i w.1 w.2) (univ ×ˢ K)
  coordinate_converges : ∀ (b : Link) (j : Fin (codimTwoSplitDim n)),
    MapCInfConvergenceOnCompacts {z | 0 < z.1}
      (fun i z => y (σ i) j ((X (σ i)).T - a) (chart i b z)) (fun z => z.2 j)
  potential_converges : ∀ b : Link,
    MapCInfConvergenceOnCompacts {z | 0 < z.1}
      (fun i z => (X (σ i)).potential ((X (σ i)).T - a) (chart i b z))
      (fun z => W + (z.1 ^ 2 + ‖z.2‖ ^ 2) / (4 * a))
  metric_converges : ∀ b : Link,
    ∀ K : Set (ConeHalfModel (codimTwoSplitDim n)), IsCompact K → K ⊆ {z | 0 < z.1} →
    ∀ p : ℕ, MapCPConvergenceOn
      (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)) p
      (fun i => coneChartMetricCoord ((X (σ i)).S.base.metric ((X (σ i)).T - a)) (chart i b))
      (coneEuclideanMetricCoord (codimTwoSplitDim n))
  exhausts : ∀ ρ : ℝ, 0 < ρ →
    ∃ K : Set (ConeHalfModel (codimTwoSplitDim n)),
      IsCompact K ∧ K ⊆ {z | 0 < z.1} ∧ ∀ᶠ i in atTop,
        (X (σ i)).coneGoodSet (y (σ i)) ((X (σ i)).T - a) ρ ⊆ ⋃ b, chart i b '' K

/-! ## The children -/

variable (E) in
/-- **Child (radial cone charts at a null age; `Thm_limit_from_almost_cone`, lines 5742–5776,
`k = n - 1`, `Δ = 1`, applied on the slice `t = -a` chosen at lines 5944–5949).** Along an
`𝔽`-limit `(φ, R, C)` of bad rows with tolerances tending to zero, strong splitting maps, and
almost staticity and selfsimilarity at `δᵢ → 0`, at an age `a ∈ (1, 2)` with
`ν^∞_{-a}(𝒮_{-a}) = 0`, along any subsequence `s`, after a further subsequence `ψ`, there are
radial cone charts at age `a` of a finite nonempty link.

Why true (route). Verbatim the proofs of `codimTwoRegularSliceTdrrmGoodAge_of_along`,
`codimTwoRegularSliceConeDataGoodAge_of_tdrrm` and `codimTwoConeRadialChartsGoodAgeGen_of_children`
(`CodimTwoConeDataGoodAge*.lean`) at the given age `a` in place of the good age: their only
age-specific input is `Nonempty (SliceManifold R.flow (-a) n)`, supplied here by
`codimTwoBadRowSliceNonempty_of_singularNull`. Inputs: the proved
`codimTwoBadRowSliceConvergenceAlong`, regular-scale compactness, the cone theorem
`splitRadialConeStructure`, and the Claim over `CodimTwoTdrrmRowSplitLargeStatementGen`
(other lane). Estimated size: about 250 lines (copy). -/
def CodimTwoConeRadialChartsNullAgeStatementGen (n : ℕ) : Prop :=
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
      IsBadRowSlabLimit X φ R C → ∀ a ∈ Ioo (1 : ℝ) 2, SingularNullAt R (-a) →
      ∀ s : ℕ → ℕ, StrictMono s →
        ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ (Link : Type) (_ : Fintype Link), Nonempty Link ∧
          Nonempty (CodimTwoConeRadialAgeChartsGen X y (fun i => φ (s (ψ i))) Link a)

variable (E) in
/-- **Child (smooth compressions at one age, lines 5915–5935; the potentials from `qᵢ`).**
Radial cone charts at one age `a ∈ (1, 2)` along a strictly increasing `σ` on which the unit
entropies converge to `W` give cone charts at age `a` along the same `σ`, with the same link:
smooth on the whole open half-space, eventually jointly injective on compact sets, with the
potentials converging to `W + (s² + |y|²)/(4a)`.

Why true (route). Pointwise in the age, the proofs of
`CodimTwoConeRadialChartsGen.potential_converges` (`CodimTwoConeLocalChartsProof.lean`:
`fᵢ = Wᵢ + (qᵢ + Σ (yʲᵢ)²)/(4a)` and `mapCPConvergenceOn_affine_sumSq`) and of
`CodimTwoConeLocalChartsGen.toChartsGen` (`CodimTwoConeCharts.lean`: `level`, `fullChart`,
`eventually_fullChart_eq`, compressions `coneCompression` onto exhausting boxes,
`mapCPConvergenceOn_congr`) at the fixed age `a`; neither proof uses a second age.
Estimated size: about 170 lines (copy). -/
def CodimTwoConeAgeChartsCompressionStatementGen (n : ℕ) : Prop :=
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (σ : ℕ → ℕ), StrictMono σ →
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    ∀ (Link : Type) [Fintype Link] (a W : ℝ), a ∈ Ioo (1 : ℝ) 2 →
    Tendsto (fun i => (X (σ i)).unitEntropy) atTop (𝓝 W) →
    CodimTwoConeRadialAgeChartsGen X y σ Link a →
    Nonempty (CodimTwoConeAgeChartsGen X y σ Link W a)

variable (E) in
/-- **Child (tightness at a null age; lines 5944–5949, `ν^∞_t(𝒮_t) = 0` at the chosen
`t = -a`).** Along an `𝔽`-limit `(φ, R, C)` of bad rows as above, at an age `a ∈ (1, 2)` with
`ν^∞_{-a}(𝒮_{-a}) = 0`, after a further subsequence the row points at time `Tᵢ - a` that are
not controlled (curvature radius `< ρ`, potential `> ρ⁻¹` or `qᵢ < ρ`) carry arbitrarily
little mass.

Why true (route). The proof of `codimTwoConeTightnessGen_of_children`
(`CodimTwoConeTightness.lean`) after its selection of the age, at the given `a`: the union
bound over `RegularPartSmallRadiusAtAgeStatement` (from `codimTwoConeTightnessGen_frontier`'s
`regularPartSmallRadiusAtAge_of_capture … limitRowSpacetimeGlueAlong …`, proved),
`codimTwoKernelTailAtAgeGen` (proved) with `kernel_lt_of_potential_gt`, and
`CodimTwoRadialNullAtAgeGen` (`codimTwoRadialNullAtAgeGen_of_sliceLimit` over
`CodimTwoRegularSliceAtAgeStatement`, other lane). Estimated size: about 90 lines (copy). -/
def CodimTwoConeTightnessNullAgeStatementGen (n : ℕ) : Prop :=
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
      IsBadRowSlabLimit X φ R C → ∀ a ∈ Ioo (1 : ℝ) 2, SingularNullAt R (-a) →
        ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ k in atTop,
          (X (φ (ψ k))).sliceMeasure ((X (φ (ψ k))).T - a)
            ((X (φ (ψ k))).coneGoodSet (y (φ (ψ k))) ((X (φ (ψ k))).T - a) ρ)ᶜ ≤
              ENNReal.ofReal η

variable (E) in
/-- **Child (`eq_vol_link` at one age, lines 5762 and 5841–5856).** Along bad rows `X ∘ σ` with
tolerances tending to zero, at an age `a ∈ (1, 2)`, if the slice measures of the chart images
`⋃_b ψᵢ_b(K)` of compact `K ⊂ {s > 0}` converge to `#L · γ_{W,a}(K)` and are tight on these
images, then `#L = 2 e^{W}`.

Why true (route). Verbatim the proof of `codimTwoConeLinkVolumeGen_of_gaussian`
(`CodimTwoConeSliceLimit.lean`) with the further subsequence the identity: late slice
measures are probability measures, `#L · γ(K) ≤ 1` and tends to `1`, and the proved Gaussian
half-space mass `codimTwoConeGaussian_halfSpace` gives `γ({s > 0}) = e^{-W}/2`.
Estimated size: about 50 lines (copy). -/
def CodimTwoConeLinkVolumeAtAgeStatementGen (n : ℕ) : Prop :=
  Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ σ : ℕ → ℕ, StrictMono σ → ∀ (W a : ℝ), a ∈ Ioo (1 : ℝ) 2 →
    ∀ (Link : Type) [Fintype Link]
      (chart : ∀ i, Link → ConeHalfModel (codimTwoSplitDim n) → (X (σ i)).M),
    (∀ K : Set (ConeHalfModel (codimTwoSplitDim n)), IsCompact K → K ⊆ {z | 0 < z.1} →
      Tendsto (fun i => (X (σ i)).sliceMeasure ((X (σ i)).T - a) (⋃ b, chart i b '' K)) atTop
        (𝓝 ((Fintype.card Link : ℝ≥0∞) * codimTwoConeGaussian n W a K))) →
    (∀ η : ℝ, 0 < η → ∃ K : Set (ConeHalfModel (codimTwoSplitDim n)),
      IsCompact K ∧ K ⊆ {z | 0 < z.1} ∧ ∀ᶠ i in atTop,
        (X (σ i)).sliceMeasure ((X (σ i)).T - a) (⋃ b, chart i b '' K)ᶜ ≤ ENNReal.ofReal η) →
    (Fintype.card Link : ℝ) = 2 * Real.exp W

/-! ## The assembly -/

/-- **`hConeLimG` at a single age (lines 5889–5895, 5915–5935, 5944–5954) over the four
single-age children.** The `𝔽`-limit and the null age `a₀` are chosen first; tightness,
the entropy limit and the radial charts at `a₀` are taken along successive subsequences; the
charts are compressed, the chart mass is the proved `codimTwoConeChartMassGen`, the gradient
bound is the proved `codimTwoSliceGradientBoundGen`. -/
theorem codimTwoConeSliceLimitGen_of_singleAge {n : ℕ}
    (hRad : CodimTwoConeRadialChartsNullAgeStatementGen.{u} E n)
    (hComp : CodimTwoConeAgeChartsCompressionStatementGen.{u} E n)
    (hTight : CodimTwoConeTightnessNullAgeStatementGen.{u} E n)
    (hVol : CodimTwoConeLinkVolumeAtAgeStatementGen.{u} E n) :
    CodimTwoConeSliceLimitStatementGen.{u} E n := by
  intro hE Y X y δ htol hδ hsplit hst hss
  have hn : 2 ≤ n := by
    by_contra h
    exact (X 0).not_finrank_le_one hE (by omega)
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  -- the `𝔽`-limit and one null age
  obtain ⟨φ, R, C, hRC⟩ := exists_isBadRowSlabLimit X htol
  obtain ⟨t, ht, hnt⟩ := exists_mem_Ioo_of_ae
    (codimTwoLimitSingularNullGen (E := E) n hE Y X htol φ R C hRC)
  have ha : -t ∈ Ioo (1 : ℝ) 2 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hnull : SingularNullAt R (-(-t)) := by
    rw [neg_neg]
    exact fun hmem => hnt hmem (by linarith [ht.2])
  set a : ℝ := -t with ha_def
  -- tightness, the entropy limit and the radial charts, along successive subsequences
  obtain ⟨ψ₁, hψ₁, htight⟩ := hTight hE Y X y δ htol hδ hsplit hst hss φ R C hRC a ha hnull
  obtain ⟨W, s₂, hs₂, hW⟩ :=
    CodimTwoBadRowGen.exists_unitEntropy_subseq (fun i => X (φ (ψ₁ i)))
  have hs : StrictMono fun i => ψ₁ (s₂ i) := hψ₁.comp hs₂
  obtain ⟨ψ₃, hψ₃, Link, hfin, hne, ⟨G⟩⟩ :=
    hRad hE Y X y δ htol hδ hsplit hst hss φ R C hRC a ha hnull _ hs
  set σ : ℕ → ℕ := fun i => φ (ψ₁ (s₂ (ψ₃ i))) with hσ_def
  have hσ : StrictMono σ := hRC.1.comp (hs.comp hψ₃)
  have hWσ : Tendsto (fun i => (X (σ i)).unitEntropy) atTop (𝓝 W) :=
    hW.comp hψ₃.tendsto_atTop
  obtain ⟨H⟩ := hComp Y X y σ hσ htol hsplit Link a W ha hWσ G
  -- the chart mass and the tightness on the chart images
  have hmass := codimTwoConeChartMassGen (E := E) n hE Y (fun i => X (σ i))
    (htol.comp hσ.tendsto_atTop) W a ha Link H.chart H.chart_smooth H.chart_injOn
    H.potential_converges H.metric_converges
  have htightσ : ∀ η : ℝ, 0 < η → ∃ K : Set (ConeHalfModel (codimTwoSplitDim n)),
      IsCompact K ∧ K ⊆ {z | 0 < z.1} ∧ ∀ᶠ i in atTop,
        (X (σ i)).sliceMeasure ((X (σ i)).T - a) (⋃ b, H.chart i b '' K)ᶜ ≤
          ENNReal.ofReal η := by
    intro η hη
    obtain ⟨ρ, hρ, hev⟩ := htight η hη
    obtain ⟨K, hK, hKs, hexh⟩ := H.exhausts ρ hρ
    refine ⟨K, hK, hKs, ?_⟩
    filter_upwards [(hs₂.comp hψ₃).tendsto_atTop.eventually hev, hexh] with i h1 h2
    exact (measure_mono (compl_subset_compl.mpr h2)).trans h1
  have hcard := hVol hE Y X htol σ hσ W a ha Link H.chart hmass htightσ
  obtain ⟨Cg, hC⟩ := codimTwoSliceGradientBoundGen (E := E) n hE Y X y htol hsplit
  exact ⟨{
    subsequence := σ
    strictMono := hσ
    entropy := W
    entropy_converges := hWσ
    age := a
    age_mem := ha
    Link := Link
    fintype := hfin
    link_nonempty := hne
    link_card := hcard
    chart := H.chart
    chart_smooth := H.chart_smooth
    chart_injOn := H.chart_injOn
    coordinate_converges := H.coordinate_converges
    potential_converges := H.potential_converges
    mass := htightσ
    gradient_bound := ⟨Cg, (hσ.tendsto_atTop.eventually hC).mono fun _ h => h a ha⟩ }⟩

end RicciFlow.Bamler.Structure
