/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoConeTightness
import RicciFlow.Bamler.Structure.RegularPartEngineRow

/-! # Smooth convergence on the regular part of a bad-row limit: the engine and its consumers

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: proof of `Prop_eps_reg_codim_2`,
lines 5887–5914 (Claim `Cl_eps_static`) and lines 5944–5949, which use the smooth
convergence of the bad rows on the regular part `ℛ` of their `𝔽`-limit
(`eq_F_convergence_codim_2`), with `ℛ* = ℛ` (`Cor_RRstar_RR`, line 5264; Paper II,
Theorems 9.31 and 9.58).

The three frozen consumer statements are closed here over the following children.

* `LimitRowSliceEngineStatement E` (**the engine**, `RegularPartEngineRow.lean`), for general
  limit rows: at every chart time `s < 0` of every regular chart `c` of the limit, the rows
  at times `Tᵢ + s` converge smoothly along `φ` to the slice `(c.Carrier, c.metric s)`
  (`SliceConvergence`), and a nonempty chart has dimension `dim E`. Its bad-row form
  `RegularPartSliceEngineStatement E n` is derived (`regularPartSliceEngine_of_limitRow`).
* `RegularChartEmptyDimStatement E n`: an *empty* regular chart at a time `s < 0` has
  dimension `n`. This is the part of the frozen `RegularChartSliceConvergenceStatement` not
  covered by the engine. An empty chart satisfies all the conditions of `RegularChart` in
  every dimension, so this child holds only vacuously (if no bad sequence exists); see the
  docstring of the child.
* `RegularScaleScalarCaptureStatement E n` (row-to-limit capture): row points at band
  times with curvature radius `≥ r₀` and kernel density `≥ δ` subconverge to a regular
  point of the limit, with convergence of the scalar curvature.
* `RegularPartSmallRadiusMassStatement E n` (single-time mass): at a time `-a < 0` with
  `ν^∞_{-a}(𝒮_{-a}) = 0`, the row mass of `{r_Rm < r₀}` at time `Tᵢ - a` is eventually
  small for small `r₀`.
* `RowSmallRadiusMassMeasurableStatement E n`: on a row, the conjugate mass of
  `{r_Rm(·, t) < r₀}` is an almost everywhere measurable function of `t ∈ [T - 1, T]`.

The closing theorems:
`regularChartSliceConvergence_of_children`, `regularPartSmallRadiusAtAge_of_children`,
`regularPartSmoothConvergence_of_children`. The band mass clause of the last one integrates
the single-time mass statement over the ages `a ∈ (θ, 2θ]` by dominated convergence.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    MeasurableSpace X.M := borel _
private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    BorelSpace X.M := ⟨rfl⟩

/-! ## The children -/

variable (E) in
/-- **The engine (smooth convergence on `ℛ_s`, `s < 0`; Paper II, Theorems 9.31 and 9.58,
with `ℛ* = ℛ` from `Cor_RRstar_RR`).** Along an `𝔽`-limit `(φ, R, C)` of bad rows with
tolerances tending to zero, for every regular chart `c` of the limit and every chart time
`s < 0`, a nonempty chart has dimension `n`, and the rows at times `Tᵢ + s` converge smoothly
along `φ` to the slice `(c.Carrier, c.metric s)`. -/
def RegularPartSliceEngineStatement (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C →
      ∀ (c : R.flow.RegularChart) (s : ℝ), s ∈ c.times → s < 0 →
        (Nonempty c.Carrier → c.dim = n) ∧
        Nonempty (SliceConvergence (fun i => (X i).toLimitRow) φ s (c.metric s))

variable (E) in
/-- **Child (dimension of an empty chart).** An empty regular chart of the limit at a time
`s < 0` has dimension `n`.

*Caution.* This child is not a statement about the geometry: an empty `Carrier` satisfies
every condition of `RegularChart` in every dimension, so it can only hold vacuously, that
is, if there is no sequence of bad rows with tolerances tending to zero (which is the content
of `Prop_eps_reg_codim_2` itself). It isolates the clause `c.dim = n` of the frozen
`RegularChartSliceConvergenceStatement` at empty charts; the consumer
`codimTwoLimitRegularFlatGen_of_limitFromStrongSplitting` only needs `c.dim = n` in the
presence of a point `z : c.Carrier`. -/
def RegularChartEmptyDimStatement (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C →
      ∀ (c : R.flow.RegularChart) (s : ℝ), s ∈ c.times → s < 0 → IsEmpty c.Carrier →
        c.dim = n

variable (E) in
/-- **Child (row-to-limit capture with scalar curvature; Paper II, Theorems 9.31 and 9.58,
`Cor_RRstar_RR`; used at line 5911).** Along an `𝔽`-limit `(φ, R, C)` of bad rows with
tolerances tending to zero, let `ψ` be a subsequence and `xⱼ` row points at band times
`tⱼ ∈ [T - 2θ, T - θ]` with curvature radius at least `r₀ > 0` and kernel density at least
`δ > 0`. Then along a further subsequence `ξ` the points converge to a point `z` at a time
`s < 0` of a regular chart `c` of the limit, and their scalar curvatures converge to that
of `c.metric s` at `z`. (The density floor and the Gaussian bounds place the points within
bounded distance of the `H_n`-centers, so they subconverge within `C`; the radius floor
makes the limit point regular, with smooth convergence nearby.) -/
def RegularScaleScalarCaptureStatement (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C → ∀ θ ∈ Ioc (0 : ℝ) (1 / 4),
      ∀ r₀ : ℝ, 0 < r₀ → ∀ δ : ℝ, 0 < δ → ∀ ψ : ℕ → ℕ, StrictMono ψ →
      ∀ (t : ℕ → ℝ) (x : ∀ j, (X (φ (ψ j))).M),
        (∀ j, t j ∈ Icc ((X (φ (ψ j))).T - 2 * θ) ((X (φ (ψ j))).T - θ)) →
        (∀ j, x j ∈ (X (φ (ψ j))).regularScaleSet r₀ δ (t j)) →
        ∃ ξ : ℕ → ℕ, StrictMono ξ ∧ ∃ (c : R.flow.RegularChart) (s : ℝ),
          s ∈ c.times ∧ s < 0 ∧ ∃ z : c.Carrier,
            Tendsto (fun j => metricScalarAt ((X (φ (ψ (ξ j)))).S.base.metric (t (ξ j)))
              (x (ξ j))) atTop (𝓝 (metricScalarAt (c.metric s) z))

variable (E) in
/-- **Child (single-time mass of the small-radius set; lines 5911 and 5946–5949, with
`Cor_RRstar_RR`).** Along an `𝔽`-limit `(φ, R, C)` of bad rows with tolerances tending to
zero, at an age `a > 0` with `ν^∞_{-a}(𝒮_{-a}) = 0`, the row points of curvature radius
below `r₀` at time `Tᵢ - a` carry little mass for small `r₀`. (By `ℛ = ℛ*` a compact
`K ⊆ ℛ_{-a}` carries almost all `ν^∞_{-a}`-mass; its preimages under the convergence maps
carry almost all row mass and have a uniform curvature-radius floor.) -/
def RegularPartSmallRadiusMassStatement (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C → ∀ a : ℝ, 0 < a → SingularNullAt R (-a) →
        ∀ η : ℝ, 0 < η → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ᶠ k in atTop,
          (X (φ k)).sliceMeasure ((X (φ k)).T - a)
            {x | curvatureRadius (X (φ k)).S x ((X (φ k)).T - a) < ENNReal.ofReal r₀} ≤
              ENNReal.ofReal η

variable (E) in
/-- **Child (measurability in time).** On a bad row, the conjugate mass of the points of
curvature radius below `r₀` at time `t` is an almost everywhere measurable function of
`t ∈ [T - 1, T]`. (The curvature radius is Borel in `(x, t)`, the kernel and the volume
forms are continuous in `t`.) -/
def RowSmallRadiusMassMeasurableStatement (n : ℕ) : Prop :=
  ∀ (Y : ℝ) (Z : CodimTwoBadRowGen.{u} E n Y) (r₀ : ℝ),
    AEMeasurable (fun t => Z.sliceMeasure t {x | curvatureRadius Z.S x t < ENNReal.ofReal r₀})
      (volume.restrict (Icc (Z.T - 1) Z.T))

/-! ## Consumer (3): slice convergence on regular charts -/

/-- **The bad-row engine is the general engine at the underlying limit rows.** -/
theorem regularPartSliceEngine_of_limitRow {n : ℕ}
    (hG : LimitRowSliceEngineStatement.{u} E) :
    RegularPartSliceEngineStatement.{u} E n := by
  intro hne hdim Y X hlim φ R C hlimit c s hs hs0
  obtain ⟨hd, hL⟩ := hG Y (fun i => (X i).toLimitRow) hlim φ R C
    (isLimitRowSlabLimit_of_isBadRowSlabLimit hlimit) c s hs hs0
  exact ⟨fun h => (hd h).trans hdim, hL⟩

/-- **`RegularChartSliceConvergenceStatement` over the general engine and the empty-chart
child.** -/
theorem regularChartSliceConvergence_of_children {n : ℕ}
    (hG : LimitRowSliceEngineStatement.{u} E)
    (hD : RegularChartEmptyDimStatement.{u} E n) :
    RegularChartSliceConvergenceStatement.{u} E n := by
  intro hne hdim Y X hlim φ R C hlimit c s hs hs0
  obtain ⟨hd, hL⟩ := regularPartSliceEngine_of_limitRow hG hdim Y X hlim φ R C hlimit c s hs hs0
  refine ⟨?_, hL⟩
  by_cases h : Nonempty c.Carrier
  · exact hd h
  · exact hD hdim Y X hlim φ R C hlimit c s hs hs0 (not_nonempty_iff.mp h)

/-! ## Consumer (2): the small-radius mass at one age -/

/-- **`RegularPartSmallRadiusAtAgeStatement` over the single-time mass child.** -/
theorem regularPartSmallRadiusAtAge_of_children {n : ℕ}
    (hM : RegularPartSmallRadiusMassStatement.{u} E n) :
    RegularPartSmallRadiusAtAgeStatement.{u} E n := by
  intro hne hdim Y X hlim φ R C hlimit a ha hnull η hη
  exact hM hdim Y X hlim φ R C hlimit a (by linarith [ha.1]) hnull η hη

/-! ## Consumer (1): the band statements -/

/-- The scalar clause of `RegularPartSmoothConvergenceStatement` from the capture child. -/
theorem regularScale_scalar_le_of_capture [NeZero (Module.finrank ℝ E)] {n : ℕ}
    (hcap : RegularScaleScalarCaptureStatement.{u} E n) (hdim : Module.finrank ℝ E = n)
    {Y : ℝ} {X : ℕ → CodimTwoBadRowGen.{u} E n Y}
    (hlim : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0)) {φ : ℕ → ℕ}
    {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u}
      (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
        (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))}
    (hlimit : IsBadRowSlabLimit X φ R C) {θ : ℝ} (hθ : θ ∈ Ioc (0 : ℝ) (1 / 4))
    (hflat : RegularScalarZeroBelowTop R) {r₀ : ℝ} (hr₀ : 0 < r₀) {δ : ℝ} (hδ : 0 < δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ t ∈ Icc ((X (φ k)).T - 2 * θ) ((X (φ k)).T - θ),
      ∀ x ∈ (X (φ k)).regularScaleSet r₀ δ t,
        |metricScalarAt ((X (φ k)).S.base.metric t) x| ≤ ε := by
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  obtain ⟨ψ, hψ, hP⟩ := Filter.extraction_of_frequently_atTop hcon
  simp only [not_forall, not_le] at hP
  choose t ht x hx hR using hP
  obtain ⟨ξ, -, c, s, hs, hs0, z, hT⟩ :=
    hcap hdim Y X hlim φ R C hlimit θ hθ r₀ hr₀ δ hδ ψ hψ t x ht hx
  rw [hflat c s hs hs0 z] at hT
  have habs := hT.abs
  rw [abs_zero] at habs
  obtain ⟨j, hj⟩ := (habs.eventually (gt_mem_nhds hε)).exists
  exact (hR (ξ j)).not_gt hj

/-- The mass clause of `RegularPartSmoothConvergenceStatement` from the single-time mass
child and the measurability child. -/
theorem smallRadius_band_mass_of_children [NeZero (Module.finrank ℝ E)] {n : ℕ}
    (hM : RegularPartSmallRadiusMassStatement.{u} E n)
    (hMeas : RowSmallRadiusMassMeasurableStatement.{u} E n) (hdim : Module.finrank ℝ E = n)
    {Y : ℝ} {X : ℕ → CodimTwoBadRowGen.{u} E n Y}
    (hlim : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0)) {φ : ℕ → ℕ}
    {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u}
      (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
        (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))}
    (hlimit : IsBadRowSlabLimit X φ R C) {θ : ℝ} (hθ : θ ∈ Ioc (0 : ℝ) (1 / 4))
    (hnull : SingularNullAeBelowTop R) {η : ℝ} (hη : 0 < η) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ᶠ k in atTop, ∃ b : ℝ → ℝ,
        (∀ t ∈ Icc ((X (φ k)).T - 2 * θ) ((X (φ k)).T - θ),
          (conjugateKernelMeasure (X (φ k)).S.base.metric (X (φ k)).K (X (φ k)).T
            (X (φ k)).p t).real
            {x | curvatureRadius (X (φ k)).S x t < ENNReal.ofReal r₀} ≤ b t) ∧
        IntegrableOn b (Icc ((X (φ k)).T - 2 * θ) ((X (φ k)).T - θ)) ∧
        (∫ t in ((X (φ k)).T - 2 * θ)..((X (φ k)).T - θ), b t) ≤ η := by
  have hθ0 : 0 < θ := hθ.1
  have hθ1 : θ ≤ 1 / 4 := hθ.2
  -- every row conjugate measure at times in `[T - 1, T]` is a probability
  have hle1' (k : ℕ) (t : ℝ) (ht : t ∈ Icc ((X (φ k)).T - 1) (X (φ k)).T)
      (S : Set (X (φ k)).M) : (X (φ k)).sliceMeasure t S ≤ 1 := by
    have hst := (X (φ k)).start_le_sub_one
    have : IsProbabilityMeasure ((X (φ k)).sliceMeasure t) :=
      (X (φ k)).heatKernel.isProbabilityMeasure_conjugate (by linarith [ht.1]) ht.2 le_rfl
        (X (φ k)).p
    exact prob_le_one
  let rr : ℕ → ℝ := fun M => 1 / ((M : ℝ) + 1)
  have hrr (M : ℕ) : 0 < rr M := by positivity
  -- the small-radius mass at age `a` of the row `X (φ k)`, radius `rr M`
  let f : ℕ → ℕ → ℝ → ℝ≥0∞ := fun M k a =>
    (X (φ k)).sliceMeasure ((X (φ k)).T - a)
      {x | curvatureRadius (X (φ k)).S x ((X (φ k)).T - a) < ENNReal.ofReal (rr M)}
  have hle1 (M k : ℕ) (a : ℝ) (ha : a ∈ Ioc θ (2 * θ)) : f M k a ≤ 1 :=
    hle1' k _ ⟨by linarith [ha.2], by linarith [ha.1]⟩ _
  have hmeasA (M k : ℕ) :
      AEMeasurable (f M k) (volume.restrict (Ioc θ (2 * θ))) := by
    have h := hMeas Y (X (φ k)) (rr M)
    have hmp := ((volume : Measure ℝ).measurePreserving_sub_left (X (φ k)).T).restrict_preimage
      (measurableSet_Icc (a := (X (φ k)).T - 1) (b := (X (φ k)).T))
    have h2 := h.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
    refine AEMeasurable.mono_set ?_ h2
    intro a ha
    simp only [mem_preimage, mem_Icc]
    constructor <;> linarith [ha.1, ha.2]
  -- the tail supremum
  let G : ℕ → ℝ → ℝ≥0∞ := fun M a => ⨆ j : ℕ, f M (M + j) a
  have hGmeas (M : ℕ) : AEMeasurable (G M) (volume.restrict (Ioc θ (2 * θ))) :=
    AEMeasurable.iSup fun j => hmeasA M (M + j)
  have hGle (M : ℕ) : ∀ᵐ a ∂(volume.restrict (Ioc θ (2 * θ))), G M a ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    exact iSup_le fun j => hle1 M (M + j) a ha
  -- the singular part is null at almost every age
  have hnull' : ∀ᵐ a ∂(volume : Measure ℝ), 0 < a → SingularNullAt R (-a) := by
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae
      hnull
    filter_upwards [h] with a ha ha0
    exact fun hs => ha hs (by linarith)
  have hlimG : ∀ᵐ a ∂(volume.restrict (Ioc θ (2 * θ))),
      Tendsto (fun M => G M a) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_of_ae hnull', ae_restrict_mem measurableSet_Ioc] with a ha hmem
    have ha0 : 0 < a := by linarith [hmem.1]
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨r, -, hrpos, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
    have hr : 0 < r := ENNReal.ofReal_pos.mp hrpos
    obtain ⟨r₀, hr₀, hev⟩ := hM hdim Y X hlim φ R C hlimit a ha0 (ha ha0) r hr
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hev
    obtain ⟨M₁, hM₁⟩ := exists_nat_one_div_lt hr₀
    filter_upwards [eventually_ge_atTop (max k₀ M₁)] with M hM
    have hkM : k₀ ≤ M := (le_max_left k₀ M₁).trans hM
    have hMM : (M₁ : ℝ) ≤ M := by exact_mod_cast (le_max_right k₀ M₁).trans hM
    refine iSup_le fun j => le_trans ?_ hrε.le
    refine le_trans (measure_mono ?_) (hk₀ (M + j) (by omega))
    intro x hx
    simp only [mem_ofPred_eq] at hx ⊢
    refine hx.trans_le (ENNReal.ofReal_le_ofReal ?_)
    calc rr M = 1 / ((M : ℝ) + 1) := rfl
      _ ≤ 1 / ((M₁ : ℝ) + 1) := by gcongr
      _ ≤ r₀ := hM₁.le
  -- dominated convergence
  have hint : Tendsto (fun M => ∫⁻ a, G M a ∂(volume.restrict (Ioc θ (2 * θ)))) atTop
      (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence' (fun _ => (1 : ℝ≥0∞)) hGmeas hGle
      (by simp [Real.volume_Ioc]) hlimG
    simpa using h
  obtain ⟨M, hMle⟩ := (hint.eventually (ge_mem_nhds (ENNReal.ofReal_pos.mpr hη))).exists
  refine ⟨rr M, hrr M, ?_⟩
  filter_upwards [eventually_ge_atTop M] with k hk
  have hfG : ∀ a, f M k a ≤ G M a := fun a =>
    le_iSup_of_le (k - M) (by rw [Nat.add_sub_cancel' hk])
  have hlk : ∫⁻ a, f M k a ∂(volume.restrict (Ioc θ (2 * θ))) ≤ ENNReal.ofReal η :=
    (lintegral_mono hfG).trans hMle
  refine ⟨fun t => ((X (φ k)).sliceMeasure t
    {x | curvatureRadius (X (φ k)).S x t < ENNReal.ofReal (rr M)}).toReal, ?_, ?_, ?_⟩
  · intro t _
    exact le_rfl
  · have h := hMeas Y (X (φ k)) (rr M)
    have hb := AEMeasurable.mono_set
      (Icc_subset_Icc (by linarith : (X (φ k)).T - 1 ≤ (X (φ k)).T - 2 * θ)
        (by linarith : (X (φ k)).T - θ ≤ (X (φ k)).T)) h
    refine integrable_toReal_of_lintegral_ne_top hb ?_
    refine ne_top_of_le_ne_top (b := ∫⁻ _ in Icc ((X (φ k)).T - 2 * θ) ((X (φ k)).T - θ),
      (1 : ℝ≥0∞)) (by simp [Real.volume_Icc]) ?_
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hle1' k t ⟨by linarith [ht.1], by linarith [ht.2]⟩ _
  · rw [← intervalIntegral.integral_comp_sub_left, intervalIntegral.integral_of_le (by linarith)]
    change ∫ a, (f M k a).toReal ∂(volume.restrict (Ioc θ (2 * θ))) ≤ η
    rw [integral_toReal (hmeasA M k)]
    · exact ENNReal.toReal_le_of_le_ofReal hη.le hlk
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
      exact (hle1 M k a ha).trans_lt ENNReal.one_lt_top

/-- **`RegularPartSmoothConvergenceStatement` over the capture, mass and measurability
children.** -/
theorem regularPartSmoothConvergence_of_children {n : ℕ}
    (hcap : RegularScaleScalarCaptureStatement.{u} E n)
    (hM : RegularPartSmallRadiusMassStatement.{u} E n)
    (hMeas : RowSmallRadiusMassMeasurableStatement.{u} E n) :
    RegularPartSmoothConvergenceStatement.{u} E n := by
  intro hne hdim Y X hlim φ R C hlimit θ hθ
  exact ⟨fun hflat r₀ hr₀ δ hδ ε hε =>
      regularScale_scalar_le_of_capture hcap hdim hlim hlimit hθ hflat hr₀ hδ hε,
    fun hnull η hη => smallRadius_band_mass_of_children hM hMeas hdim hlim hlimit hθ hnull hη⟩

end RicciFlow.Bamler.Structure
