/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceRadiusTailChildrenProof
import RicciFlow.Bamler.Structure.RowSliceRadialDefectsAveragedProof
import RicciFlow.Bamler.Entropy.NashDoubling
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity

/-! # The two Claim-tail children at level two, over row sub-children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Claim in `Thm_limit_from_almost_cone`
(lines 5800–5838), case `k = n - Δ = 2`.

* `RowSliceClaimGoodSetLevelTwoStatement` is proved over four children: the transport tail
  (`Lem_nu_Pstar_bound` as used at line 5815), the Nash floor at scale one on the transport ball
  (`Prop_NN_almost_constant_selfsimilar`, line 5816), and the two Markov tails of the
  scale-normalized staticity at the re-pointed slice points (Ricci energy, scalar mean). The
  passage from scale one to scale `r ≤ 1` is the proved Nash monotonicity
  `pointedNashEntropy_antitoneOn_scale`; the time domain and the scalar lower bound are proved
  from the pole's staticity (`SplitStaticRows.eventually_window`).
* `RowSliceClaimRadialMassLevelTwoStatement` is proved over one child, the mean drift of `q`
  along the conjugate kernels of the slice points (`eq_intint_bigger_la2`, line 5814, via the
  reproduction formula and `□q ≈ -4`). The window integrability is proved from the weak
  continuity of the conjugate kernel measures strictly before the slice time.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Transport
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The children of the good set -/

/-- **The transport tail** (Bamler III, `RF-30-arxiv-2.tex`, line 5815, the use of
`Lem_nu_Pstar_bound`, lines 4668–4672). Along `(2, δᵢ, 1)`-split, static and selfsimilar rows
with `δᵢ → 0`, for every `η > 0` there is `A'` such that the slices of age in `[1, 2]`
eventually give mass at most `η` to the points outside `P*(pole; A')`.

Why it is true. The `W₁`-distance between `ν_{x,tᵢ;s}` and `ν_{pole;s}` is nondecreasing in
`s` (Bamler I, Lemma 2.7), so at `s = T - A'²` it is at most `∫ d_{tᵢ}(x, z) dν_{pole;tᵢ}(z)`,
whose `ν_{pole;tᵢ}`-mean is `≤ √(Var) ≤ √(2 H_n)`; Markov gives mass `≤ √(2 H_n) / A'`.
The ball's time conditions hold for `A' ≥ 2` once `kernelStart ≤ T - A'²` (`δᵢ → 0`). -/
def RowSliceClaimTransportTailLevelTwoStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (hrows : SplitStaticRows 2 A X δ y),
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ (t : ℕ → ℝ) (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2),
  ∀ η : ℝ, 0 < η → ∃ A' : ℝ, ∀ᶠ i in atTop,
    conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint (t i)
      {x | hrows.slabSlicePoint hage i x ∉ transportBall (X i).data.S.base.metric
            (X i).kernel (X i).isKernel (hrows.slabPole i) A'} ≤
      ENNReal.ofReal η

/-- **The Nash floor at scale one on the transport ball** (Bamler III, `RF-30-arxiv-2.tex`,
line 5816, almost selfsimilarity with `Prop_NN_almost_constant_selfsimilar`, lines 2337–2345).
Along the rows, for every `A'` there is `Y` such that eventually every slice point `x` with
`(x, tᵢ) ∈ P*(pole; A')` has `N_{x,tᵢ}(1) ≥ -Y`.

Why it is true. `N_pole(τ) ≥ N_pole(1) - 1 ≥ -A - 1` for `τ ∈ [1, A'² + 3]` once `δᵢ` is small
(almost selfsimilarity keeps `N_pole` almost constant on `[δᵢ, δᵢ⁻¹]`). With `R ≥ -δᵢ` on the
band, the entropy comparison across the `W₁`-distance at time `T - A'²` (Bamler I,
Corollary 5.11) gives `N_{x,tᵢ}(tᵢ - T + A'² + 1) ≥ -A - 1 - C(A')`, and Nash monotonicity in
the scale gives the same bound for `N_{x,tᵢ}(1)`. -/
def RowSliceClaimNashFloorLevelTwoStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (hrows : SplitStaticRows 2 A X δ y),
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ (t : ℕ → ℝ) (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2),
  ∀ A' : ℝ, ∃ Y : ℝ, ∀ᶠ i in atTop, ∀ x : (X i).data.M,
    hrows.slabSlicePoint hage i x ∈ transportBall (X i).data.S.base.metric
        (X i).kernel (X i).isKernel (hrows.slabPole i) A' →
      -Y ≤ pointedNashEntropy (X i).data.S.base.metric (X i).kernel (t i - 1) (t i) x

/-- **The Ricci-energy tail of the re-pointed staticity** (Bamler III, `RF-30-arxiv-2.tex`,
line 5817, the propagation of staticity used for alternative (ii) of `Aspt_working_ass`).
For `ε ∈ (0, 1)` and `r ∈ (0, 1]`, the slices eventually give mass at most `η` to the points
whose scale-`r` Ricci energy exceeds `ε`.

Why it is true. By the reproduction formula and Tonelli, the `ν_{pole;tᵢ}`-mean of the
energy at `x` is `r² ∫_{band} ∫ |Ric|² dν_{pole;s} ds`; the band
`[tᵢ - ε⁻¹r², tᵢ - εr²]` lies in the pole's band `[T - δᵢ⁻¹, T - δᵢ]` eventually, so the mean is
`≤ r² δᵢ ≤ δᵢ`, and Markov gives mass `≤ δᵢ / ε → 0`. -/
def RowSliceClaimRicciEnergyTailLevelTwoStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ), SplitStaticRows 2 A X δ y →
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioc (0 : ℝ) 1, ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
    conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint (t i)
      {x | ¬ staticRicciEnergy (X i).data.S.base.metric (X i).kernel (t i) ε r x ≤
          ENNReal.ofReal ε} ≤
      ENNReal.ofReal η

/-- **The scalar-mean tail of the re-pointed staticity** (Bamler III, `RF-30-arxiv-2.tex`,
line 5817, as for the Ricci-energy tail). For `ε ∈ (0, 1)` and `r ∈ (0, 1]`, the slices
eventually give mass at most `η` to the points `x` with `r² ∫ R dν_{x,tᵢ;s} > ε` at some `s` in
the band `[tᵢ - ε⁻¹r², tᵢ - εr²]`.

Why it is true. `s ↦ ∫ R dν_{x,tᵢ;s}` is nondecreasing (`□R = 2|Ric|² ≥ 0`), so the worst time
is `s = tᵢ - εr²`. There the function `x ↦ ∫ R dν_{x,tᵢ;s} + δᵢ` is nonnegative (`R ≥ -δᵢ` on the
pole's band) with `ν_{pole;tᵢ}`-mean `∫ R dν_{pole;s} + δᵢ ≤ 2δᵢ` (reproduction formula), so
Markov gives mass `≤ 2δᵢ r² / ε → 0`. -/
def RowSliceClaimScalarMeanTailLevelTwoStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ), SplitStaticRows 2 A X δ y →
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioc (0 : ℝ) 1, ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
    conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint (t i)
      {x | ¬ ∀ s ∈ Icc (splittingStart (t i) ε r) (splittingEnd (t i) ε r),
          r ^ 2 * (∫ z, metricScalarAt ((X i).data.S.base.metric s) z
            ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (t i) x s) ≤ ε} ≤
      ENNReal.ofReal η

/-! ## Proved row facts -/

section Rows
variable {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
  {y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ}

/-- The kernel slab of a row reaches one unit before every slice of age in `[1, 2]`. -/
theorem SplitStaticRows.kernelStart_le_slice_sub_one (hrows : SplitStaticRows 2 A X δ y)
    {t : ℕ → ℝ} (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) (i : ℕ) :
    (X i).kernelStart ≤ t i - 1 := by
  have hδ := hrows.tolerance_pos i
  have h4 : (4 : ℝ) ≤ (δ i)⁻¹ := by
    have := one_div_le_one_div_of_le hδ (hrows.tolerance_le i)
    simpa using this
  have hks := hrows.kernel_start i
  simp only [splittingStart, one_pow, mul_one] at hks
  linarith [(hage i).2]

/-- **Scale monotonicity at the slice points** (Bamler I, Proposition 5.2, through
`pointedNashEntropy_antitoneOn_scale`): `N_{x,tᵢ}(1) ≤ N_{x,tᵢ}(r²)` for `r ∈ (0, 1]`. -/
theorem SplitStaticRows.slice_nash_one_le (hdim : Module.finrank ℝ E = 4)
    (hrows : SplitStaticRows 2 A X δ y)
    {t : ℕ → ℝ} (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) (i : ℕ) (x : (X i).data.M)
    {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    pointedNashEntropy (X i).data.S.base.metric (X i).kernel (t i - 1) (t i) x ≤
      pointedNashEntropy (X i).data.S.base.metric (X i).kernel (t i - r ^ 2) (t i) x := by
  have hn : 0 < Module.finrank ℝ E := by omega
  have hks := hrows.kernelStart_le_slice_sub_one hage i
  have htb : t i ≤ (X i).time := by linarith [(hage i).1]
  have hm := pointedNashEntropy_antitoneOn_scale (X i).data.S (X i).data.isSolution
    (X i).isKernel (hrows.locallySmooth i) htb
    (fun s hs => hrows.regular i ⟨hs.1.le, hs.2.le.trans htb⟩)
    (fun s hs => (X i).domain.regular_subset (hrows.regular i ⟨hs.1, hs.2.trans htb⟩)) hn x
  have hr2 : 0 < r ^ 2 := by have := hr.1; positivity
  have hr21 : r ^ 2 ≤ 1 := pow_le_one₀ hr.1.le hr.2
  have h1 : r ^ 2 ∈ Ioc (0 : ℝ) (t i - (X i).kernelStart) := ⟨hr2, by linarith⟩
  have h2 : (1 : ℝ) ∈ Ioc (0 : ℝ) (t i - (X i).kernelStart) := ⟨one_pos, by linarith⟩
  have h := hm h1 h2 hr21
  simpa only [SolutionOn.family] using h

/-- **The proved frame of the re-pointed staticity.** Eventually the time domain of the
scale-`r` band at every slice point lies in the flow, and the scalar lower bound holds there,
both from the pole's staticity at scale one with `δᵢ → 0`. -/
theorem SplitStaticRows.eventually_claim_static_frame (hrows : SplitStaticRows 2 A X δ y)
    {t : ℕ → ℝ} (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) {ε r : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : r ∈ Ioc (0 : ℝ) 1) :
    ∀ᶠ i in atTop, Icc (splittingStart (t i) ε r) (t i) ⊆ (X i).domain.carrier ∧
      ∀ s ∈ Icc (splittingStart (t i) ε r) (splittingEnd (t i) ε r), ∀ x : (X i).data.M,
        -ε * r⁻¹ ^ 2 ≤ metricScalarAt ((X i).data.S.base.metric s) x := by
  have hc : 0 < (2 + ε⁻¹)⁻¹ := by have := hε.1; positivity
  have hev : ∀ᶠ n in atTop, δ n < (2 + ε⁻¹)⁻¹ :=
    hrows.tolerance_tendsto.eventually (gt_mem_nhds hc)
  filter_upwards [hrows.eventually_window hage (φ := id) tendsto_id hε.1 r, hev]
    with i hwin hi
  refine ⟨hwin.2, fun s hs x => ?_⟩
  have hδ := hrows.tolerance_pos i
  have hinv : 2 + ε⁻¹ < (δ i)⁻¹ := by
    have h := (inv_lt_inv₀ hc hδ).mpr hi
    rwa [inv_inv] at h
  have hεinv : 0 < ε⁻¹ := inv_pos.mpr hε.1
  have hδε : δ i ≤ ε := by
    exact (inv_le_inv₀ hε.1 hδ).mp (by linarith : ε⁻¹ ≤ (δ i)⁻¹)
  have hr2 : r ^ 2 ≤ 1 := pow_le_one₀ hr.1.le hr.2
  have hr2pos : 0 < r ^ 2 := by have := hr.1; positivity
  have hstart : (δ i)⁻¹ ≥ 2 + ε⁻¹ * r ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hr2 hεinv.le]
  have hband : s ∈ Icc (splittingStart (X i).time (δ i) 1) (splittingEnd (X i).time (δ i) 1) := by
    have ha := hage i
    have h4 := hrows.tolerance_le i
    simp only [splittingStart, splittingEnd, one_pow, mul_one] at hs ⊢
    constructor
    · linarith [hs.1, ha.1, ha.2]
    · nlinarith [hs.2, ha.1, ha.2, mul_pos hε.1 hr2pos]
  have hlow := (hrows.static i).scalar_lower s hband x
  have hrinv : 1 ≤ r⁻¹ ^ 2 := one_le_pow₀ ((one_le_inv₀ hr.1).mpr hr.2)
  simp only [inv_one, one_pow, mul_one] at hlow
  nlinarith [mul_le_mul_of_nonneg_left hrinv hε.1.le]

end Rows

/-! ## The good set -/

/-- **The good set over its four children.** Off the transport tail and the two staticity
tails, a slice point lies in `P*(pole; A')`, has `N(r²) ≥ N(1) ≥ -Y`, and is
scale-normalized `(ε, r)`-static (frame proved, energy and scalar mean off the tails). -/
theorem rowSliceClaimGoodSetLevelTwo_of_children
    (htr : RowSliceClaimTransportTailLevelTwoStatement.{u} E)
    (hnash : RowSliceClaimNashFloorLevelTwoStatement.{u} E)
    (hric : RowSliceClaimRicciEnergyTailLevelTwoStatement.{u} E)
    (hsc : RowSliceClaimScalarMeanTailLevelTwoStatement.{u} E) :
    RowSliceClaimGoodSetLevelTwoStatement.{u} E := by
  intro hdim A X δ y hrows htime hself t hage η hη
  have hη3 : 0 < η / 3 := by positivity
  obtain ⟨A', hA'⟩ := htr hdim A X δ y hrows htime hself t hage (η / 3) hη3
  obtain ⟨Y, hY⟩ := hnash hdim A X δ y hrows htime hself t hage A'
  refine ⟨A', Y, fun ε hε r hr => ?_⟩
  filter_upwards [hA', hY, hric hdim A X δ y hrows htime hself t hage ε hε r hr (η / 3) hη3,
    hsc hdim A X δ y hrows htime hself t hage ε hε r hr (η / 3) hη3,
    hrows.eventually_claim_static_frame hage hε hr] with i h1 h2 h3 h4 h5
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
    ((add_le_add ((measure_union_le _ _).trans (add_le_add h1 h3)) h4).trans_eq ?_))
  rotate_left
  · rw [← ENNReal.ofReal_add hη3.le hη3.le, ← ENNReal.ofReal_add (by positivity) hη3.le]
    congr 1
    ring
  intro x hx
  by_contra hnot
  simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hnot
  obtain ⟨⟨hT, hE⟩, hS⟩ := hnot
  apply hx
  refine ⟨hT, (h2 x hT).trans (hrows.slice_nash_one_le hdim hage i x hr), ?_⟩
  exact ⟨hε.1, hε.2, hr.1, h5.1, hE, hS, h5.2⟩

/-! ## The radial mass -/

/-- **The mean drift of `q` along the slice kernels** (Bamler III, `RF-30-arxiv-2.tex`,
`eq_intint_bigger_la2`, line 5814, with the reproduction formula and the almost radial
identities of `Prop_construction_almost_radial`, lines 4010–4032, `eq_q_infty_idenitities`,
line 5751). For `s > 0`, `η > 0` and `τ' ∈ (0, 1/32]`, the slices of age in `[1, 2]` eventually
give mass at most `η` to the points `x` with `∫ q_σ dν_{x,tᵢ;σ} < q_{tᵢ}(x) - s/2` for some `σ`
in the window `[tᵢ - 2τ', tᵢ - τ']`.

Why it is true. `d/dσ ∫ q_σ dν_{x,tᵢ;σ} = ∫ □q dν_{x,tᵢ;σ}`, so for `σ` in the window
`∫ q_σ dν_{x,tᵢ;σ} ≥ q(x) - ∫_{tᵢ-2τ'}^{tᵢ} ∫ |□q + 4| dν_{x,tᵢ;σ'} dσ'` (`□q ≈ -2(n-k) = -4`).
The `ν_{pole;tᵢ}`-mean of the error is `∫_{tᵢ-2τ'}^{tᵢ} ∫ |□q + 4| dν_{pole;σ'} dσ'`
(reproduction formula), which tends to zero by the time-integrated clauses `Dq` and `Hq` (with
the Gram error of the splitting) of `almostRadial_homogeneous_estimates` over the band
`⊇ [T - 3, T - 1]`; Markov gives mass `≤ (2/s) · mean → 0`. -/
def RowSliceClaimMeanDriftLevelTwoStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ), SplitStaticRows 2 A X δ y →
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ s : ℝ, 0 < s → ∀ η : ℝ, 0 < η → ∀ τ' ∈ Ioc (0 : ℝ) (1 / 32), ∀ᶠ i in atTop,
    conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint (t i)
      {x | ∃ σ ∈ Icc (t i - 2 * τ') (t i - τ'),
        ∫ z, almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
            (X i).data.basepoint (y i) σ z
          ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (t i) x σ <
        almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
            (X i).data.basepoint (y i) (t i) x - s / 2} ≤
      ENNReal.ofReal η

/-- The integral of a real function is at most that of its positive part. -/
theorem integral_le_integral_max_zero {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → ℝ) : ∫ x, f x ∂μ ≤ ∫ x, max (f x) 0 ∂μ := by
  by_cases hf : Integrable f μ
  · exact integral_mono hf hf.pos_part fun x => le_max_left _ _
  · rw [integral_undef hf]
    exact integral_nonneg fun x => le_max_right _ _

/-- **Window integrability.** For `τ' ∈ (0, 1/32]` the averaged positive part
`σ ↦ ∫ q_σ⁺ dν_{x,tᵢ;σ}` is interval integrable on `[tᵢ - 2τ', tᵢ - τ']`: the window lies in
the splitting band strictly before `tᵢ`, `q` is smooth there and the conjugate kernel measures
are weakly continuous in `σ < tᵢ`. -/
theorem SplitStaticRows.window_intervalIntegrable {A : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
    {y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ} (hrows : SplitStaticRows 2 A X δ y)
    {t : ℕ → ℝ} (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) {τ' : ℝ}
    (hτ' : τ' ∈ Ioc (0 : ℝ) (1 / 32)) (i : ℕ) (x : (X i).data.M) :
    IntervalIntegrable (fun σ => ∫ z, max (almostRadialPotential (X i).data.S.base.metric
        (X i).kernel (X i).time 1 (X i).data.basepoint (y i) σ z) 0
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (t i) x σ)
      volume (t i - 2 * τ') (t i - τ') := by
  have hδ := hrows.tolerance_pos i
  have h4 : (4 : ℝ) ≤ (δ i)⁻¹ := by
    have := one_div_le_one_div_of_le hδ (hrows.tolerance_le i)
    simpa using this
  have hδ4 := hrows.tolerance_le i
  have hks := hrows.kernel_start i
  have ha := hage i
  have hsplit : Icc (t i - 2 * τ') (t i - τ') ⊆
      Icc (splittingStart (X i).time (δ i) 1) (splittingEnd (X i).time (δ i) 1) := by
    intro σ hσ
    simp only [splittingStart, splittingEnd, one_pow, mul_one]
    exact ⟨by linarith [hσ.1, hτ'.2, ha.1, ha.2], by linarith [hσ.2, hτ'.1, ha.1, ha.2]⟩
  have hkern : Icc (t i - 2 * τ') (t i - τ') ⊆ Ico (X i).kernelStart (X i).time := by
    intro σ hσ
    exact ⟨hks.trans (hsplit hσ).1, by linarith [hσ.2, hτ'.1, ha.1, ha.2]⟩
  have hq := almostRadialPotential_contMDiffOn (X i).isKernel le_rfl hkern
    (fun j => ((hrows.split i).smooth j).mono (prod_mono hsplit subset_rfl)) 1
    (X i).data.basepoint
  have hf : ContinuousOn (Function.uncurry fun σ z => max (almostRadialPotential
      (X i).data.S.base.metric (X i).kernel (X i).time 1 (X i).data.basepoint (y i) σ z) 0)
      (Icc (t i - 2 * τ') (t i - τ') ×ˢ univ) :=
    (ContinuousOn.sup (ContMDiffOn.continuousOn hq) continuousOn_const).congr fun _ _ => rfl
  have hJ : Icc (t i - 2 * τ') (t i - τ') ⊆ Icc (X i).kernelStart (t i) := fun σ hσ =>
    ⟨(hkern hσ).1, by linarith [hσ.2, hτ'.1]⟩
  have hc := (X i).isKernel.continuousOn_conjugate_moving_integral (hrows.locallySmooth i)
    (hrows.kernelStart_lt_slice hage i) (by linarith [ha.1]) x hJ _ hf
  exact hc.intervalIntegrable_of_Icc (by linarith [hτ'.1])

/-- **The radial mass over the mean drift.** With `ℓ = min (1/2) (s/2)`, `ℓ² ≤ s/2` and
`τ' = ℓ²/32`; off the drift tail, a point with `q > s` has `∫ q₊ dν_{x,tᵢ;σ} ≥ ∫ q dν_{x,tᵢ;σ}
≥ q(x) - s/2 > s/2` on the whole window, so the window average is `≥ s/2 ≥ ℓ²`. -/
theorem rowSliceClaimRadialMassLevelTwo_of_drift
    (hdrift : RowSliceClaimMeanDriftLevelTwoStatement.{u} E) :
    RowSliceClaimRadialMassLevelTwoStatement.{u} E := by
  intro hdim A X δ y hrows htime hself t hage η hη s hs
  set ℓ : ℝ := min (1 / 2) (s / 2) with hℓdef
  have hℓ0 : 0 < ℓ := lt_min (by norm_num) (by positivity)
  have hℓ1 : ℓ ≤ 1 / 2 := min_le_left _ _
  have hℓs : ℓ ≤ s / 2 := min_le_right _ _
  have hℓ2 : ℓ ^ 2 ≤ s / 2 := by nlinarith
  have hτ' : ℓ ^ 2 / 32 ∈ Ioc (0 : ℝ) (1 / 32) :=
    ⟨by positivity, by nlinarith⟩
  refine ⟨ℓ, ⟨hℓ0, by linarith⟩, ?_⟩
  filter_upwards [hdrift hdim A X δ y hrows htime hself t hage s hs η hη (ℓ ^ 2 / 32) hτ']
    with i hi
  refine le_trans (measure_mono ?_) hi
  intro x hx
  obtain ⟨hq, havg⟩ := hx
  by_contra hnot
  simp only [mem_ofPred_eq, not_exists, not_and, not_lt] at hnot
  refine (not_le.mpr havg) ?_
  set τ' : ℝ := ℓ ^ 2 / 32 with hτ'def
  have hlow : ∀ σ ∈ Icc (t i - 2 * τ') (t i - τ'), s / 2 ≤
      ∫ z, max (almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
        (X i).data.basepoint (y i) σ z) 0
        ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (t i) x σ := by
    intro σ hσ
    have h := hnot σ hσ
    have h' := integral_le_integral_max_zero
      (conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (t i) x σ)
      (almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
        (X i).data.basepoint (y i) σ)
    linarith
  have hab : t i - 2 * τ' ≤ t i - τ' := by linarith [hτ'.1]
  have hmono := intervalIntegral.integral_mono_on hab intervalIntegrable_const
    (hrows.window_intervalIntegrable hage hτ' i x) hlow
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hlen : t i - τ' - (t i - 2 * τ') = τ' := by ring
  rw [hlen] at hmono
  have hτpos : 0 < τ' := hτ'.1
  rw [le_inv_mul_iff₀ hτpos]
  nlinarith

/-! ## Both targets over their children -/

/-- **The Claim tail over the five row children.** -/
theorem rowSliceRadiusClaimTailLevelTwo_of_claimKids
    (htr : RowSliceClaimTransportTailLevelTwoStatement.{u} E)
    (hnash : RowSliceClaimNashFloorLevelTwoStatement.{u} E)
    (hric : RowSliceClaimRicciEnergyTailLevelTwoStatement.{u} E)
    (hsc : RowSliceClaimScalarMeanTailLevelTwoStatement.{u} E)
    (hdrift : RowSliceClaimMeanDriftLevelTwoStatement.{u} E) :
    RowSliceRadiusClaimTailLevelTwoStatement.{u} E :=
  rowSliceRadiusClaimTailLevelTwo_of_children
    (rowSliceClaimGoodSetLevelTwo_of_children htr hnash hric hsc)
    (rowSliceClaimRadialMassLevelTwo_of_drift hdrift)

end RicciFlow.Bamler.Structure
