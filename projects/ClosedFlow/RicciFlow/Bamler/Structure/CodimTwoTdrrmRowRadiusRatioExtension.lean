/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowRadiusRatio
import RicciFlow.Bamler.Structure.SelfsimilarBounds
import RicciFlow.Bamler.Structure.AlmostRadialStrongExtension
import RicciFlow.Bamler.Structure.ConeLimitGenShellTransport

/-! # The extension child of RowRadiusRatio′, at pole scale `r = √(s / ε)`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, the Claim `eq_tdrrm_q_bound`
(lines 5812–5829), with `Prop_extending_splitting_maps_almost_radial` (line 4198).

`CodimTwoTdrrmRatioExtensionStatementGen E n` (`CodimTwoTdrrmRowRadiusRatio.lean`) is closed
here (`codimTwoTdrrmRatioExtension_of_children`) with `Λ = 1 / ε`, `β = β₀ / 2`, over:

* `CodimTwoTdrrmRatioTransportStatementGen` (`Lem_nu_Pstar_bound` at the slice time `-s`);
* `CodimTwoTdrrmRatioRadialMassStatementGen` (`eq_intint_bigger_la2` for small `τ'`, for the
  almost radial potential of the pole at a fixed scale `r`);
* `CodimTwoTdrrmRatioPoleScaleStatementGen` (the pole data at scale `1` with tolerances
  `→ 0` give the pole data at every fixed scale `r` and tolerance `δ'`, on late rows).

Proved here: the pole anchor `𝒩_{xᵢ,Tᵢ}(r²) ≥ -(Y + 1)` at every fixed `r > 0`
(`IsAlmostSelfsimilar.pointedNashEntropy_ge`), the time windows, the transport ball, and the
parameter choices `r = √(s/ε)`, `ℓ = ρ / (β₀ r) ≤ 1/2`, `τ = min τ₀ ((ℓ r)² / 8n)`,
`ζ = τ / (ℓ r)²`, `A = max (A₀ + 1) 2 · (1 + r⁻¹)`, `δ' = min δ₀ (1/2)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Metric Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Transport
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    MeasurableSpace X.M := borel _
private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    BorelSpace X.M := ⟨rfl⟩

/-! ## The children -/

variable (E) in
/-- **Child (`Lem_nu_Pstar_bound` at the chart points, at the slice time `-s`).** For every `z`
there is `A` with `d_{W₁}(ν_{xᵢ, Tᵢ; Tᵢ - s}, δ_{x'ᵢ}) ≤ A` at time `Tᵢ - s` on late rows.

Why true. As for `-a` (`CodimTwoTdrrmRowTransportStatementGen`): `(x'ᵢ, Tᵢ - s) → x'∞` within
`C`, the conjugate heat flows converge within `C` (`Lem_conv_P_star`), and the limit
`W₁`-distance at time `-s` between `ν_{x∞; -s}` and `δ_{x'∞}` is finite. -/
def CodimTwoTdrrmRatioTransportStatementGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C → ∀ s : ℝ, 0 < s →
      ∀ σ : ℕ → ℕ, StrictMono σ →
      ∀ L : SliceConvergence (fun i => (X i).toLimitRow) (fun i => φ (σ i)) (-s)
        (MetricFlow.SliceManifold.metric R.flow (-s) n),
      (∀ z, LimitRowPointsConvergeWithin (Z := fun i => (X i).toLimitRow) C σ (fun _ => -s)
        (fun i => L.chart i z) (sliceManifoldInclusion R.flow (-s) n z)) →
      ∀ z, ∃ A : ℝ, ∀ᶠ i in atTop,
        ∀ h₁ : splittingStart (X (φ (σ i))).T (X (φ (σ i))).tolerance 1 ≤
          (X (φ (σ i))).T + -s,
        ∀ h₂ : (X (φ (σ i))).T + -s ≤ (X (φ (σ i))).T,
          (riemannianWassersteinOne ((X (φ (σ i))).S.base.metric ((X (φ (σ i))).T + -s))
            (conjugateKernelProbability (X (φ (σ i))).S.base.metric (X (φ (σ i))).K
              (X (φ (σ i))).toLimitRow.heatKernel h₁ h₂ le_rfl (X (φ (σ i))).p)
            (conjugateKernelProbability (X (φ (σ i))).S.base.metric (X (φ (σ i))).K
              (X (φ (σ i))).toLimitRow.heatKernel h₁ le_rfl h₂
              (L.chart i z))).toReal ≤ A

variable (E) in
/-- **Child (the radial mass bound `eq_intint_bigger_la2` for small `τ'`, pole scale `r`).**
For every `z` with `q∞(z) > 0` and every fixed pole scale `r > 0` there is `τ₀ > 0` such that
for `τ ∈ (0, τ₀]`, on late rows,
`τ⁻¹ ∫_{t'-2τ}^{t'-τ} ∫ (q^{(r)}ᵢ)₊ dν_{x'ᵢ, t'; t} dt ≥ q∞(z) / 2`, `t' = Tᵢ - s`, where
`q^{(r)}ᵢ = 4 (Tᵢ - t)(fᵢ - 𝒩_{xᵢ,Tᵢ}(r²)) - Σ yⱼ²`.

Why true (the source, lines 5826–5829). `q^{(r)}ᵢ - q^{(1)}ᵢ = 4 (Tᵢ - t)(𝒩(1) - 𝒩(r²))`
tends to `0` uniformly on the window (almost selfsimilarity, `δᵢ → 0`); `q^{(1)}ᵢ ∘ ψᵢ → q∞`
locally smoothly at time `-s`, and by the local `H_n`-concentration of `ν_{x'ᵢ}` almost all of
its mass on the window lies near `x'ᵢ`, where `q^{(r)}ᵢ ≥ (3/4) q∞(z)`; `(·)₊ ≥ 0` elsewhere. -/
def CodimTwoTdrrmRatioRadialMassStatementGen (n : ℕ) : Prop :=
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
      IsBadRowSlabLimit X φ R C → ∀ s : ℝ, 0 < s →
      ∀ σ : ℕ → ℕ, StrictMono σ →
      ∀ L : SliceConvergence (fun i => (X i).toLimitRow) (fun i => φ (σ i)) (-s)
        (MetricFlow.SliceManifold.metric R.flow (-s) n),
      (∀ z, LimitRowPointsConvergeWithin (Z := fun i => (X i).toLimitRow) C σ (fun _ => -s)
        (fun i => L.chart i z) (sliceManifoldInclusion R.flow (-s) n z)) →
      ∀ χ : ℕ → ℕ, StrictMono χ →
      ∀ (yinf : Fin (codimTwoSplitDim n) → MetricFlow.SliceManifold R.flow (-s) n → ℝ)
        (q : MetricFlow.SliceManifold R.flow (-s) n → ℝ),
        L.CoordinateLimit y χ yinf →
        L.FunctionLimit (fun i => (X i).toLimitRow.radial (y i) ((X i).T + -s)) χ q →
        ∀ z, 0 < q z → ∀ r : ℝ, 0 < r → ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ ∈ Ioc (0 : ℝ) τ₀,
          ∀ᶠ i in atTop,
          q z / 2 ≤ τ⁻¹ * ∫ t in ((X (φ (σ (χ i)))).T + -s - 2 * τ)..((X (φ (σ (χ i)))).T + -s - τ),
            ∫ x, max (almostRadialPotential (X (φ (σ (χ i)))).S.base.metric
              (X (φ (σ (χ i)))).K (X (φ (σ (χ i)))).T r (X (φ (σ (χ i)))).p
              (y (φ (σ (χ i)))) t x) 0
              ∂conjugateKernelMeasure (X (φ (σ (χ i)))).S.base.metric (X (φ (σ (χ i)))).K
                ((X (φ (σ (χ i)))).T + -s) (L.chart (χ i) z) t

variable (E) in
/-- **Child (the pole data at a fixed scale `r`).** If the poles are strongly split at scale
`1` with tolerances `→ 0`, and `(δᵢ, 1)`-static and -selfsimilar with `δᵢ → 0`, then for every
fixed `r > 0` and `δ' ∈ (0, 1)`, on late rows the poles are strongly `(δ', r)`-split (same
maps), `(δ', r)`-static and `(δ', r)`-selfsimilar.

Why true. For fixed `r` and `δ'` the band `[T - δ'⁻¹ r², T - δ' r²]` lies in the band
`[T - δᵢ⁻¹, T - δᵢ]` on late rows, so smoothness, the heat equation and the conjugate mean
restrict. The Gram error at scale `r` is `≤ r⁻² · (Gram error at scale 1) ≤ r⁻² δᵢ`, the Ricci
energy `≤ r² δᵢ`, the tensor error `≤ δᵢ`, the scalar means `≤ δᵢ`, and the pointwise floors
`-δᵢ ≥ -δ' r⁻²`. The selfsimilar scalar error at scale `r` is anchored at `𝒩(r²)`, and
`|𝒩(r²) - 𝒩(1)| → 0` by almost selfsimilarity (`Prop_NN_almost_constant_selfsimilar`). -/
def CodimTwoTdrrmRatioPoleScaleStatementGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (δ : ℕ → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    (∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    (∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    ∀ r : ℝ, 0 < r → ∀ δ' ∈ Ioo (0 : ℝ) 1, ∀ᶠ i in atTop,
      IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T δ' r (X i).p (y i) ∧
      IsAlmostStatic (X i).S (X i).K (X i).T δ' r (X i).p ∧
      IsAlmostSelfsimilar (X i).S (X i).K (X i).T δ' r (X i).p

/-! ## Proved pieces -/

/-- On late rows of a subsequence, the row's slab start lies before `T - c`. -/
theorem CodimTwoBadRowGen.eventually_splittingStart_le_sub {n : ℕ} {Y : ℝ}
    {X : ℕ → CodimTwoBadRowGen.{u} E n Y} (htol : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0))
    {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) (c : ℝ) :
    ∀ᶠ i in atTop, splittingStart (X (ψ i)).T (X (ψ i)).tolerance 1 ≤ (X (ψ i)).T - c := by
  have hpos : ∀ i, 0 < (X i).tolerance := fun i => (X i).tolerance_mem.1
  have hw : Tendsto (fun i => (X i).tolerance) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨htol, Eventually.of_forall hpos⟩
  have hinv : Tendsto (fun i => ((X (ψ i)).tolerance)⁻¹) atTop atTop :=
    (tendsto_inv_nhdsGT_zero.comp hw).comp hψ
  filter_upwards [hinv.eventually_ge_atTop c] with i hi
  simp only [splittingStart, one_pow, mul_one]
  linarith

/-- **The pole entropy at a fixed scale `D > 0`.** On late rows of a subsequence,
`𝒩_{xᵢ,Tᵢ}(D) ≥ -(Y + 1)`. -/
theorem CodimTwoBadRowGen.eventually_pole_entropy_ge_pos {n : ℕ} {Y : ℝ}
    [NeZero (Module.finrank ℝ E)] {X : ℕ → CodimTwoBadRowGen.{u} E n Y} {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0))
    (hss : ∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p)
    {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) {D : ℝ} (hD0 : 0 < D) :
    ∀ᶠ i in atTop, -(Y + 1) ≤
      pointedNashEntropy (X (ψ i)).S.base.metric (X (ψ i)).K ((X (ψ i)).T - D) (X (ψ i)).T
        (X (ψ i)).p := by
  have hsmall : ∀ᶠ i in atTop, δ (ψ i) < D⁻¹ :=
    (hδ.comp hψ).eventually (gt_mem_nhds (inv_pos.mpr hD0))
  have hsmall' : ∀ᶠ i in atTop, δ (ψ i) < D :=
    (hδ.comp hψ).eventually (gt_mem_nhds hD0)
  have hsmall1 : ∀ᶠ i in atTop, δ (ψ i) < 1 :=
    (hδ.comp hψ).eventually (gt_mem_nhds one_pos)
  filter_upwards [hψ.eventually hss, hsmall, hsmall', hsmall1] with i hi hδi hδD hδ1'
  set Z := X (ψ i)
  have hδpos : 0 < δ (ψ i) := hi.epsilon_pos
  have hwin := hi.time_domain
  have hstartT : splittingStart Z.T (δ (ψ i)) 1 < Z.T := by
    simp only [splittingStart, one_pow, mul_one]
    have := inv_pos.mpr hδpos
    linarith
  have hK := Z.kernel _ _ hstartT hwin
  have hg := metricFamilyLocallySmoothOn_of_locallySmoothOn Z.flow.metric_local_extension hwin
  have hflow : Ioo (splittingStart Z.T (δ (ψ i)) 1) Z.T ⊆ Z.D.regular :=
    ((isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hwin)).trans Z.regular
  have hS : IsSolutionOn Z.S := Z.flow.isSolutionOn_of_ordConnected Z.interval hstartT hwin
  have hanchor : -Y ≤ pointedNashEntropy Z.S.family.metric Z.K (Z.T - 1 ^ 2) Z.T Z.p := by
    rw [one_pow]
    exact Z.entropy
  have hDinv : D ≤ (δ (ψ i))⁻¹ := by
    have h := (inv_lt_inv₀ (inv_pos.mpr hD0) hδpos).mpr hδi
    rw [inv_inv] at h
    exact h.le
  have ht : Z.T - D ∈ Icc (splittingStart Z.T (δ (ψ i)) 1) (splittingEnd Z.T (δ (ψ i)) 1) := by
    simp only [splittingStart, splittingEnd, one_pow, mul_one, mem_Icc]
    constructor <;> linarith
  have h := hi.pointedNashEntropy_ge hS hK hg le_rfl le_rfl hflow hwin hanchor ht
  have h' : -(Y + δ (ψ i)) ≤
      pointedNashEntropy Z.S.base.metric Z.K (Z.T - D) Z.T Z.p := h
  linarith

/-! ## The assembly -/

/-- **The extension child of RowRadiusRatio′ over the transport, radial mass and pole-scale
children**, with `Λ = 1 / ε` and `β = β₀ / 2`. -/
theorem codimTwoTdrrmRatioExtension_of_children {n : ℕ}
    (htr : CodimTwoTdrrmRatioTransportStatementGen.{u} E n)
    (hmass : CodimTwoTdrrmRatioRadialMassStatementGen.{u} E n)
    (hpole : CodimTwoTdrrmRatioPoleScaleStatementGen.{u} E n) :
    CodimTwoTdrrmRatioExtensionStatementGen.{u} E n := by
  intro _ hdim Y ε hε
  set nE := Module.finrank ℝ E with hnE
  have hnN : 0 < nE := Nat.pos_of_ne_zero (NeZero.ne _)
  have hnpos : (0 : ℝ) < nE := by exact_mod_cast hnN
  set η := splittingExtensionWeakTolerance ε with hη
  have hηspec := splittingExtensionWeakTolerance_spec hε.1
  set β₀ := splittingExtensionScaleFactor nE η with hβ₀
  have hβ0 : 0 < β₀ := (splittingExtensionScaleFactor_spec nE
    (show η ∈ Ioc (0 : ℝ) 1 from ⟨hηspec.1.1, hηspec.1.2.trans (by norm_num)⟩)).1.1
  refine ⟨ε⁻¹, inv_pos.mpr hε.1, β₀ / 2, half_pos hβ0, ?_⟩
  intro X y δ htol hδ hsplitY hst hss φ R C hRC s hs σ hσ L hpt χ hχ yinf q hy hq z hz hzΛ
    ρ hρ
  -- the pole scale `r = √(s / ε)`
  have hsε : 0 < s / ε := div_pos hs hε.1
  set r : ℝ := Real.sqrt (s / ε) with hrdef
  have hr0 : 0 < r := Real.sqrt_pos.mpr hsε
  have hr2 : r ^ 2 = s / ε := Real.sq_sqrt hsε.le
  have hεr : ε * r ^ 2 = s := by
    rw [hr2, mul_comm, div_mul_cancel₀ s hε.1.ne']
  have hss_le : s ≤ s / ε := by
    rw [le_div_iff₀ hε.1]
    nlinarith [hε.2]
  have hqr : Real.sqrt (q z) ≤ r := by
    rw [hrdef]
    apply Real.sqrt_le_sqrt
    calc q z ≤ ε⁻¹ * s := hzΛ
      _ = s / ε := by ring
  -- the scale ratio `ℓ = ρ / (β₀ r)`
  set ℓ := ρ / (β₀ * r) with hℓ
  have hℓ0 : 0 < ℓ := div_pos hρ.1 (mul_pos hβ0 hr0)
  have hℓr : ℓ * r = ρ / β₀ := by
    rw [hℓ]
    field_simp
  have hℓr_le : ℓ * r ≤ Real.sqrt (q z) / 2 := by
    rw [hℓr, div_le_iff₀ hβ0]
    nlinarith [hρ.2]
  have hℓ1 : ℓ < 1 := by
    have h : ℓ * r < 1 * r := by
      have := Real.sqrt_nonneg (q z)
      nlinarith
    exact lt_of_mul_lt_mul_right h hr0.le
  have hℓq : (ℓ * r) ^ 2 ≤ q z / 2 := by
    have h3 : (ℓ * r) ^ 2 ≤ (Real.sqrt (q z) / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hℓr_le 2
    have h4 : (Real.sqrt (q z) / 2) ^ 2 = q z / 4 := by
      rw [div_pow, Real.sq_sqrt hz.le]
      norm_num
    rw [h4] at h3
    linarith
  -- the transport radius `A r`
  obtain ⟨A₀, hA₀⟩ := htr hdim Y X htol φ R C hRC s hs σ hσ L hpt z
  set A : ℝ := max (A₀ + 1) 2 * (1 + r⁻¹) with hAdef
  have hAm : 2 ≤ max (A₀ + 1) 2 := le_max_right _ _
  have hrinv : 0 < r⁻¹ := inv_pos.mpr hr0
  have hA2 : 2 ≤ A := by
    rw [hAdef]
    nlinarith
  have hAr : A * r = max (A₀ + 1) 2 * (r + 1) := by
    rw [hAdef]
    field_simp
  have hAr1 : A₀ + 1 < A * r := by
    rw [hAr]
    nlinarith [le_max_left (A₀ + 1) 2]
  have hArs : s ≤ (A * r) ^ 2 := by
    have h1 : 2 * r ≤ A * r := by
      rw [hAr]
      nlinarith
    have h2 : (2 * r) ^ 2 = 4 * (s / ε) := by
      rw [mul_pow, hr2]
      norm_num
    have h3 : (2 * r) ^ 2 ≤ (A * r) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    linarith
  -- the radial mass and the threshold
  obtain ⟨τ₀, hτ₀, hM⟩ := hmass hdim Y X y δ htol hδ hsplitY hst hss φ R C hRC s hs σ hσ L
    hpt χ hχ yinf q hy hq z hz r hr0
  have hℓr0 : ℓ * r ≠ 0 := (mul_pos hℓ0 hr0).ne'
  set τ := min τ₀ ((ℓ * r) ^ 2 / (8 * (nE : ℝ))) with hτ
  have hτ0 : 0 < τ := lt_min hτ₀ (by positivity)
  set ζ := τ / (ℓ * r) ^ 2 with hζ
  have hζ0 : 0 < ζ := div_pos hτ0 (by positivity)
  have hτrange : τ ∈ Icc (ζ * (ℓ * r) ^ 2) ((ℓ * r) ^ 2 / (8 * (nE : ℝ))) :=
    ⟨le_of_eq (div_mul_cancel₀ τ (pow_ne_zero 2 hℓr0)), min_le_right _ _⟩
  have hθ := (splittingExtensionThreshold_spec nE (Y + 1) A hε.1 hℓ0 hβ0 hζ0).2.2.2.1
  set δ' : ℝ := min (splittingExtensionThreshold nE (Y + 1) A ε ℓ β₀ ζ) (1 / 2) with hδ'
  have hδ'0 : 0 < δ' := lt_min hθ (by norm_num)
  have hδ'1 : δ' < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hsmall : δ' ≤ splittingExtensionThreshold nE (Y + 1) A ε ℓ β₀ ζ := min_le_left _ _
  have hψ : Tendsto (fun i => φ (σ (χ i))) atTop atTop :=
    (hRC.1.comp (hσ.comp hχ)).tendsto_atTop
  filter_upwards [hψ.eventually (hpole hdim Y X y δ htol hδ hsplitY hst hss r hr0 δ'
      ⟨hδ'0, hδ'1⟩),
    CodimTwoBadRowGen.eventually_pole_entropy_ge_pos hδ hss hψ (pow_pos hr0 2),
    CodimTwoBadRowGen.eventually_splittingStart_le_sub htol hψ ((A * r) ^ 2),
    CodimTwoBadRowGen.eventually_splittingStart_le_sub htol hψ (δ'⁻¹ * r ^ 2),
    hχ.tendsto_atTop.eventually hA₀, hM τ ⟨hτ0, min_le_left _ _⟩]
    with i hP hanc hks hka hWi hMi
  obtain ⟨hyr, hstr, hssr⟩ := hP
  set Z := X (φ (σ (χ i))) with hZ
  have hstart : splittingStart Z.T Z.tolerance 1 < Z.T := Z.toLimitRow.start_lt
  have h₁ : splittingStart Z.T Z.tolerance 1 ≤ Z.T + -s := by linarith
  have h₂ : Z.T + -s ≤ Z.T := by linarith
  have ha' : splittingStart Z.T Z.tolerance 1 ≤ splittingStart Z.T δ' r := hka
  let p₀ : SlabPoint Z.M (splittingStart Z.T Z.tolerance 1) Z.T :=
    (Z.p, ⟨Z.T, hstart.le, le_rfl⟩)
  let p₁ : SlabPoint Z.M (splittingStart Z.T Z.tolerance 1) Z.T :=
    (L.chart (χ i) z, ⟨Z.T + -s, h₁, h₂⟩)
  have hK := Z.toLimitRow.heatKernel
  have hg := Z.toLimitRow.locallySmooth
  have hS := Z.toLimitRow.isSolutionOn
  have hflow := Z.toLimitRow.regularSlab
  have hbefore : Z.T + -s ≤ Z.T - ε * r ^ 2 := by
    rw [hεr]
    linarith
  have hext := IsStrongSplittingMap.exists_strongSplittingMap_succ_of_almostRadial
    (p₀ := p₀) (p₁ := p₁) (A := A) (Y := Y + 1) (ℓ := ℓ) (ζ := ζ) (τ := τ) (β := β₀)
    hyr hssr hstr hS hK hg ha' hflow hε.1 hβ0 le_rfl ⟨hℓ0, hℓ1⟩ hζ0 hsmall hanc hbefore
    hτrange
  dsimp only at hext
  -- the transport ball
  have hSR : ∀ t ∈ Ioo (splittingStart Z.T Z.tolerance 1) Z.T, ∀ (w : Z.M)
      (v : TangentSpace 𝓘(ℝ, E) w),
      -2 * ricciTensor (Z.S.base.metric t) w v v ≤
        deriv (fun u => (Z.S.base.metric u).inner w v v) t := by
    intro t ht w v
    have hh := (metricDerivAt Z.S hS ⟨t, hflow ht⟩ w v v).deriv
    simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using hh.symm.le
  have hAa : Z.T - (A * r) ^ 2 ≤ Z.T + -s := by linarith
  have hmono := distanceAt_mono Z.S.base.metric Z.K hK hg hSR p₀ p₁ hks hAa h₂ le_rfl
  have hW := hWi h₁ h₂
  have hAsq := sq_nonneg (A * r)
  have hmem : p₁ ∈ transportBall Z.S.base.metric Z.K hK p₀ (A * r) := by
    refine ⟨hks, ?_, hAa, ?_, ?_⟩
    · change Z.T - (A * r) ^ 2 ≤ Z.T
      linarith
    · change Z.T + -s ≤ Z.T + (A * r) ^ 2
      linarith
    · exact lt_of_le_of_lt hmono (lt_of_le_of_lt hW (by linarith))
  obtain ⟨v, hv⟩ := hext hmem (hℓq.trans hMi)
  have hρeq : β₀ * (ℓ * r) = ρ := by
    rw [hℓr]
    field_simp
  have hdimk : ((n : ℤ)).toNat = codimTwoSplitDim n + 1 := by
    have : 1 ≤ n := by omega
    simp only [codimTwoSplitDim]
    omega
  rw [← hρeq]
  exact ⟨fun j => v (finCongr hdimk j), hv.reindex (finCongr hdimk).toEmbedding⟩

end RicciFlow.Bamler.Structure
