/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowSplitProof
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowRadiusRatioPoleSelf

/-! **OFF-ROUTE for Prop 16.1 (Lane C, 2026-11-30).** `CodimTwoTdrrmRowSplitLargeStatementGen`,
`StaticSplitTransfer`, the interim shift sibling (C1–C4, incl. the l.5826 source-gap leaf C4)
and the shift leaves are not on the Prop 16.1 route: the Claim `eq_tdrrm_q_bound` is proved by
the local radius floor (`codimTwoTdrrmQBound_of_local`, `CodimTwoTdrrmQBoundLocalProof.lean`).
Kept for reference; not deleted. -/

/-! # Splitting at the chart points at large scales, by a time shift

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_limit_from_almost_cone`,
the Claim `eq_tdrrm_q_bound` (lines 5803–5829), with
`Prop_extending_splitting_maps_almost_radial` (line 4198), and the completeness of the
trajectories of `∂_t` (lines 5831–5834).

`CodimTwoTdrrmRowSplitLargeStatementGen E n` (`CodimTwoTdrrmRowSplitProof.lean`) is closed here
(`codimTwoTdrrmRowSplitLarge_of_children`) over three children, none of which is, or uses, the
row radius, row splitting or `q`-bound statements:

* `CodimTwoTdrrmRowShiftTransportStatementGen` (`Lem_nu_Pstar_bound` at the chart point taken
  at the earlier time `Tᵢ - s`, `s ≥ a`);
* `CodimTwoTdrrmRowShiftRadialMassStatementGen` (`eq_intint_bigger_la2` for small `τ'` at the
  chart point taken at the earlier time `Tᵢ - s`, pole scale `r`);
* `CodimTwoTdrrmRowStaticSplitTransferStatementGen` (strong `(n, ε/2, ρ)`-splitting at
  `(x'ᵢ, Tᵢ - s)` gives strong `(n, ε, ρ)`-splitting at `(x'ᵢ, Tᵢ - a)`).

**Why a time shift.** `Prop_extending_splitting_maps_almost_radial` at the pole `(xᵢ, Tᵢ)`
and the comparison time `t'` requires `t' ≤ Tᵢ - ε r²`, and produces scales `< β₀ r`. At
`t' = Tᵢ - a` this caps the scale at `β₀ √(a / ε)`, while the target needs every scale up to
`β √q∞(z)`, and `q∞` is unbounded. The condition `q∞(z) ≤ s / ε` is invariant under parabolic
rescaling, so rescaling does not help; moving the comparison time back does. For each `z` and
`ρ` the proof takes `s = max a (ε' q∞(z))`, `ε' = ε / 2`, applies the Proposition at the same
spatial point `x'ᵢ = ψᵢ(z)` at the time `Tᵢ - s` with pole scale `r = √(s / ε')`, exactly as in
`codimTwoTdrrmRatioExtension_of_children` (which needs a slice convergence at `-s`; the children
here only use the slice convergence at `-a`), and transfers the splitting forward in time by
staticity.

Proved here: the pole data at the scale `r` (`codimTwoTdrrmRatioPoleScale_of_selfsimilar`,
`codimTwoTdrrmRatioPoleSelfsimilarScale`), the anchor `𝒩_{xᵢ,Tᵢ}(r²) ≥ -(Y + 1)`, the time
windows, the transport ball, and the parameter choices.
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
/-- **Child (`Lem_nu_Pstar_bound` at the chart points taken at an earlier time).** In the
situation of `CodimTwoTdrrmRowSplitLargeStatementGen` (slice convergence at `-a`), for every
`z` and every `s ≥ a` there is `A` with `d_{W₁}(ν_{xᵢ, Tᵢ; Tᵢ - s}, δ_{x'ᵢ}) ≤ A` at time
`Tᵢ - s` on late rows, where `x'ᵢ = ψᵢ(z)` is the chart point at time `-a`.

Why true. By `W₁`-monotonicity (`distanceAt_mono`),
`d_{W₁}^{Tᵢ-s}(ν_{xᵢ,Tᵢ}, ν_{x'ᵢ,Tᵢ-a}) ≤ d_{W₁}^{Tᵢ-a}(ν_{xᵢ,Tᵢ}, δ_{x'ᵢ})`, which is bounded
(`CodimTwoTdrrmRowTransportStatementGen`, proved). It remains to bound
`d_{W₁}^{Tᵢ-s}(ν_{x'ᵢ,Tᵢ-a; Tᵢ-s}, δ_{x'ᵢ})`: the kernel is `H_n`-concentrated at scale
`√(s - a)` around an `H_n`-centre, and the limit is static, so the trajectory of `∂_t` through
`z` stays in `ℛ` on `[-s, -a]` (`Lem_tdrrm` and `∂_t q∞ = ∂_t y∞ = 0`, lines 5831–5834) and the
rows converge smoothly in space-time near it; hence the spatial point `x'ᵢ` at time `Tᵢ - s`
stays at bounded distance from that centre. At `s = a` this is the proved transport child. -/
def CodimTwoTdrrmRowShiftTransportStatementGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C → ∀ a ∈ Ioo (1 : ℝ) 2,
      ∀ σ : ℕ → ℕ, StrictMono σ →
      ∀ L : SliceConvergence (fun i => (X i).toLimitRow) (fun i => φ (σ i)) (-a)
        (MetricFlow.SliceManifold.metric R.flow (-a) n),
      (∀ z, LimitRowPointsConvergeWithin (Z := fun i => (X i).toLimitRow) C σ (fun _ => -a)
        (fun i => L.chart i z) (sliceManifoldInclusion R.flow (-a) n z)) →
      ∀ z, ∀ s : ℝ, a ≤ s → ∃ A : ℝ, ∀ᶠ i in atTop,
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
/-- **Child (the radial mass bound for small `τ'` at the chart points taken at an earlier
time).** In the situation of `CodimTwoTdrrmRowSplitLargeStatementGen`, for every `z` with
`q∞(z) > 0`, every `s ≥ a` and every fixed pole scale `r > 0` there is `τ₀ > 0` such that for
`τ ∈ (0, τ₀]`, on late rows,
`τ⁻¹ ∫_{t'-2τ}^{t'-τ} ∫ (q^{(r)}ᵢ)₊ dν_{x'ᵢ, t'; t} dt ≥ q∞(z) / 2` with `t' = Tᵢ - s`, where
`x'ᵢ = ψᵢ(z)` is the chart point at time `-a` and
`q^{(r)}ᵢ = 4 (Tᵢ - t)(fᵢ - 𝒩_{xᵢ,Tᵢ}(r²)) - Σ yⱼ²`.

Why true (the source, lines 5826–5834). `q^{(r)}ᵢ - q^{(1)}ᵢ → 0` uniformly on the window
(almost selfsimilarity); the limit is static and `∂_t q∞ = 0`, so along the trajectory of
`∂_t` through `z`, which stays in `ℛ` on `[-s - 1, -a]`, the radial functions converge locally
smoothly in space-time to the time-independent value `q∞(z)`; the spatial point `x'ᵢ` at time
`Tᵢ - s` converges to the point of that trajectory at time `-s`; and by the local
`H_n`-concentration of `ν_{x'ᵢ, Tᵢ - s}` almost all of its mass on the window lies near `x'ᵢ`,
where `q^{(r)}ᵢ ≥ (3/4) q∞(z)`, while `(·)₊ ≥ 0` elsewhere. At `s = a` this is the proved radial
mass child. -/
def CodimTwoTdrrmRowShiftRadialMassStatementGen (n : ℕ) : Prop :=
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
      IsBadRowSlabLimit X φ R C → ∀ a ∈ Ioo (1 : ℝ) 2,
      ∀ σ : ℕ → ℕ, StrictMono σ →
      ∀ L : SliceConvergence (fun i => (X i).toLimitRow) (fun i => φ (σ i)) (-a)
        (MetricFlow.SliceManifold.metric R.flow (-a) n),
      (∀ z, LimitRowPointsConvergeWithin (Z := fun i => (X i).toLimitRow) C σ (fun _ => -a)
        (fun i => L.chart i z) (sliceManifoldInclusion R.flow (-a) n z)) →
      ∀ χ : ℕ → ℕ, StrictMono χ →
      ∀ (yinf : Fin (codimTwoSplitDim n) → MetricFlow.SliceManifold R.flow (-a) n → ℝ)
        (q : MetricFlow.SliceManifold R.flow (-a) n → ℝ),
        L.CoordinateLimit y χ yinf →
        L.FunctionLimit (fun i => (X i).toLimitRow.radial (y i) ((X i).T + -a)) χ q →
        ∀ z, 0 < q z → ∀ s : ℝ, a ≤ s → ∀ r : ℝ, 0 < r →
          ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ ∈ Ioc (0 : ℝ) τ₀, ∀ᶠ i in atTop,
          q z / 2 ≤ τ⁻¹ * ∫ t in ((X (φ (σ (χ i)))).T + -s - 2 * τ)..((X (φ (σ (χ i)))).T + -s - τ),
            ∫ x, max (almostRadialPotential (X (φ (σ (χ i)))).S.base.metric
              (X (φ (σ (χ i)))).K (X (φ (σ (χ i)))).T r (X (φ (σ (χ i)))).p
              (y (φ (σ (χ i)))) t x) 0
              ∂conjugateKernelMeasure (X (φ (σ (χ i)))).S.base.metric (X (φ (σ (χ i)))).K
                ((X (φ (σ (χ i)))).T + -s) (L.chart (χ i) z) t

variable (E) in
/-- **Child (static transfer of strong splitting forward in time).** In the situation of
`CodimTwoTdrrmRowSplitLargeStatementGen`, for every `ε ∈ (0, 1)`, `s ≥ a`, `z` and `ρ > 0`: if
the chart points `x'ᵢ = ψᵢ(z)`, taken at the earlier time `Tᵢ - s`, are strongly
`(n, ε/2, ρ)`-split on late rows, then the chart points `(x'ᵢ, Tᵢ - a)` are strongly
`(n, ε, ρ)`-split on late rows.

Why true. The limit is static (`IsBadRowSlabLimit`), so it is invariant under the time shift by
`s - a` (including the singular set and the conjugate heat kernels), and the trajectory of
`∂_t` from `(z, -a)` back to time `-s` stays in `ℛ` (lines 5831–5834). The rows converge
smoothly in space-time near that trajectory, with the spatial point `x'ᵢ` at times `Tᵢ - s` and
`Tᵢ - a` converging to its points at `-s` and `-a`. Strong splitting at scale `ρ` is a
statement about heat-equation solutions on `[t - ε⁻¹ ρ², t]` integrated against the conjugate
heat kernel; it passes to the limit at `(z_s, -s)` with tolerance `ε / 2`, is moved by the time
shift to `(z, -a)`, and passes back to the rows with tolerance `< ε` (smooth convergence on `ℛ`,
Gaussian tails of the kernels, the singular set carrying no mass). At `s = a` it is
`IsStronglySplit.mono`. -/
def CodimTwoTdrrmRowStaticSplitTransferStatementGen (n : ℕ) : Prop :=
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
      IsBadRowSlabLimit X φ R C → ∀ a ∈ Ioo (1 : ℝ) 2,
      ∀ σ : ℕ → ℕ, StrictMono σ →
      ∀ L : SliceConvergence (fun i => (X i).toLimitRow) (fun i => φ (σ i)) (-a)
        (MetricFlow.SliceManifold.metric R.flow (-a) n),
      (∀ z, LimitRowPointsConvergeWithin (Z := fun i => (X i).toLimitRow) C σ (fun _ => -a)
        (fun i => L.chart i z) (sliceManifoldInclusion R.flow (-a) n z)) →
      ∀ χ : ℕ → ℕ, StrictMono χ →
      ∀ (yinf : Fin (codimTwoSplitDim n) → MetricFlow.SliceManifold R.flow (-a) n → ℝ)
        (q : MetricFlow.SliceManifold R.flow (-a) n → ℝ),
        L.CoordinateLimit y χ yinf →
        L.FunctionLimit (fun i => (X i).toLimitRow.radial (y i) ((X i).T + -a)) χ q →
        ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ s : ℝ, a ≤ s → ∀ z, ∀ ρ : ℝ, 0 < ρ →
          (∀ᶠ i in atTop,
            IsStronglySplit (X (φ (σ (χ i)))).S.base.metric (X (φ (σ (χ i)))).K
              ((X (φ (σ (χ i)))).T + -s) (ε / 2) ρ (L.chart (χ i) z) (n : ℤ)) →
          ∀ᶠ i in atTop,
            IsStronglySplit (X (φ (σ (χ i)))).S.base.metric (X (φ (σ (χ i)))).K
              ((X (φ (σ (χ i)))).T + -a) ε ρ (L.chart (χ i) z) (n : ℤ)

/-! ## The assembly -/

/-- **Splitting at the chart points at large scales, over the shifted transport, the shifted
radial mass and the static transfer children.** `β = β₀ / 2` with
`β₀ = splittingExtensionScaleFactor n (splittingExtensionWeakTolerance (ε / 2))`; for each `z`
the comparison time is `Tᵢ - s`, `s = max a ((ε / 2) q∞(z))`, and the pole scale is
`r = √(s / (ε / 2))`. -/
theorem codimTwoTdrrmRowSplitLarge_of_children {n : ℕ}
    (htr : CodimTwoTdrrmRowShiftTransportStatementGen.{u} E n)
    (hmass : CodimTwoTdrrmRowShiftRadialMassStatementGen.{u} E n)
    (htransfer : CodimTwoTdrrmRowStaticSplitTransferStatementGen.{u} E n) :
    CodimTwoTdrrmRowSplitLargeStatementGen.{u} E n := by
  intro _ hdim Y X y δ htol hδ hsplitY hst hss φ R C hRC a ha σ hσ L hpt χ hχ yinf q hy hq
    ε₁ hε₁ ρ₀ hρ₀
  set ε : ℝ := ε₁ / 2 with hεdef
  have hε : ε ∈ Ioo (0 : ℝ) 1 := ⟨half_pos hε₁.1, by linarith [hε₁.2]⟩
  set nE := Module.finrank ℝ E with hnE
  have hnN : 0 < nE := Nat.pos_of_ne_zero (NeZero.ne _)
  have hnpos : (0 : ℝ) < nE := by exact_mod_cast hnN
  set η := splittingExtensionWeakTolerance ε with hη
  have hηspec := splittingExtensionWeakTolerance_spec hε.1
  set β₀ := splittingExtensionScaleFactor nE η with hβ₀
  have hβ0 : 0 < β₀ := (splittingExtensionScaleFactor_spec nE
    (show η ∈ Ioc (0 : ℝ) 1 from ⟨hηspec.1.1, hηspec.1.2.trans (by norm_num)⟩)).1.1
  refine ⟨β₀ / 2, half_pos hβ0, fun z hz ρ hρI => ?_⟩
  have hρ : ρ ∈ Ioc (0 : ℝ) (β₀ / 2 * Real.sqrt (q z)) := ⟨hρ₀.trans_le hρI.1, hρI.2⟩
  -- the comparison time `-s`
  set s : ℝ := max a (ε * q z) with hsdef
  have has : a ≤ s := le_max_left _ _
  have hs : 0 < s := (zero_lt_one.trans ha.1).trans_le has
  have hzΛ : q z ≤ ε⁻¹ * s := by
    rw [inv_mul_eq_div, le_div_iff₀ hε.1, mul_comm]
    exact le_max_right _ _
  refine htransfer hdim Y X y δ htol hδ hsplitY hst hss φ R C hRC a ha σ hσ L hpt χ hχ yinf q
    hy hq ε₁ hε₁ s has z ρ hρ.1 ?_
  -- the pole scale `r = √(s / ε)`
  have hsε : 0 < s / ε := div_pos hs hε.1
  set r : ℝ := Real.sqrt (s / ε) with hrdef
  have hr0 : 0 < r := Real.sqrt_pos.mpr hsε
  have hr2 : r ^ 2 = s / ε := Real.sq_sqrt hsε.le
  have hεr : ε * r ^ 2 = s := by
    rw [hr2, mul_comm, div_mul_cancel₀ s hε.1.ne']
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
  obtain ⟨A₀, hA₀⟩ := htr hdim Y X htol φ R C hRC a ha σ hσ L hpt z s has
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
    have hss_le : s ≤ s / ε := by
      rw [le_div_iff₀ hε.1]
      nlinarith [hε.2]
    have h1 : 2 * r ≤ A * r := by
      rw [hAr]
      nlinarith
    have h2 : (2 * r) ^ 2 = 4 * (s / ε) := by
      rw [mul_pow, hr2]
      norm_num
    have h3 : (2 * r) ^ 2 ≤ (A * r) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    linarith
  -- the radial mass and the threshold
  obtain ⟨τ₀, hτ₀, hM⟩ := hmass hdim Y X y δ htol hδ hsplitY hst hss φ R C hRC a ha σ hσ L
    hpt χ hχ yinf q hy hq z hz s has r hr0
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
  have hpole := codimTwoTdrrmRatioPoleScale_of_selfsimilar
    (codimTwoTdrrmRatioPoleSelfsimilarScale (E := E) (n := n))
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
