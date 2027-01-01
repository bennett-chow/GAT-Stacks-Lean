/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastTiedLimitGenProof
import RicciFlow.Bamler.Structure.CentredLimitTieIdentitiesGenProof
import RicciFlow.Bamler.Structure.LaneAClosuresNov30

/-! # (W-Gen) `CentredPastWindowTiedLimitStatementGen` over three ported children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7127–7131 (`Lem_conv_P_star`), Theorem 15.50 (i)–(iii) (TeX 5331–5338,
`eq_y_infty_identities`), `Lem_splitting_map_HE_control_beyond` (6454–6488); Bamler II,
arXiv:2008.09298v2, Theorem 9.31.

`centredPastWindowTiedLimitGen'_of_children` proves the frozen (W-Gen)
`CentredPastWindowTiedLimitStatementGen` (`CentredPastTiedLimitGenProof.lean:149`) over three
named children, as the port of the `n = 4` closer `centredPastWindowTiedLimit_of_children'`
(`CentredPastWindowTiedLimitChildrenPrime.lean:201`).

## The `n = 4` proof tree of `centredPastWindowTiedLimit'` and its Gen status

`centredPastWindowTiedLimit'` (`LaneAClosuresNov30.lean:107`) =
`centredPastWindowTiedLimit_of_children'` over

* (G′) `limitRowWindowTiedCompactness' 2` (bare `LimitRow`, any `k`): **reused unchanged** at
  `k = n - 2`;
* (B′) `centredPastWindowCoordBound'` (`CentredPastWindowCoordBoundProof.lean:544`,
  `finrank = 4`): **needs porting**, child (B′-Gen) `CentredPastWindowCoordBoundStatementGen'`.
  J226's `limitRowSplittingCoordBound` does **not** replace it: it bounds splitting maps at the
  row pole `Tᵢ`, while the Gen rows split at `sᵢ = Tᵢ - 1/2` (`pastSplitRow`, whose
  `𝔽`-limit is not `(R, C)`); the half-unit pole shift is needed;
* (L) `centredPastWindowLocalLimit` (`CentredPastWindowLocalLimitProof.lean:55`, over the
  coordinate sup): **needs porting**, child (L-Gen); its coordinate sup is proved in dimension
  `n` (`centredWindowChartCoordSupGen`, J194/J205);
* (H) `centredPastWindowLimitHeat` (`LimitRowChartCoeffTendstoProof.lean:207`): **needs
  porting**, child (H-Gen);
* the pointwise half `centredPastWindowPointwise_of_children'`: **ported here**
  (`centredPastWindowPointwiseGen_of_coordBound`; `poleShifted_linearAction_smooth_heat` and the
  `CentredSplitRowsGen` fields `smooth`, `heat`, `tol_tendsto`, `tol_pos`);
* the primed past splitting `centredLimitPastSplitting'_of_kernelFloor centredBaseKernelFloor`:
  **Gen ingredients proved**, inlined here as in `centredLimitTieSpaceTimeGen`
  (`centredBaseKernelFloorGen`, `coordinateLimit_pastBaseSlice_iff`, `strongSplittingSliceGram`,
  `strongSplittingSliceHessian_of_two_le`);
* `limitRow_mem_interior_times`, `limitRow_chart_dim_eq`,
  `laplacian_eq_zero_of_hessTensorAt_eq_zero`, `RegularChart.chartValue_of_mem`,
  `isOpenEmbedding_toSpaceTime`: dimension-free, **reused unchanged**.

Port dictionary: `h.limitRow ↦ h.pastLimitRow Y hent`, `h.PoleEntropy ↦ h.PastPoleEntropy`,
`(z i).time ↦ s i`, `centredPoleCoords B y (fun i => (z i).time) p ↦ centredPoleCoordsGen B y s p`,
`CentredLimitPointTieAt ↦ CentredLimitPointTieAtGen`, `Fin 2 ↦ Fin (n - 2)`, `c.dim = 4 ↦ n`,
`h.tendsto, h.pos ↦ h.tol_tendsto, h.tol_pos`.

No `hstar`, B1, `NashRowOriginalRadius*`, SC, FX, WC1, WC2, PW-*, K′, D, D-K, K1, `hBoot`,
`NoncollapsedRFLimit*`, all-`φ` or all-`Δ` input.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection (hessTensorAt)
open DifferentialGeometry.Geometry.Operator (gradientFun)
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The three open children -/

/-- **Child (B′-Gen): the space-time local bound of the centred coordinates in dimension `n`**
(Bamler III `Lem_splitting_map_HE_control_beyond`, lines 6454–6488, with `Lem_conv_P_star`,
line 7129; port of `CentredPastWindowCoordBoundStatement'`,
`CentredPastWindowTiedLimitChildrenPrime.lean:121`). Near a regular point `x` at time
`< -1/2` there are `U ∋ x` and `Cb` such that, along every subsequence, the normalized
coordinates read at row times `sᵢ + 1/2 + tₘ` on row points converging within `C` to `x' ∈ U`
at times `tₘ → t(x')` are eventually `≤ Cb`.

*Why true.* As at `n = 4` (`centredPastWindowCoordBound_spacetime`): `U` is a past kernel ball
of `ν_{o; t(x) - 1}`; the row poles converge within `C` (`cwb_poleConverges`, generic) and the
row `W₁` at row time `Tᵢ + t(x) - 2` is `≤ Λ₁ + 1/2` (`limitToRowKernelWasserstein_le`); the
half-unit pole shift `(pᵢ, sᵢ + 1/2) → (pᵢ, sᵢ)` costs `≤ C₀(n)`
(`centredPoleHalfShiftGen_wasserstein_le`, proved, J194); the HE control at the splitting
pole `(pᵢ, sᵢ)` (`IsStrongSplittingMap.abs_le_lrcbWindow`, generic, J226, applied to the kernel
`(h.pastLimitRow Y hent i).K`, for which `pastSplitRow_split` holds) bounds `|yᵢ|`. Only the
constants depend on `n`. *Paper check.* `n = 2`: `Fin 0`, vacuous. `n = 3`: one coordinate.
*Size.* Port of the ~155-line `centredPastWindowCoordBound_spacetime` plus a ~40-line Gen
`cwb_poleShift_le`, about 200-250 lines. -/
def CentredPastWindowCoordBoundStatementGen' (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C →
    ∀ x ∈ R.flow.regularPart, (x.time : ℝ) < -1 / 2 → ∃ U ∈ 𝓝 x, ∃ Cb : ℝ,
      ∀ κ : ℕ → ℕ, StrictMono κ → ∀ x' ∈ U, ∀ t : ℕ → ℝ,
        Tendsto t atTop (𝓝 (x'.time : ℝ)) → ∀ xs : ∀ m, (X (φ (κ m))).data.M,
        CentredLimitPointsConverge C κ t xs x' →
        ∀ᶠ m in atTop, ∀ j, |centredPoleCoordsGen B y s p (φ (κ m)) j
          (s (φ (κ m)) + 1 / 2 + t m) (xs m)| ≤ Cb

/-- **Child (L-Gen): a tied function is locally a smooth coordinate limit, in dimension `n`**
(Bamler III Theorem 15.50 (i), lines 7127–7131; Bamler II Theorem 9.31; port of
`CentredPastWindowLocalLimitStatement`, `CentredPastWindowTiedLimitChildren.lean:218`). Let
`y∞` be tied along `κ ∘ θ`, for every `θ`, at every regular point of the window `(a, -1/2)`.
At every regular chart `c` and interior chart time `s₀ ∈ (a, -1/2)` there are `ε > 0` and `Ψ`,
jointly smooth on `c.Carrier × (s₀ - ε, s₀ + ε)`, equal to `y∞ ∘ c` there, whose time slices
are coordinate limits of the normalized coordinates on slice convergences onto
`(c.Carrier, g'_σ)` along some subsequences.

*Why true.* As at `n = 4` (`centredPastWindowLocalLimit_of_coordSup`): the glued maps of
Theorem 9.31 on a window containing `[s₀ - ε, s₀ + ε]` give a space-time coordinate family over
`c`, with jet bounds from the coordinate sup (proved in dimension `n`,
`centredWindowChartCoordSupGen`) and the generic interior estimates `limitRowHeatChartJet`; the
generic joint limit `spaceTimeCoordJointLimit` gives `Ψ` with slice coordinate limits, and
`Dg.point_tendsto` with the tie pins `y∞ ∘ c = Ψ`. `n` enters only as the number of maps.
*Paper check.* `n = 2`: `Fin 0`, `Ψ` empty, only the slice convergences are claimed (the
engine `limitRowSliceEngine` gives them). *Size.* Port of the ~180-line `n = 4` proof. -/
def CentredPastWindowLocalLimitStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C →
    ∀ (a : ℝ) (κ : ℕ → ℕ), StrictMono κ → ∀ yinf : Fin (n - 2) → R.flow.SpaceTime → ℝ,
    (∀ θ : ℕ → ℕ, StrictMono θ → ∀ x ∈ R.flow.regularPart, (x.time : ℝ) ∈ Ioo a (-1 / 2) →
      CentredLimitPointTieAtGen C (fun m => κ (θ m)) (x.time : ℝ) (fun l => yinf l x) x) →
    ∀ (c : R.flow.RegularChart) (s₀ : ℝ), s₀ ∈ interior c.times → s₀ ∈ Ioo a (-1 / 2) →
      ∃ ε : ℝ, 0 < ε ∧ Icc (s₀ - ε) (s₀ + ε) ⊆ c.times ∧ Icc (s₀ - ε) (s₀ + ε) ⊆ Ioo a (-1 / 2) ∧
        ∃ Ψ : Fin (n - 2) → c.Carrier → ℝ → ℝ,
          (∀ l, ContMDiffOn ((𝓡 c.dim).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (Ψ l))
            (univ ×ˢ Ioo (s₀ - ε) (s₀ + ε))) ∧
          (∀ (σ : ℝ) (hσ : σ ∈ c.times), σ ∈ Ioo (s₀ - ε) (s₀ + ε) → ∀ l q,
            yinf l (c.toSpaceTime (q, ⟨σ, hσ⟩)) = Ψ l q σ) ∧
          ∀ σ ∈ Ioo (s₀ - ε) (s₀ + ε),
            ∃ Lc : SliceConvergence (h.pastLimitRow Y hent) φ σ (c.metric σ),
            ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
              Lc.CoordinateLimit (centredPoleCoordsGen B y s p) ψ (fun l q => Ψ l q σ)

/-- **Child (H-Gen): the tied limit solves the heat equation of the chart, in dimension `n`**
(Bamler III Theorem 15.50 (iii), `eq_y_infty_identities`; port of
`CentredPastWindowLimitHeatStatement`, `CentredPastWindowTiedLimitChildren.lean:265`). With the
tie of (L-Gen), every `Ψ` jointly smooth on `c.Carrier × (s₀ - ε, s₀ + ε)` and equal to
`y∞ ∘ c` there has `∂_σ Ψ(q, σ) = Δ_{g'_σ} Ψ(·, σ)(q)`.

*Why true.* As at `n = 4` (`centredPastWindowLimitHeat`): `Ψ` is the `C^∞_loc` limit of the
reads `uᵢ(Tᵢ + σ, Dg.map i (c(q, σ)))` (the ties pin it); `∂_σ` of a read is
`(∂_t uᵢ)(Dg.map) + duᵢ(∂_σ Dg.map)`, `∂_t uᵢ = Δ uᵢ` (`CentredSplitRowsGen.heat` through
`poleShifted_linearAction_smooth_heat`), `Dg.map^* g → g'` and `∂_σ Dg.map → ∂_t`, so the time
derivatives of the reads converge to `Δ_{g'_σ} Ψ`. `n` enters only as the number of maps.
*Paper check.* `n = 2`: `Fin 0`, vacuous. *Size.* Port of the `n = 4` (H) tree
(`LimitRowChartCoeffTendstoProof`, `CentredPastWindowLimitHeat*`; mostly generic in `LimitRow`;
the `CentredPastRows` glue is ~150-250 lines). -/
def CentredPastWindowLimitHeatStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C →
    ∀ (a : ℝ) (κ : ℕ → ℕ), StrictMono κ → ∀ yinf : Fin (n - 2) → R.flow.SpaceTime → ℝ,
    (∀ θ : ℕ → ℕ, StrictMono θ → ∀ x ∈ R.flow.regularPart, (x.time : ℝ) ∈ Ioo a (-1 / 2) →
      CentredLimitPointTieAtGen C (fun m => κ (θ m)) (x.time : ℝ) (fun l => yinf l x) x) →
    ∀ (c : R.flow.RegularChart) (s₀ ε : ℝ), 0 < ε → Icc (s₀ - ε) (s₀ + ε) ⊆ c.times →
      Icc (s₀ - ε) (s₀ + ε) ⊆ Ioo a (-1 / 2) → ∀ Ψ : Fin (n - 2) → c.Carrier → ℝ → ℝ,
      (∀ l, ContMDiffOn ((𝓡 c.dim).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (Ψ l))
        (univ ×ˢ Ioo (s₀ - ε) (s₀ + ε))) →
      (∀ (σ : ℝ) (hσ : σ ∈ c.times), σ ∈ Ioo (s₀ - ε) (s₀ + ε) → ∀ l q,
        yinf l (c.toSpaceTime (q, ⟨σ, hσ⟩)) = Ψ l q σ) →
      ∀ σ ∈ Ioo (s₀ - ε) (s₀ + ε), ∀ l q,
        HasDerivAt (fun τ => Ψ l q τ) (sliceLaplacian c.metric σ (fun q' => Ψ l q' σ) q) σ

/-! ## The pointwise half -/

/-- **(W-Gen)'s pointwise half from (G′) and (B′-Gen)** (port of
`centredPastWindowPointwise_of_children'`). The normalized coordinates are smooth heat
solutions on `[sᵢ - δᵢ⁻¹, sᵢ + 1]`, which contains the row window `[sᵢ + 1/2 + a, sᵢ]` once
`δᵢ⁻¹ ≥ -1/2 - a`; (G′) at `k = n - 2` with the bound (B′-Gen) gives the tied limit. -/
theorem centredPastWindowPointwiseGen_of_coordBound {n : ℕ}
    (hB : CentredPastWindowCoordBoundStatementGen'.{u} E n) [NeZero (Module.finrank ℝ E)]
    (hdim : Module.finrank ℝ E = n) (hn : 2 ≤ n) (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ)))
    (hlim : IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C) (a : ℝ) (κ : ℕ → ℕ)
    (hκ : StrictMono κ) :
    ∃ ξ : ℕ → ℕ, StrictMono ξ ∧ ∃ yinf : Fin (n - 2) → R.flow.SpaceTime → ℝ,
      ∀ θ : ℕ → ℕ, StrictMono θ → ∀ x ∈ R.flow.regularPart,
        (x.time : ℝ) ∈ Ioo a (-1 / 2) →
        CentredLimitPointTieAtGen C (fun m => κ (ξ (θ m))) (x.time : ℝ) (fun l => yinf l x) x := by
  by_cases ha : a < -1 / 2
  swap
  · refine ⟨id, strictMono_id, fun _ _ => 0, fun θ _ x _ hx => ?_⟩
    exact absurd (hx.1.trans hx.2) ha
  have htol := h.pastLimitRow_tolerance_tendsto Y hent
  have hδ : Tendsto δ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨h.tol_tendsto, Eventually.of_forall h.tol_pos⟩
  have hev : ∀ᶠ i in atTop, Icc (s i + 1 / 2 + a) (s i + 1 / 2 + -1 / 2) ⊆
      Icc (splittingStart (s i) (δ i) 1) (s i + 1) := by
    filter_upwards [(tendsto_inv_nhdsGT_zero.comp hδ).eventually_ge_atTop (-(1 / 2) - a)]
      with i hi
    simp only [Function.comp_apply] at hi
    refine Icc_subset_Icc ?_ (by linarith)
    simp only [splittingStart, one_pow, mul_one]
    linarith
  have hsh := fun i => poleShifted_linearAction_smooth_heat (X i).data.S.base.metric
    (Icc (splittingStart (s i) (δ i) 1) (s i + 1)) (y i) (B i) (s i) (p i)
    (h.smooth i) (fun j t ht x => h.heat i j t ht x)
  have hsm : ∀ᶠ i in atTop, ∀ j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (centredPoleCoordsGen B y s p i j))
      (Icc ((h.pastLimitRow Y hent i).T + a) ((h.pastLimitRow Y hent i).T + -1 / 2) ×ˢ
        univ) := by
    filter_upwards [hev] with i hi j
    exact ((hsh i).1 j).mono (prod_mono hi subset_rfl)
  have hheat : ∀ᶠ i in atTop, ∀ j, ∀ σ ∈ Icc ((h.pastLimitRow Y hent i).T + a)
      ((h.pastLimitRow Y hent i).T + -1 / 2), ∀ x,
      HasDerivWithinAt (fun σ => centredPoleCoordsGen B y s p i j σ x)
        (sliceLaplacian (h.pastLimitRow Y hent i).S.base.metric σ
          (centredPoleCoordsGen B y s p i j σ) x)
        (Icc ((h.pastLimitRow Y hent i).T + a) ((h.pastLimitRow Y hent i).T + -1 / 2)) σ := by
    filter_upwards [hev] with i hi j σ hσ x
    exact ((hsh i).2 j σ (hi hσ) x).mono hi
  have hbd := hB hdim hn A X y s p B δ D h Y hent φ R C hlim
  obtain ⟨ξ, hξ, yinf, ht⟩ := limitRowWindowTiedCompactness' (E := E) (n - 2) Y
    (h.pastLimitRow Y hent) (centredPoleCoordsGen B y s p) htol φ R C hlim a (-1 / 2) ha
    (by norm_num) hsm hheat (fun x hx hxw => hbd x hx hxw.2) κ hκ
  exact ⟨ξ, hξ, yinf, ht⟩

/-! ## The closer -/

/-- **(W-Gen) over (B′-Gen), (L-Gen) and (H-Gen)** (port of
`centredPastWindowTiedLimit_of_children'`, `CentredPastWindowTiedLimitChildrenPrime.lean:201`),
(G′) `limitRowWindowTiedCompactness'` and the Gen past splitting ingredients being proved. -/
theorem centredPastWindowTiedLimitGen'_of_children {n : ℕ}
    (hB : CentredPastWindowCoordBoundStatementGen'.{u} E n)
    (hL : CentredPastWindowLocalLimitStatementGen.{u} E n)
    (hH : CentredPastWindowLimitHeatStatementGen.{u} E n) :
    CentredPastWindowTiedLimitStatementGen.{u} E n := by
  intro _ hdim hn A X y s p B δ D h Y hent φ R C hlim a κ hκ
  obtain ⟨ξ, hξ, yinf, htie⟩ := centredPastWindowPointwiseGen_of_coordBound hB hdim hn A X y s
    p B δ D h Y hent φ R C hlim a κ hκ
  have htie' : ∀ θ : ℕ → ℕ, StrictMono θ → ∀ x ∈ R.flow.regularPart,
      (x.time : ℝ) ∈ Ioo a (-1 / 2) →
      CentredLimitPointTieAtGen C (fun m => (κ ∘ ξ) (θ m)) (x.time : ℝ) (fun l => yinf l x)
        x :=
    htie
  have hloc := hL hdim hn A X y s p B δ D h Y hent φ R C hlim a (κ ∘ ξ) (hκ.comp hξ)
    yinf htie'
  have hht := hH hdim hn A X y s p B δ D h Y hent φ R C hlim a (κ ∘ ξ) (hκ.comp hξ)
    yinf htie'
  have htol := h.pastLimitRow_tolerance_tendsto Y hent
  -- the identities on one nonempty chart slice of the window
  have key : ∀ (c : R.flow.RegularChart) (σ : ℝ) (hσ : σ ∈ c.times),
      σ ∈ Ioo a (-1 / 2) → Nonempty c.Carrier →
      ((∀ (j l : Fin (n - 2)) (q : c.Carrier), (c.metric σ).inner q
        (gradientFun (c.metric σ) (fun q' => yinf j (c.toSpaceTime (q', ⟨σ, hσ⟩))) q)
        (gradientFun (c.metric σ) (fun q' => yinf l (c.toSpaceTime (q', ⟨σ, hσ⟩))) q) =
          if j = l then 1 else 0) ∧
        (∀ (l : Fin (n - 2)) (q : c.Carrier),
          hessTensorAt (c.metric σ) (fun q' => yinf l (c.toSpaceTime (q', ⟨σ, hσ⟩))) q = 0) ∧
        ∀ l : Fin (n - 2), ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞
          (fun q' => yinf l (c.toSpaceTime (q', ⟨σ, hσ⟩)))) ∧
      (∀ (q : c.Carrier) (l : Fin (n - 2)),
        HasDerivAt (fun τ => c.chartValue (yinf l) τ q) 0 σ) := by
    intro c σ hσ hσw hne
    have hσ0 : σ < 0 := by linarith [hσw.2]
    have hσi : σ ∈ interior c.times := limitRow_mem_interior_times htol hlim c hσ hσ0 hne
    obtain ⟨q₀⟩ := hne
    have hcd : c.dim = n := (limitRow_chart_dim_eq htol hlim c q₀ hσ hσi hσ0).trans hdim
    have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim))) :=
      ⟨by rw [finrank_euclideanSpace_fin, hcd]; omega⟩
    obtain ⟨ε, hε, hsub, hsubw, Ψ, hsm, hagree, hslice⟩ := hloc c σ hσi hσw
    have hσε : σ ∈ Ioo (σ - ε) (σ + ε) := ⟨by linarith, by linarith⟩
    obtain ⟨Lc, ψ, hψ, hcl⟩ := hslice σ hσε
    have hden := centredBaseKernelFloorGen hdim hn A X y s p B δ D h Y hent φ R C hlim c σ hσ
      hσw.2 Lc
    have hL1 := (h.coordinateLimit_pastBaseSlice_iff Lc hden ψ _).2 hcl
    have hgr := strongSplittingSliceGram (E := E) (n - 2) A (h.pastSplitRow Y hent)
      (centredPoleCoordsGen B y s p) h.tol_tendsto (h.pastSplitRow_split Y hent) φ hlim.1
      (σ + 1 / 2) (by linarith [hσw.2]) c.dim c.Carrier (c.metric σ) (by omega)
      (h.pastBaseSlice Lc hden) ψ hψ _ hL1
    have hhe := strongSplittingSliceHessian_of_two_le (E := E) (k := n - 2) (by omega) A
      (h.pastSplitRow Y hent) (centredPoleCoordsGen B y s p) h.tol_tendsto
      (h.pastSplitRow_split Y hent) φ hlim.1 (σ + 1 / 2) (by linarith [hσw.2]) c.dim
      c.Carrier (c.metric σ) (by omega) (h.pastBaseSlice Lc hden) ψ hψ _ hL1
    have hfun : ∀ l, (fun q' => yinf l (c.toSpaceTime (q', ⟨σ, hσ⟩))) = fun q' => Ψ l q' σ :=
      fun l => funext fun q' => hagree σ hσ hσε l q'
    refine ⟨⟨fun j l q => ?_, fun l q => ?_, fun l => ?_⟩, fun q l => ?_⟩
    · rw [hfun j, hfun l]
      exact hgr j l q
    · rw [hfun l]
      exact hhe l q
    · rw [hfun l]
      exact hcl.1 l
    · have hd := hht c σ ε hε hsub hsubw Ψ hsm hagree σ hσε l q
      have hlap : sliceLaplacian c.metric σ (fun q' => Ψ l q' σ) q = 0 :=
        laplacian_eq_zero_of_hessTensorAt_eq_zero (c.metric σ) (hcl.1 l) q (hhe l q)
      rw [hlap] at hd
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hσε.1 hσε.2] with τ hτ
      rw [c.chartValue_of_mem _ (hsub (Ioo_subset_Icc_self hτ))]
      exact hagree τ _ hτ l q
  refine ⟨ξ, hξ, yinf, htie, ⟨?_, ?_, ?_⟩, fun l => ?_⟩
  · intro c σ hσ hσw
    by_cases hne : Nonempty c.Carrier
    · exact ⟨(key c σ hσ hσw hne).1.1, (key c σ hσ hσw hne).1.2.1⟩
    · exact ⟨fun _ _ q => (hne ⟨q⟩).elim, fun _ q => (hne ⟨q⟩).elim⟩
  · intro c σ hσi hσw q l
    exact (key c σ (interior_subset hσi) hσw ⟨q⟩).2 q l
  · intro c σ hσ hσw l
    by_cases hne : Nonempty c.Carrier
    · exact (key c σ hσ hσw hne).1.2.2 l
    · exact fun q => (hne ⟨q⟩).elim
  · -- continuity through the open embedding of a chart at an interior time
    rintro x ⟨⟨c, hcn, ⟨q, σ⟩, hq⟩, hxw⟩
    have hσ : (σ : ℝ) = x.time := congrArg (fun z : R.flow.SpaceTime => (z.time : ℝ)) hq
    have hσw : (σ : ℝ) ∈ Ioo a (-1 / 2) := hσ ▸ hxw
    have hσi : (σ : ℝ) ∈ interior c.times := by
      rw [mem_interior_iff_mem_nhds, hσ]
      have hRn : ∀ t : ℝ, t < 0 → R.times ∈ 𝓝 t := fun t ht => by
        rw [hlim.2.1]
        exact Iic_mem_nhds ht
      rw [nhdsWithin_eq_nhds.2 (hRn _ (by linarith [hxw.2]))] at hcn
      exact hcn
    obtain ⟨ε, hε, -, -, Ψ, hsm, hagree, -⟩ := hloc c σ hσi hσw
    have hσε : (σ : ℝ) ∈ Ioo ((σ : ℝ) - ε) ((σ : ℝ) + ε) := ⟨by linarith, by linarith⟩
    have hΨc : ContinuousAt (Function.uncurry (Ψ l)) (q, (σ : ℝ)) :=
      ((hsm l).contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
        ⟨mem_univ _, hσε⟩)).continuousAt
    have hpr : Continuous fun r : c.Carrier × c.times => (r.1, (r.2 : ℝ)) :=
      continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
    have h1 : ContinuousAt (Function.uncurry (Ψ l) ∘
        fun r : c.Carrier × c.times => (r.1, (r.2 : ℝ))) (q, σ) :=
      hΨc.comp_of_eq hpr.continuousAt rfl
    have h2 : ContinuousAt (yinf l ∘ c.toSpaceTime) (q, σ) := by
      refine h1.congr ?_
      have hU : {r : c.Carrier × c.times | (r.2 : ℝ) ∈ Ioo ((σ : ℝ) - ε) ((σ : ℝ) + ε)} ∈
          𝓝 (q, σ) :=
        (isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_snd)).mem_nhds hσε
      filter_upwards [hU] with r hr
      exact (hagree r.2 r.2.2 hr l r.1).symm
    have h3 := (c.isOpenEmbedding_toSpaceTime.continuousAt_iff).1 h2
    rw [hq] at h3
    exact h3.continuousWithinAt

end RicciFlow.Bamler.Structure
