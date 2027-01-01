/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitWindowCoordinateGenProof
import RicciFlow.Bamler.Structure.CentredBaseKernelFloorLimit
import RicciFlow.Bamler.Structure.CentredLimitBaseKernelPositive

/-! # Child (D-Gen), the base-kernel floor in dimension `n`, split at the limit level

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7100–7131 (`SYNChangeBaseConv` at line 7123); Bamler II, arXiv:2008.09298v2, Theorems 6.40 and
9.31, `Prop_supp_XX`.

Target: `CentredBaseKernelFloorStatementGen E n` (`CentredLimitWindowCoordinateGenProof.lean`,
job J123). The `n = 4` statement `CentredBaseKernelFloorStatement` is proved by
`centredBaseKernelFloor` (`CentredLimitCentreChartClosed.lean:32`) through
`centredBaseKernelFloor_of_open` (`CentredBaseKernelFloorAssembled.lean:44`), whose top node is
the limit-level glue `centredBaseKernelFloor_of_limitChildren`
(`CentredBaseKernelFloorLimit.lean:338`). That glue (sub-subsequence principle plus a compact
floor) is dimension-free; it is ported here line for line as
`centredBaseKernelFloorGen_of_children`, with `CentredSplitRowsGen n (fiberFloorGen (n - 2))`
for the `n = 4` bundle, row times `sᵢ` for `(zᵢ).time`, and `c₀.dim = n` for `c₀.dim = 4`.

**Why not an adapter.** Every node of the `n = 4` tree is stated over `CentredPastRows`, whose
premise carries `e : E ≃L[ℝ] ℝ⁴`, `Fin 2` coordinates and a two-scalar fiber `z`; no
`CentredPastRows` can be built from `CentredSplitRowsGen n` when `n ≠ 4`. The conclusions and
the read objects (`pastPoleSource`, `pastLimitRow`) agree with the `n = 4` ones definitionally
up to `sᵢ = (zᵢ).time`, so each child below is a statement-level port.

**Four children**, one per `n = 4` binder of `centredBaseKernelFloor_of_limitChildren`:

* (α-Gen) `CentredPoleChartSubconvergeStatementGen`: port of `CentredPoleChartSubconvergeStatement`
  (`CentredBaseKernelFloorLimit.lean:97`), proved at `n = 4` by
  `centredPoleChartSubconverge_of_chart centredLimitCentreChart`;
* (BP-Gen) `CentredRepointedKernelPointLimitStatementGen`: port of
  `CentredRepointedKernelPointLimitStatement` (`:156`), proved at `n = 4` by
  `centredRepointedKernelPointLimit_of_density repointedKernelDensityPointLimit`;
* (β-Gen) `CentredBaseKernelLimitConvergenceStatementGen`: port of
  `CentredBaseKernelLimitConvergenceStatement` (`:211`, an implication from BP), proved at
  `n = 4` by `centredBaseKernelLimitConvergence_of_children` over the chart identification and
  `centredBaseKernelTimeEquicontinuity`;
* (γ-Gen) `CentredLimitBaseKernelPositiveStatementGen`: port of
  `CentredLimitBaseKernelPositiveStatement` (`:273`), **proved here**
  (`centredLimitBaseKernelPositiveGen`, port of `centredLimitBaseKernelPositive`,
  `CentredLimitBaseKernelPositive.lean:194`).

`centredBaseKernelFloorGen_of_open` closes (D-Gen) over (α-Gen), (BP-Gen) and (β-Gen).

The glue lemmas `exists_eventually_of_subseq` and `exists_floor_of_continuousOn_pos` and the
vocabulary `IsBaseKernelChartDensity`, `CentredLimitPointsConverge` are reused unchanged.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

/-- **(α-Gen) The centres subconverge to a regular chart point, along every subsequence**, in
dimension `n`. Port of `CentredPoleChartSubconvergeStatement`
(`CentredBaseKernelFloorLimit.lean:97`), with `c₀.dim = n`.

*`n = 4` counterpart:* PROVED, `centredPoleChartSubconverge_of_chart centredLimitCentreChart`
(`CentredBaseKernelFloorLimit.lean:121`, 20 lines, over the Harnack floor
`limitRow_centre_floor`, `CentredLimitCentreSubconvergeProof.lean:176`, and the centre chart
`centredLimitCentreChart`, `CentredLimitCentreChartClosed.lean:28`, over
`centredLimitSmoothNbhd`, 414 lines, and `centredLimitCentreForwardSurvival`).

*Why true.* `r_Rm(pᵢ, sᵢ) ≥ 1` and the diagonal Harnack bound give one regular-scale floor at
every centre (age `1/2`), so `limitRowRegularScaleSubconverge'` (any dimension) extracts a
within-`C` limit `x∞` along every subsequence; `SYNConvParabNbhd` makes a two-sided parabolic
neighbourhood of `x∞` unscathed on `(-3/2, 0)`, which is a regular chart of dimension
`finrank E = n` (`limitRowStarDim`). *Paper check.* `n = 2, 3`: the argument never reads the
splitting maps or the fiber floor. -/
def CentredPoleChartSubconvergeStatementGen (E : Type uE) [NormedAddCommGroup E]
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
    ∀ κ : ℕ → ℕ, StrictMono κ → ∃ κ' : ℕ → ℕ, StrictMono κ' ∧
      ∃ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier) (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times),
        c₀.dim = n ∧ Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times ∧
        CentredLimitPointsConverge C (κ ∘ κ') (fun _ => -1 / 2) (fun j => p (φ (κ (κ' j))))
          (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩))

/-- **(BP-Gen) Change of basepoint at moving regular points**, in dimension `n`. Port of
`CentredRepointedKernelPointLimitStatement` (`CentredBaseKernelFloorLimit.lean:156`): along a
convergence `(pᵢ, sᵢ) → x∞ = c₀(q₀, -1/2)` within `C`, the base-pole kernels at row points
converging to a chart point `c'(y', τ)`, `τ < -1/2`, converge to any continuous chart density of
`ν_{x∞; τ}` at `y'`.

*`n = 4` counterpart:* PROVED,
`centredRepointedKernelPointLimit_of_density repointedKernelDensityPointLimit`
(`CentredRepointedKernelPointLimit.lean:136`, 149-line file;
`RepointedKernelDensityPointLimitChildren.lean:342`, 346-line file).

*Why true.* Bamler II Theorem 6.40 (ii) (change of basepoint) gives
`(𝒳ⁱ_{< sᵢ}, ν_{pᵢ,sᵢ}) → (R_{< -1/2}, ν_{x∞})` within `C`, and Theorem 9.31 (smooth
convergence on `ℛ`) gives pointwise convergence of the densities at regular points. Only
constants depend on `n`. *Paper check.* `n = 2, 3`: unchanged; no `Fin (n - 2)` object. -/
def CentredRepointedKernelPointLimitStatementGen (E : Type uE) [NormedAddCommGroup E]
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
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times),
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun j => p (φ (κ j)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∀ (c' : R.flow.RegularChart) (τ : ℝ) (hτ : τ ∈ c'.times)
      (hle : τ ≤ ((c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)).time : ℝ)), τ < -1 / 2 →
    ∀ v : c'.Carrier → ℝ,
      IsBaseKernelChartDensity R.flow (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) c' τ hτ hle v →
    ∀ κ' : ℕ → ℕ, StrictMono κ' → ∀ (x : ∀ j, (X (φ (κ (κ' j)))).data.M) (y' : c'.Carrier),
      CentredLimitPointsConverge C (κ ∘ κ') (fun _ => τ) x (c'.toSpaceTime (y', ⟨τ, hτ⟩)) →
      Tendsto (fun j => (h.pastPoleSource (φ (κ (κ' j)))).kernel (p (φ (κ (κ' j))))
          (s (φ (κ (κ' j)))) (x j) (s (φ (κ (κ' j))) + 1 / 2 + τ))
        atTop (𝓝 (v y'))

/-- **(β-Gen) The base-pole kernel converges on chart images, to a chart density of `ν_{x∞}`**,
in dimension `n`, over (BP-Gen) as an implication hypothesis. Port of
`CentredBaseKernelLimitConvergenceStatement` (`CentredBaseKernelFloorLimit.lean:211`), with
`c₀.dim = n` and chart time `t`.

*`n = 4` counterpart:* PROVED, `centredBaseKernelLimitConvergence_of_children`
(`CentredBaseKernelLimitConvergenceChildren.lean:252`, 326-line file) over
`centredBaseKernelChartIdentification_of_children`
(`CentredBaseKernelChartIdentificationChildren.lean:212`, 233-line file; slice identification
`centredBaseKernelChartSliceApprox` and local capture `centredBaseKernelChartLocalCapture`) and
`centredBaseKernelTimeEquicontinuity` (`CentredBaseKernelTimeEquicontinuityClosed.lean:47`).

*Why true.* (i) The chart points `Lc.chart i x` have `r_Rm ≥ r` and forward kernel `≥ c`, so
compactness of good row points (Theorem 9.31 setting) ties them, along a subsequence, to points
of `ℛ_t` within `C`; (ii) (BP-Gen) gives pointwise convergence at the moving points, upgraded to
uniform convergence on `K × [-η, η]` by time equicontinuity. *Paper check.* `n = 2, 3`:
unchanged (only `Lc`'s fields and row facts are read). -/
def CentredBaseKernelLimitConvergenceStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  CentredRepointedKernelPointLimitStatementGen.{u} E n →
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times),
    c₀.dim = n → Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times →
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun j => p (φ (κ j)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∀ (c : R.flow.RegularChart) (t : ℝ), t ∈ c.times → t < -1 / 2 →
    ∀ Lc : SliceConvergence (h.pastLimitRow Y hent) φ t (c.metric t),
    ∀ K : Set c.Carrier, IsCompact K →
    ∃ κ' : ℕ → ℕ, StrictMono κ' ∧ ∃ η : ℝ, 0 < η ∧ η < -(t + 1 / 2) ∧
    ∃ u : c.Carrier → ℝ → ℝ,
      ContinuousOn (fun q : c.Carrier × ℝ => u q.1 q.2) (K ×ˢ Icc (-η) η) ∧
      (∀ x ∈ K, ∀ σ ∈ Icc (-η) η, ∃ (c' : R.flow.RegularChart) (τ : ℝ) (hτ : τ ∈ c'.times)
        (hle : τ ≤ ((c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)).time : ℝ)) (y' : c'.Carrier)
        (v : c'.Carrier → ℝ), τ = t + σ ∧
        IsBaseKernelChartDensity R.flow (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) c' τ hτ hle v ∧
        u x σ = v y') ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ σ ∈ Icc (-η) η, ∀ x ∈ K,
        |(h.pastPoleSource (φ (κ (κ' j)))).kernel (p (φ (κ (κ' j))))
            (s (φ (κ (κ' j)))) (Lc.chart (κ (κ' j)) x)
            (s (φ (κ (κ' j))) + (t + 1 / 2) + σ) - u x σ| ≤ ε

/-- **(γ-Gen) Every continuous chart density of `ν_{x∞; τ}`, `τ < -1/2`, is positive**, in
dimension `n`. Port of `CentredLimitBaseKernelPositiveStatement`
(`CentredBaseKernelFloorLimit.lean:273`), with `c₀.dim = n`.

*`n = 4` counterpart:* PROVED, `centredLimitBaseKernelPositive`
(`CentredLimitBaseKernelPositive.lean:194`, 197-line file).

*Why true.* Full support `supp ν_{x∞;τ} = R_τ` (Bamler II `Prop_supp_XX`, the pair field
`fullSupport`) and the strong maximum principle for the conjugate heat equation on the chart;
the density is determined by the measure. Neither step reads the dimension. *Paper check.*
`n = 2, 3`: unchanged; the conclusion reads only `R`. -/
def CentredLimitBaseKernelPositiveStatementGen (E : Type uE) [NormedAddCommGroup E]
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
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times),
    c₀.dim = n → Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times →
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun j => p (φ (κ j)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∀ (c' : R.flow.RegularChart) (τ : ℝ) (hτ : τ ∈ c'.times)
      (hle : τ ≤ ((c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)).time : ℝ)), τ < -1 / 2 →
    ∀ v : c'.Carrier → ℝ,
      IsBaseKernelChartDensity R.flow (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) c' τ hτ hle v →
      ∀ y' : c'.Carrier, 0 < v y'

/-- **(γ-Gen), proved.** Line-for-line port of `centredLimitChartKernelPositive` and
`centredLimitBaseKernelPositive_of_children` (`CentredLimitBaseKernelPositive.lean:133, 160`):
the rows enter only through `limitRowChartTimesNhd` for `h.pastLimitRow`; the rest is the
limit-level strong maximum principle and full support (`limitPairKernelFullSupport`). -/
theorem centredLimitBaseKernelPositiveGen {n : ℕ} :
    CentredLimitBaseKernelPositiveStatementGen.{u} E n := by
  intro _ _ _ A X y s p B δ D h Y hent φ R C hlim _ _ c₀ q₀ hq₀ _ _ _
    c' t ht _ ht2 v hv y'
  set x := c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩) with hx
  have htx : t < x.time := ht2
  have hR : R.times = Iic 0 := hlim.2.1
  have hI : R.times.OrdConnected := by rw [hR]; exact ordConnected_Iic
  have hIl : ∀ τ ∈ R.times, ∃ s ∈ R.times, s < τ := by
    intro τ hτ
    refine ⟨τ - 1, ?_, by linarith⟩
    rw [hR] at hτ ⊢
    exact (show τ - 1 ≤ 0 by linarith [show τ ≤ 0 from hτ])
  have hnhd : c'.times ∈ 𝓝[R.times] t :=
    limitRowChartTimesNhd (E := E) Y (h.pastLimitRow Y hent)
      (h.pastLimitRow_tolerance_tendsto Y hent) φ R C hlim c' t ht (by linarith) ⟨y'⟩
  have hs : t ∈ c'.openTimes := ⟨ht, hnhd⟩
  have hy : c'.toSpaceTime (y', ⟨t, hs.1⟩) ∈ R.flow.regularPart :=
    c'.isRegularPoint (y', ⟨t, hs.1⟩) hs.2
  have hpos : 0 < R.flow.regularPartHeatKernel x (c'.toSpaceTime (y', ⟨t, hs.1⟩)) := by
    rw [_root_.Bamler.MetricFlow.regularPartHeatKernel_pos_iff_mem_sliceSupport hI hIl hy htx,
      _root_.Bamler.MetricFlow.sliceSupport_eq_kernel_support R.flow _ x.time htx x.point,
      limitPairKernelFullSupport R x _ htx]
    exact mem_univ _
  obtain ⟨hvc, hvμ⟩ := hv
  have hwμ : Measure.comap (c'.slice ⟨t, hs.1⟩)
        (R.flow.kernel ⟨t, c'.times_subset hs.1⟩ x.time htx.le x.point) =
      (riemannianVolumeMeasure (𝓡 c'.dim) c'.Carrier (c'.metric t)).withDensity
        fun q => ENNReal.ofReal (max (v q) 0) := by
    have hfun : (fun q => ENNReal.ofReal (max (v q) 0)) = fun q => ENNReal.ofReal (v q) :=
      funext fun q => by rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
    rw [hfun]
    exact hvμ
  have heq := _root_.Bamler.MetricFlow.eq_regularPartHeatKernel_of_comap_eq_withDensity hI hIl
    c' x hs htx (hvc.max continuous_const) (fun q => le_max_right _ _) hwμ y'
  rw [← heq] at hpos
  rcases lt_or_ge 0 (v y') with h0 | h0
  · exact h0
  · rw [max_eq_right h0] at hpos
    exact absurd hpos (lt_irrefl 0)

/-! ## The closure -/

/-- **(D-Gen) over its four children.** Line-for-line port of
`centredBaseKernelFloor_of_limitChildren` (`CentredBaseKernelFloorLimit.lean:338`): (α-Gen)
gives the pole limit along every subsequence, (β-Gen) over (BP-Gen) the kernel convergence,
(γ-Gen) the positivity, and the sub-subsequence principle with a compact floor glues. -/
theorem centredBaseKernelFloorGen_of_children {n : ℕ}
    (hα : CentredPoleChartSubconvergeStatementGen.{u} E n)
    (hBP : CentredRepointedKernelPointLimitStatementGen.{u} E n)
    (hβ : CentredBaseKernelLimitConvergenceStatementGen.{u} E n)
    (hγ : CentredLimitBaseKernelPositiveStatementGen.{u} E n) :
    CentredBaseKernelFloorStatementGen.{u} E n := by
  intro _ hdim hn A X y s p B δ D h Y hent φ R C hlim c t ht ht' Lc K hK
  refine exists_eventually_of_subseq
    (P := fun i η m => ∀ σ ∈ Icc (-η) η, ∀ x ∈ K,
      m ≤ (h.pastPoleSource (φ i)).kernel (p (φ i)) (s (φ i)) (Lc.chart i x)
        (s (φ i) + (t + 1 / 2) + σ)) ?_ ?_
  · intro i η η' m m' hη hm hP σ hσ x hx
    exact hm.trans (hP σ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ x hx)
  intro κ₀ hκ₀
  obtain ⟨κ₁, hκ₁, c₀, q₀, hq₀, hd, hc₀, hconv⟩ :=
    hα hdim hn A X y s p B δ D h Y hent φ R C hlim κ₀ hκ₀
  obtain ⟨κ₂, hκ₂, η, hη, hηt, u, hu, hid, hcv⟩ :=
    hβ hBP hdim hn A X y s p B δ D h Y hent φ R C hlim (κ₀ ∘ κ₁) (hκ₀.comp hκ₁)
      c₀ q₀ hq₀ hd hc₀ hconv c t ht ht' Lc K hK
  have hpos : ∀ q ∈ K ×ˢ Icc (-η) η, 0 < u q.1 q.2 := by
    rintro ⟨x, σ⟩ ⟨hx, hσ⟩
    obtain ⟨c', τ, hτ, hle, y', v, hτσ, hv, heq⟩ := hid x hx σ hσ
    rw [heq]
    exact hγ hdim hn A X y s p B δ D h Y hent φ R C hlim (κ₀ ∘ κ₁) (hκ₀.comp hκ₁)
      c₀ q₀ hq₀ hd hc₀ hconv c' τ hτ hle (by rw [hτσ]; linarith [hσ.2]) v hv y'
  obtain ⟨m, hm, hmu⟩ := exists_floor_of_continuousOn_pos (hK.prod isCompact_Icc) hu hpos
  refine ⟨fun j => κ₁ (κ₂ j), hκ₁.comp hκ₂, η, hη, m, hm, ?_⟩
  filter_upwards [hcv m hm] with j hj σ hσ x hx
  have h1 := hj σ hσ x hx
  have h2 := hmu (x, σ) ⟨hx, hσ⟩
  have h3 := (abs_le.mp h1).1
  simp only [Function.comp_apply] at h1 h2 h3 ⊢
  linarith

/-- **(D-Gen) over its three open children**, (γ-Gen) being proved. -/
theorem centredBaseKernelFloorGen_of_open {n : ℕ}
    (hα : CentredPoleChartSubconvergeStatementGen.{u} E n)
    (hBP : CentredRepointedKernelPointLimitStatementGen.{u} E n)
    (hβ : CentredBaseKernelLimitConvergenceStatementGen.{u} E n) :
    CentredBaseKernelFloorStatementGen.{u} E n :=
  centredBaseKernelFloorGen_of_children hα hBP hβ centredLimitBaseKernelPositiveGen

/-- **(α1′-Gen) over the three open children of (D-Gen).** Composition with J123's
`centredLimitWindowCoordinateGen'_of_children`. -/
theorem centredLimitWindowCoordinateGen'_of_floorChildren {n : ℕ}
    (hα : CentredPoleChartSubconvergeStatementGen.{u} E n)
    (hBP : CentredRepointedKernelPointLimitStatementGen.{u} E n)
    (hβ : CentredBaseKernelLimitConvergenceStatementGen.{u} E n) :
    CentredLimitWindowCoordinateStatementGen'.{u} E n :=
  centredLimitWindowCoordinateGen'_of_children (centredBaseKernelFloorGen_of_open hα hBP hβ)

end RicciFlow.Bamler.Structure
