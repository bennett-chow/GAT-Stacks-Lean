/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitCentreChartProof
import RicciFlow.Bamler.Structure.CentredLimitFiberSurvivalChildren

/-! # Child 7a-5, the half-radius chart, over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, line 7142;
Bamler II (`synthflow31-arxiv-2.tex`) `SYNConvParabNbhd` = Theorem 9.58 (journal Theorem 9.24,
`Thm_conv_parab_nbhd`). Units as in `CentredLimitFiberSurvivalChildren.lean`: row time `zᵢ` is
shifted time `-1/2`, the pole slice is shifted time `0`.

`centredLimitHalfRadiusChart_of_children` proves the frozen `CentredLimitHalfRadiusChartStatement`
(child 7a-5) from two children, both stated in the open time restriction `R|J`,
`J = (-3/4, -1/4)` (Lane A's caution: `IsUnscathed` in `R` itself is never asked):

1. `CentredLimitHalfRadiusSmoothNbhdStatement` (Theorem 9.58 at each radius `r' < 1/2`): the limit
   `x` of the row points is a regular point `x'` of `R|J`, and for every `r' ∈ (0, 1/2)` some
   height `T' ∈ (0, r'²]` has `P°(x'; r', -r'², T')` unscathed in `R|J`, with death of `x'` at
   `t(x') + T'` when `T' < r'²`;
2. `CentredLimitHalfRadiusForwardSurvivalStatement` (line 7142, the survival of the fiber points
   until every time of the paper window `(-3/2, -1/2)`): the worldline of `x'` survives in the
   regular part of `R|J` to every time of `[-1/2, -1/4)`.

The assembly: child 2 excludes the death clause of child 1, so `P°(x'; r', -r'², r'²)` is unscathed
for every `r' < 1/2`; these cover `P(x'; 1/8, -10, 10) ∩ (R|J)`, which is therefore unscathed. The
generic open-window chart `exists_regularChart_of_isUnscathed_restrict_Ioo` (proved here, no rows;
the window version of Lane A's `exists_regularChart_of_isUnscathed_restrict`) realizes it as a
chart of `R` whose times contain `J`.

Margins (checked by hand). `r_Rm(xᵢ, zᵢ) ≥ 1/2` is two-sided: `|Rm| ≤ 4` on
`B(xᵢ, 1/2) × [zᵢ - 1/4, zᵢ + 1/4]`, shifted `[-3/4, -1/4]`, inside the regular window
`[zᵢ - δᵢ⁻¹, zᵢ + 100]` and strictly below the pole slice `0`. Theorem 9.58 at radius `r' < 1/2`
uses the box `(-1/2 - r'², -1/2 + r'²) ⊂ J`; the union over `r' ↗ 1/2` is `J`. No closed-end
survival at `-3/4` or `-1/4` is asked.

Neither child takes `hCharts`, Prop 17.3, a Cor 17.2 frontier, `Unif`, `hOther`, `hBoot`, a Nash
transfer, `NoncollapsedRFLimit*`, `ℛ = ℛ*`, `Box210NullEvery`, fixed-time nullity,
`CentredPastRadiusFloorStatement`, `CentredPastWindowCurvatureBoundStatement`,
`CentredPastEnlarged*` or `CentredPastCurvatureDecayStatement`. Their binders are those of the
frozen statement plus `J ⊆ R.times` and the compatibility of the regular charts of `R|J`, both
discharged in the assembly.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The generic open-window chart (proved, no rows) -/

/-- An open interval `(a, b)`, `a < b`, has two points. -/
theorem Ioo_nontrivial_of_lt {a b : ℝ} (hab : a < b) : (Ioo a b).Nontrivial :=
  ⟨(2 * a + b) / 3, ⟨by linarith, by linarith⟩, (a + 2 * b) / 3, ⟨by linarith, by linarith⟩,
    by intro h; linarith⟩

/-- The half-radius window `J = (-3/4, -1/4)` has two points. -/
theorem halfRadiusWindow_nontrivial : (Ioo (-3 / 4 : ℝ) (-1 / 4)).Nontrivial :=
  Ioo_nontrivial_of_lt (by norm_num)

/-- **The generic open-window chart, for any window `(a, b)` of length `≤ 10`** (no rows). If the
restriction `F|J`, `J = (a, b)`, has an unscathed `P(x; A, -10, 10)` at a regular point `x`
(`A > 0`), then some regular chart of `F` passes through `x` at the time of `x`, and its times
contain all of `J`: `unscathedChartRealizationK` in `F|J`, lifted to `F` by
`RegularChart.liftTimeRestrictionOfLeftAccumulation`. The case `(a, b) = (-3/2, 0)` is Lane A's
`exists_regularChart_of_isUnscathed_restrict`. -/
theorem exists_regularChart_of_isUnscathed_restrict_Ioo {I : Set ℝ} (F : MetricFlow.{u} I)
    {a b : ℝ} (hab : a < b) (hlen : b - a ≤ 10) (hJ : Ioo a b ⊆ I)
    (hcompat : ∀ c d : (F.restrict hJ).RegularChart,
      c.toRegularPartChart.Compatible d.toRegularPartChart)
    (x : (F.restrict hJ).regularPart) {A : ℝ} (hA : 0 < A)
    (hU : ((F.restrict hJ).regularPartSpacetime ordConnected_Ioo (Ioo_nontrivial_of_lt hab)
      hcompat).IsUnscathed x A 10 10) :
    ∃ (c : F.RegularChart) (y : c.Carrier)
      (ht : (((x : (F.restrict hJ).SpaceTime).time : ℝ)) ∈ c.times),
      Ioo a b ⊆ c.times ∧
        c.toSpaceTime (y, ⟨_, ht⟩) =
          (F.restrictSpaceTimeEquiv hJ (x : (F.restrict hJ).SpaceTime)).val := by
  obtain ⟨ψ, y, hψ⟩ := MetricFlow.unscathedChartRealizationK (F.restrict hJ) ordConnected_Ioo
    (Ioo_nontrivial_of_lt hab) hcompat x A 10 10 hA hU
  have hopen : IsOpen (Subtype.val ⁻¹' Ioo a b : Set I) :=
    isOpen_Ioo.preimage continuous_subtype_val
  have hleft : ∀ t : Ioo a b, MetricFlow.IsLeftAccumulationTime (Ioo a b) t := by
    intro t
    have h1 : a < t := t.2.1
    have h2 : (t : ℝ) < b := t.2.2
    refine MetricFlow.isLeftAccumulationTime_of_ordConnected ordConnected_Ioo t
      ⟨⟨(a + t) / 2, ⟨by linarith, by linarith⟩⟩, ?_⟩
    exact show (a + t) / 2 < (t : ℝ) by linarith
  refine ⟨ψ.liftTimeRestrictionOfLeftAccumulation hopen hleft, y, hψ.time_mem, ?_, ?_⟩
  · intro s hs
    have hx1 : a < ((x : (F.restrict hJ).SpaceTime).time : ℝ) :=
      (x : (F.restrict hJ).SpaceTime).time.2.1
    have hx2 : (((x : (F.restrict hJ).SpaceTime).time : ℝ)) < b :=
      (x : (F.restrict hJ).SpaceTime).time.2.2
    exact hψ.window ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, hs⟩
  · exact congrArg (fun w => (F.restrictSpaceTimeEquiv hJ w).val) hψ.apply_eq

/-! ## The children -/

/-- **Child 7a-5a: Theorem 9.58 at every radius `r' < 1/2`, in `R|J`** (Bamler III line 7142;
Bamler II `SYNConvParabNbhd`, Theorem 9.58 = journal Theorem 9.24, `thm924`). Along every
`𝔽`-limit `(φ, R, C)` of the centred limit rows, every subsequence `σ`, and every within-`C` limit
`x` of row points `xᵢ` with `r_Rm(xᵢ, zᵢ) ≥ 1/2`: in the restriction `R|J`, `J = (-3/4, -1/4)`,
`x` is a regular point `x'`, and for every `r' ∈ (0, 1/2)` there is `T' ∈ (0, r'²]` with
`P°(x'; r', -r'², T')` unscathed and, if `T' < r'²`, `x'` not surviving to `t(x') + T'`.

*Why true (route).* For `r' < 1/2` the rows have `r_Rm(xᵢ, zᵢ) > r'`, so
(`Lem1516gRowGeometryStatement`, proved as `lem1516gRowGeometry`, for the window rows
`limitRowWindowNashSupportRow'`) `P°(xᵢ; r', -r'², r'²)` is unscathed with `|Rm| ≤ r'⁻²` and a
volume floor. `lem1516g_finite` (Theorem 9.24, `thm924`) on a far window `(a, 0)` of the tail of
`φ ∘ σ` gives `T'` and the death clause at the centre (which lies in `P°`); both pass to `R` by
`sharp924_isOpenUnscathed_of_restrict` / `sharp924_death_of_restrict` and back down to `R|J`
by `isExtendedOpenUnscathed_restrictRegularPart_iff` and `survivalTimes_restrictRegularPart`,
since `(-1/2 - r'², -1/2 + T') ⊂ J`. The template is
`thm1560SlabRadiusFiniteUnscathed_of_rowGeometry`, with the window family taken to be the given
`xᵢ` along `σ`. Size: 250–400.

*Refute verdict.* Not vacuous (the centres, `r_Rm(pᵢ, zᵢ) ≥ 1`). The death clause is the exact
alternative of Theorem 9.58 (`t(x') + T' < -1/4 < sup` of the limit times), not an assumption.
Junk values: none; the radius is read at row time `zᵢ` in the full source. -/
def CentredLimitHalfRadiusSmoothNbhdStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C →
    ∀ σ : ℕ → ℕ, StrictMono σ → ∀ xs : ∀ n, (X (φ (σ n))).data.M,
    (∀ n, ENNReal.ofReal (1 / 2) ≤ curvatureRadius (X (φ (σ n))).data.S (xs n) (z (φ (σ n))).time) →
    ∀ x : R.flow.SpaceTime, CentredLimitPointsConverge C σ (fun _ => -1 / 2) xs x →
    ∀ (hJ : Ioo (-3 / 4 : ℝ) (-1 / 4) ⊆ R.times)
      (hcompat : ∀ c d : (R.flow.restrict hJ).RegularChart,
        c.toRegularPartChart.Compatible d.toRegularPartChart),
    ∃ x' : (R.flow.restrict hJ).regularPart,
      (R.flow.restrictSpaceTimeEquiv hJ (x' : (R.flow.restrict hJ).SpaceTime)).val = x ∧
      ∀ r' : ℝ, 0 < r' → r' < 1 / 2 → ∃ T' : ℝ, 0 < T' ∧ T' ≤ r' ^ 2 ∧
        ((R.flow.restrict hJ).regularPartSpacetime ordConnected_Ioo halfRadiusWindow_nontrivial
          hcompat).IsOpenUnscathed x' r' (r' ^ 2) T' ∧
        (T' < r' ^ 2 → ((((x' : (R.flow.restrict hJ).SpaceTime).time : ℝ)) + T') ∉
          ((R.flow.restrict hJ).regularPartSpacetime ordConnected_Ioo halfRadiusWindow_nontrivial
            hcompat).survivalTimes x')

/-- **Child 7a-5b: forward survival of the limit point on `[-1/2, -1/4)`** (Bamler III line 7142:
"every point of `Σ⁰_∞` survives within `ℛ` until any time of `(-3/2, -1/2)`", by Assumption (v)
passed to the limit and Bamler II `SYNChangeBaseConv`, Theorem 6.40). Along every `𝔽`-limit of
the centred limit rows, every subsequence `σ`, and every within-`C` limit `x` of row points `xᵢ`
with `r_Rm(xᵢ, zᵢ) ≥ 1/2`: every regular point `x'` of `R|J` over `x` survives in the regular
part of `R|J` to every time `s ∈ [-1/2, -1/4)`.

*Why true (route).* This is the exclusion of the death alternative of Theorem 9.58 (b) on the
forward half of the box. The rows are smooth on `B(xᵢ, 1/2) × [zᵢ, zᵢ + 1/4]` with `|Rm| ≤ 4`, so
the points `xᵢ(zᵢ + s')`, `s' < 1/4`, of their worldlines have conjugate heat kernels within
bounded `W₁`-distance of those of `xᵢ` (Bamler I, `HKCenterConstantRmBound`); by Bamler II
Theorem 6.45 / 6.49 they subconverge within `C`, and by `SYNChangeBaseConv` and the smooth
convergence on `ℛ` the limits form the forward worldline of `x` in `ℛ`. Equivalently, the limit
density `v'` of the pole kernel on the smooth limit box stays positive (Gaussian lower bound at
bounded distance and age `≥ 1/4` from the pole), so Theorem 9.58 (b) cannot occur. Next split:
(i) existence of within-`C` limits of `xᵢ(zᵢ + s')`; (ii) identification with the worldline of
`x` in `ℛ`. Size: 300–450 including the split.

*Refute verdict.* Not vacuous (the centres). Only the half-open `[-1/2, -1/4)` is asked, strictly
inside the curvature box and strictly before the pole slice `0`. A general regular limit point can
die forward (Theorem 9.58 (a)); the hypothesis `r_Rm(xᵢ, zᵢ) ≥ 1/2` on the whole sequence is what
excludes it here, as in the paper. Junk values: none. -/
def CentredLimitHalfRadiusForwardSurvivalStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C →
    ∀ σ : ℕ → ℕ, StrictMono σ → ∀ xs : ∀ n, (X (φ (σ n))).data.M,
    (∀ n, ENNReal.ofReal (1 / 2) ≤ curvatureRadius (X (φ (σ n))).data.S (xs n) (z (φ (σ n))).time) →
    ∀ x : R.flow.SpaceTime, CentredLimitPointsConverge C σ (fun _ => -1 / 2) xs x →
    ∀ (hJ : Ioo (-3 / 4 : ℝ) (-1 / 4) ⊆ R.times)
      (hcompat : ∀ c d : (R.flow.restrict hJ).RegularChart,
        c.toRegularPartChart.Compatible d.toRegularPartChart)
      (x' : (R.flow.restrict hJ).regularPart),
      (R.flow.restrictSpaceTimeEquiv hJ (x' : (R.flow.restrict hJ).SpaceTime)).val = x →
      ∀ s : ℝ, -1 / 2 ≤ s → s < -1 / 4 →
        s ∈ ((R.flow.restrict hJ).regularPartSpacetime ordConnected_Ioo
          halfRadiusWindow_nontrivial hcompat).survivalTimes x'

/-! ## The assembly -/

/-- **Child 7a-5 (`CentredLimitHalfRadiusChartStatement`) over its two children.** Child 1 gives
the regular point `x'` of `R|J` over `x` and the Theorem 9.58 heights; child 2 excludes their
death clause, so `P°(x'; r', -r'², r'²)` is unscathed for every `r' < 1/2`. For `s ∈ J` the radius
`r' = √((|s + 1/2| + 1/4)/2) ∈ (1/8, 1/2)` has `|s + 1/2| < r'²`, so every point of
`B(x', 1/8)` survives to `s`: `P(x'; 1/8, -10, 10)` is unscathed in `R|J`. The generic
open-window chart realizes it as a chart of `R` with times `⊇ J`, through `x` at time `-1/2`. -/
theorem centredLimitHalfRadiusChart_of_children
    (hS : CentredLimitHalfRadiusSmoothNbhdStatement.{u} E)
    (hF : CentredLimitHalfRadiusForwardSurvivalStatement.{u} E) :
    CentredLimitHalfRadiusChartStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim σ hσ xs hrad x hx
  have hR : R.times = Iic 0 := hlim.2.1
  have hJ : Ioo (-3 / 4 : ℝ) (-1 / 4) ⊆ R.times := by
    rw [hR]
    intro r hr
    exact (show r ≤ 0 by linarith [hr.2])
  have hcompat := restrict_regularCharts_compatible R.flow
    (hlim.2.2.2.1 (Iic 0) subset_rfl).concentrated hJ
  obtain ⟨x', hx'eq, hfin⟩ :=
    hS hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim σ hσ xs hrad x hx hJ hcompat
  have hsurv := hF hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim σ hσ xs hrad x hx hJ
    hcompat x' hx'eq
  set SJ := (R.flow.restrict hJ).regularPartSpacetime ordConnected_Ioo
    halfRadiusWindow_nontrivial hcompat with hSJ
  have htime : (((x' : (R.flow.restrict hJ).SpaceTime).time : ℝ)) = -1 / 2 := by
    have h1 : (((R.flow.restrictSpaceTimeEquiv hJ
        (x' : (R.flow.restrict hJ).SpaceTime)).val.time : ℝ)) = (x.time : ℝ) :=
      congrArg (fun v : R.flow.SpaceTime => (v.time : ℝ)) hx'eq
    exact h1.trans (centredLimitPointsConverge_time hx)
  have hSt : SJ.time x' = -1 / 2 := htime
  -- no death: the full heights
  have hfull : ∀ r' : ℝ, 0 < r' → r' < 1 / 2 → SJ.IsOpenUnscathed x' r' (r' ^ 2) (r' ^ 2) := by
    intro r' hr' hr'2
    obtain ⟨T', hT', hTr, hU, hd⟩ := hfin r' hr' hr'2
    rcases hTr.lt_or_eq with hlt | heq
    · exfalso
      have hr2 : r' ^ 2 < 1 / 4 := by nlinarith
      exact hd hlt (hsurv _ (by rw [htime]; linarith) (by rw [htime]; linarith))
    · exact heq ▸ hU
  have hU : SJ.IsUnscathed x' (1 / 8) 10 10 := by
    refine ⟨(hfull (1 / 4) (by norm_num) (by norm_num)).1 (1 / 8) (by norm_num), ?_⟩
    intro q hq s hs
    have hsJ : s ∈ Ioo (-3 / 4 : ℝ) (-1 / 4) := hs.2
    set d : ℝ := |s + 1 / 2| with hd
    have hd0 : 0 ≤ d := abs_nonneg _
    have hd1 : d < 1 / 4 := by
      rw [hd, abs_lt]
      constructor <;> linarith [hsJ.1, hsJ.2]
    set ρ : ℝ := (d + 1 / 4) / 2 with hρ
    have hρ0 : 0 ≤ ρ := by positivity
    have hsq : Real.sqrt ρ ^ 2 = ρ := Real.sq_sqrt hρ0
    have hr8 : 1 / 8 < Real.sqrt ρ := by
      rw [Real.lt_sqrt (by norm_num)]
      linarith
    have hr2 : Real.sqrt ρ < 1 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith
    have hH := hfull (Real.sqrt ρ) (by linarith) hr2
    refine hH.2 q (SJ.sliceBall_mono x' hr8.le hq) ⟨?_, hsJ⟩
    rw [hsq, hSt]
    have hs1 : -(s + 1 / 2) ≤ d := neg_le_abs _
    have hs2 : s + 1 / 2 ≤ d := le_abs_self _
    constructor <;> linarith
  obtain ⟨c, q, ht, hwin, heq⟩ := exists_regularChart_of_isUnscathed_restrict_Ioo R.flow
    (by norm_num) (by norm_num) hJ hcompat x' (by norm_num) hU
  have hq : (-1 / 2 : ℝ) ∈ c.times := by
    rw [← htime]
    exact ht
  refine ⟨c, q, hq, hwin, ?_⟩
  refine Eq.trans ?_ (heq.trans hx'eq)
  exact congrArg (fun s' => c.toSpaceTime (q, s')) (Subtype.ext htime.symm)

end RicciFlow.Bamler.Structure
