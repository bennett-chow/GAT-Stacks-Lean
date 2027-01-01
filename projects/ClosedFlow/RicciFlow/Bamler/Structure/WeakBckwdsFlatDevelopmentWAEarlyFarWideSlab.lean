/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsFlatDevelopmentWAEarlyFarCurv
import RicciFlow.Bamler.Structure.WideSlabChartRecentreProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevStaticConeLimitSplit
import RicciFlow.Bamler.Structure.WeakBckwdsDevWideSlabRowDriftFutureProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevWideSlabCentreExistsProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevWideSlabCentreLocateProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevNoExpansionCurvPastWideKernelW1Proof
import RicciFlow.Bamler.Structure.WeakBckwdsDevWidePotentialRepair
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabRowsAlmostStaticProof
import RicciFlow.Bamler.Structure.LimitRowRadiusW1TransportRegularProof
import RicciFlow.Bamler.Structure.LimitRowsNoEarlyDeathKernelIntegralProof
import RicciFlow.Bamler.Structure.LimitRowStarDensityReproductionLowerProof
import RicciFlow.Bamler.Structure.WeakBckwdsFlatDevelopmentWAEarlyFarFarRow

/-! # (PW-S‴-s): the early-far copy of the wide-slab curvature hub (job J710)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_x_pp_no_expansion` (lines 7240–7290)
with `t* = T - 133`; Perelman, pseudolocality (§10 of arXiv:math/0211159).

Target: the hub of J702's three leaves (Rad‴-s), (Pot‴-s), (IG‴-s)
(`WeakBckwdsFlatDevelopmentWAEarlyFarCurv.lean`): (PW-S‴)
`WeakBckwdsDevNoExpansionCurvPastWideSlabEarlyStatement`, the frozen (PW-S)
`WeakBckwdsDevNoExpansionCurvPastWideSlabStatement`
(`WeakBckwdsDevNoExpansionCurvPastWideRadiusProof.lean:63`) with `x'` far at `T - 133` instead of
at `t`, from the ‴ producers (WC2‴), (D-K‴), (FX‴).

**Caveat check (J702).** The frozen route is `weakBckwdsDevNoExpansionCurvPastWideSlab_of_sweep
hWC hDrift weakBckwdsDevWideSlabCentreLocate` = `…WideSlab_of_children (S1) (S3)` with
(S1) = `…FlatCentre_of_children (C1) (F) (W)`, (F) = `…CentreFlat_of_children (WC) (RC)`,
(WC) = `…WorldlineChart_of_children (WC1) (WC2)`, (WC1) = `…WorldlinePoint_of_staticCone (FX)`,
(W) = `…CentreW1_of_drift`, (W-D) = `…CentreDrift_of_children (D-K) (D-R)`. Each closer passes
the far hypothesis on `x'` to its children; (S3), (C1), (RC), (D-R) are `x'`-free and proved.
So far-ness reaches only (FX) and (D-K) — with ONE exception: the frozen (WC2) has no far
hypothesis, but (WC2‴) asks in addition for the early separation
`A₀ ≤ weakBckwdsDevEarlyKernelSeparation X (T - 125) z` of the worldline point `z`. That is the
one direct use of `x'`'s far-ness, in the (WC‴) copy: `z` is an `H_n`-centre of
`ν_{x', T; T - 125}`, so `∫ d_{T-125}(z, ·) dν_{x'} ≤ √(125 H_n) ≤ C₁`, and the proved bridge
`weakBckwdsDevEarlyKernelSeparation_ge_of_earlyFar` (x' far at `T - 133`, `D ≥ 133`) gives
separation `≥ A - C₁ ≥ A₀`. The bridge `weakBckwdsDevKernelFar_of_earlier` is not needed.

Proved here, all copies with `x'` early far:

* (WC‴) `weakBckwdsDevWideSlabWorldlineChartEarly_of_producers`: (WC1) ∘ (FX‴), (WC2‴) with the
  separation above, the proved scalar bound (WC3) `weakBckwdsDevWideSlabScalarLower`;
* (F‴) `weakBckwdsDevWideSlabCentreFlatEarly_of_worldlineChartEarly`: over the proved (RC)
  `wideSlabChartRecentre` and `initialGeometryOfControlledChart`;
* (W‴) `weakBckwdsDevWideSlabCentreW1Early_of_centreCurvEarly`: (W) ∘ (W-D) over (D-K‴) and the
  proved (D-R) `weakBckwdsDevWideSlabRowDrift`;
* (S1‴) `weakBckwdsDevNoExpansionWideSlabFlatCentreEarly_of_children`: over the proved (C1)
  `weakBckwdsDevWideSlabCentreExists`;
* (PW-S‴) `weakBckwdsDevNoExpansionCurvPastWideSlabEarly_of_flatCentreEarly`: over the proved
  (S3) `weakBckwdsDevWideSlabCapture` and pseudolocality
  `ClosedUnitRicciSource.centre_curvature_le_of_initialGeometry_end`;
* (PW-S‴-s) `weakBckwdsDevNoExpansionCurvPastWideSlabEarlyOfProducers`;
* (PW-R‴) copy of the time transfer and (Rad‴-s)
  `weakBckwdsDevNoExpansionCurvPastRadiusEarlyOfProducers` (J702's leaf);
* (PW-W‴), (PW-P‴) copies over the proved (LR-W), slab-row and (LR-PF′) theorems, (PW-P‴-s)
  `weakBckwdsDevNoExpansionCurvPastWidePotentialEarlyOfProducers`, (Pot‴-s)
  `weakBckwdsDevNoExpansionCurvPastPotentialEarlyOfProducers` (J702's leaf) and (CapP‴-s)
  `weakBckwdsDevNoExpansionCapturePotentialEarlyOfProducers` (J709's leaf).

Nothing here uses hstar, `NashRow*`, `hessTensorAt`, `Box216BridgeTransport`, hDevWA, a spine
box, `d_s|ℛ = d_g`, a single-circle link or time-shift invariance. No frozen statement changes.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open RicciFlow.Geometry.ModelChange
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## Row-level helpers (copies of two private lemmas) -/

/-- An `H_n`-centre `z` of `ν_{x, T; s}` has `∫ d_s(z, ·) dν_{x, T; s} ≤ √(H_n (T - s))`. -/
private theorem integral_self_le_of_isHnCenter_pws (X : ClosedUnitRicciSource.{u} E)
    {s : ℝ} (has : X.kernelStart ≤ s) {x z : X.data.M}
    (hz : IsHnCenter X.data.S.base.metric X.kernel x X.time s z) :
    ∫ w, weakBckwdsDevDist X s z w
        ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time x s) ≤
      Real.sqrt (Hn (Module.finrank ℝ E) * (X.time - s)) := by
  have h1 := weakBckwdsDevDist_integral_le_of_isHnCenter X has (c := z) hz
  have h0 : weakBckwdsDevDist X s z z = 0 := by
    simp only [weakBckwdsDevDist, riemannianEDistOf_self, ENNReal.toReal_zero]
  rwa [h0, zero_add] at h1

/-- The scalar curvature is unchanged by the model change. -/
private theorem metricScalarAt_modelChanged_pws {M : Type u} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (p : ModelChanged E M) :
    metricScalarAt (modelChangedMetric g) p = metricScalarAt g (p : M) := by
  rw [modelChangedMetric, Diffeomorph.pullbackMetricCross_eq_localPullMetric]
  exact metricScalarAt_localPull g _ (modelChangeDiffeomorph E M).isLocalDiffeomorph p

/-! ## The ‴ statements -/

variable (E) in
/-- **(WC‴)** The frozen (WC) `WeakBckwdsDevWideSlabWorldlineChartStatement`
(`WeakBckwdsDevWideSlabCentreFlatSplit.lean:120`) with `x'` far at `T - 133` instead of at `t`.
Weaker than (WC) (`weakBckwdsDevKernelFar_of_earlier`). -/
def WeakBckwdsDevWideSlabWorldlineChartEarlyStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∃ C₁ : ℝ, ∀ η : ℝ, 0 < η → ∀ ρ : ℝ, 0 < ρ →
  ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) ((X i).time - 133) A (x' i) ∧
        ∀ j, y i j (X i).time (x' i) = 0) →
    ∀ᶠ k in atTop, ∃ z : (X (L.subsequence k)).data.M,
      (∫ w, weakBckwdsDevDist (X (L.subsequence k)) ((X (L.subsequence k)).time - 125) z w
        ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
          (X (L.subsequence k)).kernel (X (L.subsequence k)).time (x' (L.subsequence k))
          ((X (L.subsequence k)).time - 125))) ≤ C₁ ∧
      ∃ Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (𝓡 (Module.finrank ℝ E)) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (ModelChanged E (X (L.subsequence k)).data.M) ∞,
        Φ.source = Metric.ball 0 ρ ∧ Φ 0 = (z : ModelChanged E (X (L.subsequence k)).data.M) ∧
        ∀ τ ∈ Icc (120 : ℝ) 130,
          WideSlabChartControlled (X (L.subsequence k)) ((X (L.subsequence k)).time - τ) η Φ ∧
          ∀ w ∈ Φ.source, -η ≤ metricScalarAt (modelChangedMetric
            ((X (L.subsequence k)).data.S.base.metric ((X (L.subsequence k)).time - τ))) (Φ w)

variable (E) in
/-- **(F‴)** The frozen (F) `WeakBckwdsDevWideSlabCentreFlatStatement`
(`WeakBckwdsDevWideSlabFlatCentreSplit.lean:94`) with `x'` far at `T - 133` instead of at `t`. -/
def WeakBckwdsDevWideSlabCentreFlatEarlyStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ δ : ℝ, 0 < δ → ∀ r : ℝ, 0 < r →
  ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) ((X i).time - 133) A (x' i) ∧
        ∀ j, y i j (X i).time (x' i) = 0) →
    ∀ c : ∀ i, (X i).data.M,
    (∀ᶠ i in atTop, IsHnCenter (X i).data.S.base.metric (X i).kernel (x' i) (X i).time
      ((X i).time - 125) (c i)) →
    ∀ᶠ k in atTop, ∀ τ ∈ Icc (120 : ℝ) 130,
      RicciFlow.Pseudolocality.InitialGeometry
        (modelChangedMetric ((X (L.subsequence k)).data.S.base.metric
          ((X (L.subsequence k)).time - τ)))
        (c (L.subsequence k) : ModelChanged E (X (L.subsequence k)).data.M) r δ

variable (E) in
/-- **(W‴)** The frozen (W) `WeakBckwdsDevWideSlabCentreW1Statement`
(`WeakBckwdsDevWideSlabFlatCentreSplit.lean:136`) with `x'` far at `T - 133` instead of at `t`. -/
def WeakBckwdsDevWideSlabCentreW1EarlyStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∃ C₀ A₁ : ℝ, ∀ A : ℝ, A₁ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) ((X i).time - 133) A (x' i) ∧
        ∀ j, y i j (X i).time (x' i) = 0) →
    ∀ c : ∀ i, (X i).data.M,
    (∀ᶠ i in atTop, IsHnCenter (X i).data.S.base.metric (X i).kernel (x' i) (X i).time
      ((X i).time - 125) (c i)) →
    ∀ᶠ k in atTop, ∀ τ ∈ Icc (120 : ℝ) 130,
      ∫ w, weakBckwdsDevDist (X (L.subsequence k)) ((X (L.subsequence k)).time - τ)
          (c (L.subsequence k)) w
        ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
          (X (L.subsequence k)).kernel (X (L.subsequence k)).time (x' (L.subsequence k))
          ((X (L.subsequence k)).time - τ)) ≤ C₀

variable (E) in
/-- **(S1‴)** The frozen (S1) `WeakBckwdsDevNoExpansionWideSlabFlatCentreStatement`
(`WeakBckwdsDevNoExpansionCurvPastWideSlabSplit.lean:113`) with `x'` far at `T - 133` instead of
at `t`. -/
def WeakBckwdsDevNoExpansionWideSlabFlatCentreEarlyStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∃ C₀ : ℝ, ∀ δ : ℝ, 0 < δ → ∀ r : ℝ, 0 < r →
  ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) ((X i).time - 133) A (x' i) ∧
        ∀ j, y i j (X i).time (x' i) = 0) →
    ∃ c : ∀ i, (X i).data.M, ∀ᶠ k in atTop, ∀ τ ∈ Icc (120 : ℝ) 130,
      RicciFlow.Pseudolocality.InitialGeometry
        (modelChangedMetric ((X (L.subsequence k)).data.S.base.metric
          ((X (L.subsequence k)).time - τ)))
        (c (L.subsequence k) : ModelChanged E (X (L.subsequence k)).data.M) r δ ∧
      ∫ w, weakBckwdsDevDist (X (L.subsequence k)) ((X (L.subsequence k)).time - τ)
          (c (L.subsequence k)) w
        ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
          (X (L.subsequence k)).kernel (X (L.subsequence k)).time (x' (L.subsequence k))
          ((X (L.subsequence k)).time - τ)) ≤ C₀

variable (E) in
/-- **(PW-S‴)** The frozen (PW-S) `WeakBckwdsDevNoExpansionCurvPastWideSlabStatement`
(`WeakBckwdsDevNoExpansionCurvPastWideRadiusProof.lean:63`) with `x'` far at `T - 133` instead
of at `t`. Weaker than (PW-S) (`weakBckwdsDevKernelFar_of_earlier`). -/
def WeakBckwdsDevNoExpansionCurvPastWideSlabEarlyStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (_h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ ϱ : ℝ,
  ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) ((X i).time - 133) A (x' i) ∧
        ∀ j, y i j (X i).time (x' i) = 0) →
    ∃ K : ℝ, ∀ᶠ k in atTop,
      ∀ s ∈ Icc ((X (L.subsequence k)).time - 101) (X (L.subsequence k)).time,
      ∀ z : (X (L.subsequence k)).data.M,
        weakBckwdsDevDist (X (L.subsequence k)) (X (L.subsequence k)).time
          (x' (L.subsequence k)) z < 2 * ϱ →
        weakBckwdsDevRmNorm (X (L.subsequence k)) s z ≤ K

variable (E) in
/-- **(PW-S‴-s)** (PW-S‴) from the ‴ producers (WC2‴), (D-K‴), (FX‴). -/
def WeakBckwdsDevNoExpansionCurvPastWideSlabEarlyOfProducersStatement : Prop :=
  WeakBckwdsDevWideSlabFarChartEarlyStatement.{u} E →
    WeakBckwdsDevWideSlabCentreCurvEarlyStatement.{u} E →
    WeakBckwdsDevStaticConeFarKernelEarlyStatement.{u} E →
    WeakBckwdsDevNoExpansionCurvPastWideSlabEarlyStatement.{u} E

/-! ## (WC‴) from (FX‴) and (WC2‴) -/

/-- **(WC‴) from (WC2‴) and (FX‴).** Copy of `weakBckwdsDevWideSlabWorldlineChart_of_children
(weakBckwdsDevWideSlabWorldlinePoint_of_staticCone fx) wc2`: `z` an `H_n`-centre of
`ν_{x', T; T - 125}`, `C₁ = max B √(125 H_n)`; (WC2‴)'s extra hypothesis, the early separation of
`z` at `T - 125`, is `≥ A - C₁` by `weakBckwdsDevEarlyKernelSeparation_ge_of_earlyFar`. -/
theorem weakBckwdsDevWideSlabWorldlineChartEarly_of_producers
    (hWC2 : WeakBckwdsDevWideSlabFarChartEarlyStatement.{u} E)
    (hFX : WeakBckwdsDevStaticConeFarKernelEarlyStatement.{u} E) :
    WeakBckwdsDevWideSlabWorldlineChartEarlyStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL
  have hn : 0 < Module.finrank ℝ E := by rw [hdim]; omega
  set C : ℝ := Real.sqrt (Hn (Module.finrank ℝ E) * 125) with hC
  obtain ⟨B, A₁, h1⟩ := hFX n hdim h2n Y X D ε y U ψ hrows t ht L hL C
  refine ⟨max B C, fun η hη ρ hρ => ?_⟩
  obtain ⟨A₀, h2⟩ := hWC2 n hdim h2n Y X D ε y U ψ hrows t ht L hL (max B C) η hη ρ hρ
  refine ⟨max A₁ (2 * (|A₀| + |max B C|)), fun A hA R x' hx' => ?_⟩
  have hA1 : A₁ ≤ A := le_trans (le_max_left _ _) hA
  have hA2 : 2 * (|A₀| + |max B C|) ≤ A := le_trans (le_max_right _ _) hA
  have hB : B ≤ max B C := le_max_left _ _
  have hsub := L.strictMono.tendsto_atTop
  filter_upwards [h1 A hA1 R x' hx', h2 (R + max B C), hsub.eventually hx',
    hsub.eventually (hrows.window_tendsto.eventually_ge_atTop 133),
    hsub.eventually (weakBckwdsDevWideSlabScalarLower hrows hn η hη)]
    with k hk1 hk2 hfar hwin hk3
  have hks := hrows.kernel_start (L.subsequence k)
  have has : (X (L.subsequence k)).kernelStart ≤ (X (L.subsequence k)).time - 125 := by
    linarith
  obtain ⟨z, hz⟩ := (X (L.subsequence k)).exists_isHnCenter_of_regular hn
    (hrows.regular (L.subsequence k)) has (by linarith) (x' (L.subsequence k))
  have hzC := integral_self_le_of_isHnCenter_pws (X (L.subsequence k)) has hz
  rw [show (X (L.subsequence k)).time - ((X (L.subsequence k)).time - 125) = 125 by ring]
    at hzC
  have hts := ht (L.subsequence k)
  obtain ⟨hlo, hup, hy⟩ := hk1 ((X (L.subsequence k)).time - 125)
    ⟨by linarith, by linarith [hts.2]⟩ z hzC
  have hzint := hzC.trans (le_max_right B C)
  have hsep := weakBckwdsDevEarlyKernelSeparation_ge_of_earlyFar (X (L.subsequence k))
    (hrows.regular (L.subsequence k)) (by linarith) (by linarith) (by linarith) hfar.2.1 hzint
  have hAa := le_abs_self A₀
  have hCa := le_abs_self (max B C)
  have hCa' := abs_nonneg (max B C)
  have hAa' := abs_nonneg A₀
  obtain ⟨Φ, hsrc, h0, hctl⟩ := hk2 z (by linarith) (by linarith) (by linarith)
    (fun j => (hy j).trans hB)
  refine ⟨z, hzint, Φ, hsrc, h0, fun τ hτ => ⟨hctl τ hτ, fun w _ => ?_⟩⟩
  rw [metricScalarAt_modelChanged_pws]
  exact hk3 τ hτ _

/-! ## (F‴) from (WC‴) -/

/-- **(F‴) from (WC‴).** Copy of `weakBckwdsDevWideSlabCentreFlat_of_children hWC
wideSlabChartRecentre`: `η = min η₀ (1/r²)`, `K = √(125 H_n) + C₁`, `ρ = 2|K| + 3r + 2`; the
`H_n`-centre `c` is within `K` of the worldline point `z` at `T - 125`; (RC) re-centres the chart
at `c`. -/
theorem weakBckwdsDevWideSlabCentreFlatEarly_of_worldlineChartEarly
    (hWC : WeakBckwdsDevWideSlabWorldlineChartEarlyStatement.{u} E) :
    WeakBckwdsDevWideSlabCentreFlatEarlyStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL δ hδ r hr
  have hRC : WideSlabChartRecentreStatement.{u} E := wideSlabChartRecentre
  obtain ⟨η₀, hη₀, hη₀2, hIG⟩ :=
    initialGeometryOfControlledChart.{u} (E := E) (by rw [hdim]; exact h2n) δ hδ
  obtain ⟨C₁, hC₁⟩ := hWC n hdim h2n Y X D ε y U ψ hrows t ht L hL
  set η : ℝ := min η₀ (1 / r ^ 2) with hηdef
  have hη : 0 < η := lt_min hη₀ (by positivity)
  have hηη₀ : η ≤ η₀ := min_le_left _ _
  have hηr : η ≤ 1 / r ^ 2 := min_le_right _ _
  set K : ℝ := Real.sqrt (Hn (Module.finrank ℝ E) * 125) + C₁ with hKdef
  set ρ : ℝ := 2 * |K| + 3 * r + 2 with hρdef
  have hρ : 0 < ρ := by positivity
  have hKρ : 2 * K + 3 * r + 2 ≤ ρ := by
    rw [hρdef]; linarith [le_abs_self K]
  obtain ⟨A₀, hA₀⟩ := hC₁ η hη ρ hρ
  refine ⟨A₀, fun A hA R x' hx' c hc => ?_⟩
  have hsub := L.strictMono.tendsto_atTop
  have hcen := hsub.eventually hc
  have hstart : ∀ᶠ k in atTop,
      (X (L.subsequence k)).kernelStart ≤ (X (L.subsequence k)).time - 125 := by
    filter_upwards [hsub.eventually (hrows.window_tendsto.eventually_ge_atTop 125)] with k hk
    linarith [hrows.kernel_start (L.subsequence k)]
  filter_upwards [hA₀ A hA R x' hx', hcen, hstart] with k hk hck hks τ hτ
  set Xk := X (L.subsequence k)
  obtain ⟨z, hzint, Φ, hsrc, h0, hΦ⟩ := hk
  have hmean := hck.mean_distance_le Xk.isKernel hks le_rfl
  rw [show Xk.time - (Xk.time - 125) = 125 by ring] at hmean
  have htri := weakBckwdsDevDist_le_integral_add Xk hks (by linarith)
    (x' (L.subsequence k)) (c (L.subsequence k)) z
  have hdist : weakBckwdsDevDist Xk (Xk.time - 125) z (c (L.subsequence k)) ≤ K := by
    have hsymm : weakBckwdsDevDist Xk (Xk.time - 125) z (c (L.subsequence k)) =
        weakBckwdsDevDist Xk (Xk.time - 125) (c (L.subsequence k)) z := by
      let : PseudoMetricSpace Xk.data.M :=
        (Xk.data.S.base.metric (Xk.time - 125)).toPseudoMetricSpace
      exact dist_comm z (c (L.subsequence k))
    rw [hsymm, hKdef]
    have hmean' : (∫ w, weakBckwdsDevDist Xk (Xk.time - 125) (c (L.subsequence k)) w
        ∂(conjugateKernelMeasure Xk.data.S.base.metric Xk.kernel Xk.time (x' (L.subsequence k))
          (Xk.time - 125))) ≤ Real.sqrt (Hn (Module.finrank ℝ E) * 125) := hmean
    linarith
  obtain ⟨Φ', hsrc', h0', hΦ'⟩ := hRC Xk (Icc 120 130) 125 ⟨by norm_num, by norm_num⟩
    η K r ρ hη (hηη₀.trans hη₀2) hr hKρ z (c (L.subsequence k)) Φ hsrc h0 hΦ hdist
  obtain ⟨hctl, hscal⟩ := hΦ' τ hτ
  exact hIG Xk (Xk.time - τ) r hr (c (L.subsequence k)) Φ' hsrc' h0'
    (hctl.mono hη.le hηη₀ (by linarith)) fun w hw => by
      have := hscal w hw
      linarith

/-! ## (W‴) from (D-K‴) -/

/-- **(W‴) from (D-K‴).** Copy of `weakBckwdsDevWideSlabCentreW1_of_drift
(weakBckwdsDevWideSlabCentreDrift_of_children hDK weakBckwdsDevWideSlabRowDrift)`:
`C₀ = C₁ + √(130 H_n)` with `C₁, R₀` of the proved (D-R), `A₁` of (D-K‴) at radius `R₀`. -/
theorem weakBckwdsDevWideSlabCentreW1Early_of_centreCurvEarly
    (hK : WeakBckwdsDevWideSlabCentreCurvEarlyStatement.{u} E) :
    WeakBckwdsDevWideSlabCentreW1EarlyStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL
  have hR : WeakBckwdsDevWideSlabRowDriftStatement.{u} E := weakBckwdsDevWideSlabRowDrift
  obtain ⟨C₁, R₀, hR₀, hRow⟩ := hR n hdim h2n
  obtain ⟨A₀, hA₀⟩ := hK n hdim h2n Y X D ε y U ψ hrows t ht L hL R₀ hR₀
  refine ⟨C₁ + Real.sqrt (Hn n * 130), A₀, fun A hA R x' hx' c hc => ?_⟩
  have hn : 0 < Module.finrank ℝ E := by rw [hdim]; omega
  filter_upwards [hA₀ A hA R x' hx' c hc, L.strictMono.tendsto_atTop.eventually hc,
    L.strictMono.tendsto_atTop.eventually (hrows.window_tendsto.eventually_ge_atTop 131)]
    with k hcurv hck hwin τ hτ
  set i := L.subsequence k
  have has : (X i).kernelStart ≤ (X i).time - τ := by
    linarith [hrows.kernel_start i, hτ.2]
  obtain ⟨z, hz⟩ := (X i).exists_isHnCenter_of_regular hn (hrows.regular i) has
    (by linarith [hτ.1]) (x' i)
  have h1 := weakBckwdsDevDist_integral_le_of_isHnCenter (X i) has (c := c i) hz
  have h2 := hRow (X i) (x' i) (c i) (by linarith [hrows.kernel_start i]) (hrows.regular i)
    hcurv hck τ hτ z hz
  have h3 : Real.sqrt (Hn (Module.finrank ℝ E) * ((X i).time - ((X i).time - τ))) ≤
      Real.sqrt (Hn n * 130) := by
    rw [hdim]
    apply Real.sqrt_le_sqrt
    have hH := (Hn_pos n).le
    nlinarith [hτ.2]
  linarith

/-! ## (S1‴) from (F‴) and (W‴) -/

/-- **(S1‴) from (F‴) and (W‴).** Copy of `weakBckwdsDevNoExpansionWideSlabFlatCentre_of_children
weakBckwdsDevWideSlabCentreExists hF hW`: `cᵢ` a chosen `H_n`-centre of `ν_{x'ᵢ, Tᵢ; Tᵢ - 125}`. -/
theorem weakBckwdsDevNoExpansionWideSlabFlatCentreEarly_of_children
    (hF : WeakBckwdsDevWideSlabCentreFlatEarlyStatement.{u} E)
    (hW : WeakBckwdsDevWideSlabCentreW1EarlyStatement.{u} E) :
    WeakBckwdsDevNoExpansionWideSlabFlatCentreEarlyStatement.{u} E := by
  classical
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL
  have hC : WeakBckwdsDevWideSlabCentreExistsStatement.{u} E := weakBckwdsDevWideSlabCentreExists
  obtain ⟨C₀, A₁, hW'⟩ := hW n hdim h2n Y X D ε y U ψ hrows t ht L hL
  refine ⟨C₀, fun δ hδ r hr => ?_⟩
  obtain ⟨A₀, hA₀⟩ := hF n hdim h2n Y X D ε y U ψ hrows t ht L hL δ hδ r hr
  refine ⟨max A₀ A₁, fun A hA R x' hx' => ?_⟩
  have hn : 0 < Module.finrank ℝ E := by rw [hdim]; omega
  let c : ∀ i, (X i).data.M := fun i =>
    if h : ∃ z, IsHnCenter (X i).data.S.base.metric (X i).kernel (x' i) (X i).time
      ((X i).time - 125) z then h.choose else x' i
  have hcen : ∀ᶠ i in atTop, IsHnCenter (X i).data.S.base.metric (X i).kernel (x' i)
      (X i).time ((X i).time - 125) (c i) := by
    filter_upwards [hrows.window_tendsto.eventually_ge_atTop 126] with i hi
    have hex := hC (X i) hn (by linarith [hrows.kernel_start i]) (hrows.regular i) (x' i)
    rw [show c i = hex.choose from dite_eq_left hex]
    exact hex.choose_spec
  refine ⟨c, ?_⟩
  filter_upwards [hA₀ A (le_of_max_le_left hA) R x' hx' c hcen,
    hW' A (le_of_max_le_right hA) R x' hx' c hcen] with k h1 h2 τ hτ
  exact ⟨h1 τ hτ, h2 τ hτ⟩

/-! ## (PW-S‴) from (S1‴) -/

/-- **(PW-S‴) from (S1‴).** Copy of `weakBckwdsDevNoExpansionCurvPastWideSlab_of_children hS1
weakBckwdsDevWideSlabCapture`: pseudolocality (`a = 1`) at each `z ∈ B_{Tᵢ}(x'ᵢ, 2ϱ)` from the
slice `Tᵢ - 121` with radius `11/e`, the initial geometry inherited from the flat ball of radius
`r = max r₁ (22/e)` about `cᵢ` ((S3) puts `z` in its half ball); `K = 1`. -/
theorem weakBckwdsDevNoExpansionCurvPastWideSlabEarly_of_flatCentreEarly
    (hS1 : WeakBckwdsDevNoExpansionWideSlabFlatCentreEarlyStatement.{u} E) :
    WeakBckwdsDevNoExpansionCurvPastWideSlabEarlyStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL ϱ
  have hS3 : WeakBckwdsDevWideSlabCaptureStatement.{u} E := weakBckwdsDevWideSlabCapture
  obtain ⟨δp, hδp, e, he, -, hrow⟩ :=
    ClosedUnitRicciSource.centre_curvature_le_of_initialGeometry_end (E := E) hdim h2n
      (a := 1) one_pos
  obtain ⟨δ₀, hδ₀, hcap⟩ := hS3 n hdim h2n
  obtain ⟨C₀, hC₀⟩ := hS1 n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨r₁, hr₁⟩ := hcap C₀ ϱ
  set rp : ℝ := 11 / e with hrp_def
  have hrp : 0 < rp := by positivity
  have herp : e * rp = 11 := by rw [hrp_def]; field_simp
  set r : ℝ := max r₁ (2 * rp) with hr_def
  have hr : 0 < r := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hrpr : rp ≤ r / 2 := by linarith [le_max_right r₁ (2 * rp)]
  set δ : ℝ := min δp δ₀ with hδ_def
  have hδ : 0 < δ := lt_min hδp hδ₀
  obtain ⟨A₀, hA₀⟩ := hC₀ δ hδ r hr
  refine ⟨A₀, fun A hA R x' hx' => ?_⟩
  obtain ⟨c, hc⟩ := hA₀ A hA R x' hx'
  refine ⟨1, ?_⟩
  have hDt : Tendsto (fun k => D (L.subsequence k)) atTop atTop :=
    hrows.window_tendsto.comp L.strictMono.tendsto_atTop
  filter_upwards [hc, hDt.eventually_ge_atTop 130] with k hk hDk s hs z hz
  have hks := hrows.kernel_start (L.subsequence k)
  have hzc := hr₁ r (le_max_left _ _) (X (L.subsequence k)) (x' (L.subsequence k))
    (c (L.subsequence k)) (by linarith) (hrows.regular (L.subsequence k))
    (fun τ hτ => ⟨initialGeometry_of_ball_subset (hk τ hτ).1 hr le_rfl (min_le_right _ _)
      subset_rfl, (hk τ hτ).2⟩) z hz
  have h121 : (121 : ℝ) ∈ Icc (120 : ℝ) 130 := ⟨by norm_num, by norm_num⟩
  have hIGz : RicciFlow.Pseudolocality.InitialGeometry
      (modelChangedMetric ((X (L.subsequence k)).data.S.base.metric
        ((X (L.subsequence k)).time - 121)))
      (z : ModelChanged E (X (L.subsequence k)).data.M) rp δp := by
    refine initialGeometry_of_ball_subset (hk 121 h121).1 hrp (by linarith) (min_le_left _ _) ?_
    intro w hw
    have hw' : riemannianEDistOf ((X (L.subsequence k)).data.S.base.metric
        ((X (L.subsequence k)).time - 121)) z w < ENNReal.ofReal rp :=
      lt_of_eq_of_lt (modelChangedMetric_edist _ _ _).symm hw
    refine lt_of_eq_of_lt (modelChangedMetric_edist _ _ _) ?_
    calc _ ≤ riemannianEDistOf ((X (L.subsequence k)).data.S.base.metric
            ((X (L.subsequence k)).time - 121)) (c (L.subsequence k)) z +
          riemannianEDistOf ((X (L.subsequence k)).data.S.base.metric
            ((X (L.subsequence k)).time - 121)) z w :=
          riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal (r / 2) + ENNReal.ofReal rp :=
          ENNReal.add_lt_add hzc hw'
      _ = ENNReal.ofReal (r / 2 + rp) := (ENNReal.ofReal_add (by linarith) hrp.le).symm
      _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal (by linarith)
  have he2 : (e * rp) ^ 2 = 121 := by rw [herp]; norm_num
  have hreg : Icc ((X (L.subsequence k)).time - 121)
      ((X (L.subsequence k)).time - 121 + (e * rp) ^ 2) ⊆
        (X (L.subsequence k)).domain.regular := by
    refine (Icc_subset_Icc ?_ ?_).trans (hrows.regular (L.subsequence k))
    · linarith
    · rw [he2]; linarith
  have hb := hrow (X (L.subsequence k)) ((X (L.subsequence k)).time - 121) rp hrp hreg z hIGz
    (s - ((X (L.subsequence k)).time - 121))
    ⟨by linarith [hs.1], by rw [he2]; linarith [hs.2]⟩
  rw [show (X (L.subsequence k)).time - 121 + (s - ((X (L.subsequence k)).time - 121)) = s by
    ring, he2] at hb
  have hinv : 1 / (s - ((X (L.subsequence k)).time - 121)) ≤ 1 / 20 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [hs.1])
  have hcn : weakBckwdsDevRmNorm (X (L.subsequence k)) s z =
      RicciFlow.Pseudolocality.curvatureNorm ((X (L.subsequence k)).data.S.base.metric s) z := by
    simp only [weakBckwdsDevRmNorm, RicciFlow.Pseudolocality.curvatureNorm,
      SolutionFamily.rm04, metricRm04_apply]
  rw [hcn]
  linarith

/-! ## (PW-S‴-s) -/

/-- **(PW-S‴-s) PROVED**: (PW-S‴) from (WC2‴), (D-K‴) and (FX‴). -/
theorem weakBckwdsDevNoExpansionCurvPastWideSlabEarlyOfProducers :
    WeakBckwdsDevNoExpansionCurvPastWideSlabEarlyOfProducersStatement.{u} E :=
  fun hWC2 hDK hFX =>
    weakBckwdsDevNoExpansionCurvPastWideSlabEarly_of_flatCentreEarly
      (weakBckwdsDevNoExpansionWideSlabFlatCentreEarly_of_children
        (weakBckwdsDevWideSlabCentreFlatEarly_of_worldlineChartEarly
          (weakBckwdsDevWideSlabWorldlineChartEarly_of_producers hWC2 hFX))
        (weakBckwdsDevWideSlabCentreW1Early_of_centreCurvEarly hDK))


/-! ## (Rad‴-s): (Rad‴) over (PW-S‴) -/

variable (E) in
/-- **(PW-R‴)** The frozen (PW-R) `WeakBckwdsDevNoExpansionCurvPastWideRadiusStatement`
(`WeakBckwdsDevNoExpansionCurvPastWideProof.lean:67`) with `x'` far at `T - 133` instead of at
`t`. -/
def WeakBckwdsDevNoExpansionCurvPastWideRadiusEarlyStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ ϱ : ℝ,
  ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) ((X i).time - 133) A (x' i) ∧
        ∀ j, y i j (X i).time (x' i) = 0) →
    ∀ σ : ℝ, σ ∈ Ioo (0 : ℝ) 1 →
    ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ j in atTop, ∀ a ∈ Icc σ 100,
      ∀ z : (X (L.subsequence (ξ j))).data.M,
        weakBckwdsDevDist (X (L.subsequence (ξ j))) (X (L.subsequence (ξ j))).time
          (x' (L.subsequence (ξ j))) z < ϱ →
        ENNReal.ofReal ρ ≤ curvatureRadius (weakBckwdsDevSlabRows h L hξ hD j).S z
          ((weakBckwdsDevSlabRows h L hξ hD j).T - a)

/-- **(PW-R‴) from (PW-S‴).** Verbatim copy of `weakBckwdsDevNoExpansionCurvPastWideRadius_of_slab`
(`WeakBckwdsDevNoExpansionCurvPastWideRadiusProof.lean:86`), whose only use of `x'`'s far-ness is
the call to the slab statement: with `K' = max K 1`, `L = exp(n² K' 101)`, `g_T ≤ L² g_{T - a}` on
`B̄_T(z, ϱ)` and `ρ = min (1/K') (ϱ / (2L))` is a curvature radius at `(z, T - a)`. -/
theorem weakBckwdsDevNoExpansionCurvPastWideRadiusEarly_of_slabEarly
    (hslab : WeakBckwdsDevNoExpansionCurvPastWideSlabEarlyStatement.{u} E) :
    WeakBckwdsDevNoExpansionCurvPastWideRadiusEarlyStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL ϱ
  obtain ⟨A₀, hA₀⟩ := hslab n hdim h2n Y X D ε y U ψ hrows t ht L hL ϱ
  refine ⟨A₀, fun A hA R x' hx' σ hσ ξ hξ hD => ?_⟩
  obtain ⟨K, hK⟩ := hA₀ A hA R x' hx'
  rcases le_or_gt ϱ 0 with hϱ | hϱ
  · refine ⟨1, one_pos, Eventually.of_forall fun j a _ z hz => ?_⟩
    exact absurd hz (not_lt.2 (hϱ.trans ENNReal.toReal_nonneg))
  set K' : ℝ := max K 1 with hK'
  have hK'1 : 1 ≤ K' := le_max_right _ _
  have hK'0 : 0 < K' := by linarith
  set N : ℝ := (Module.finrank ℝ E : ℝ) ^ 2 with hN
  have hN0 : 0 ≤ N := by positivity
  set Lc : ℝ := Real.exp (N * K' * 101) with hLc
  have hLc0 : 0 < Lc := Real.exp_pos _
  set ρ : ℝ := min (1 / K') (ϱ / (2 * Lc)) with hρ
  have hρ0 : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρ1 : ρ ≤ 1 / K' := min_le_left _ _
  have hρL : ρ < ϱ / Lc := (min_le_right _ _).trans_lt
    ((div_lt_div_iff_of_pos_left hϱ (by positivity) hLc0).2 (by linarith))
  have hρle1 : ρ ≤ 1 := hρ1.trans ((div_le_one hK'0).2 hK'1)
  have hρsq : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ0.le hρle1
  have hρK : K' ≤ ρ⁻¹ ^ 2 := by
    have h1 : K' ≤ ρ⁻¹ := (le_inv_comm₀ hρ0 hK'0).1 (by rwa [one_div] at hρ1)
    have h2 : ρ⁻¹ ≤ ρ⁻¹ ^ 2 := by
      have : 1 ≤ ρ⁻¹ := (one_le_inv₀ hρ0).2 hρle1
      nlinarith
    linarith
  refine ⟨ρ, hρ0, ?_⟩
  have hσ' : Tendsto (fun j => L.subsequence (ξ j)) atTop atTop :=
    (L.strictMono.comp hξ).tendsto_atTop
  filter_upwards [hξ.tendsto_atTop.eventually hK,
    hσ'.eventually (hrows.window_tendsto.eventually_ge_atTop 102)] with j hKj hDj
  set i := L.subsequence (ξ j) with hi
  set Zr := weakBckwdsDevSlabRows hrows L hξ hD j with hZr
  intro a ha z hz
  have hZT : Zr.T = (X i).time := rfl
  have hks := hrows.kernel_start i
  have hT : Zr.T ∈ Zr.D.carrier :=
    show (X i).time ∈ Icc (X i).kernelStart (X i).time from ⟨by linarith, le_rfl⟩
  have hs : Zr.T - a ∈ Zr.D.carrier :=
    show (X i).time - a ∈ Icc (X i).kernelStart (X i).time from
      ⟨by linarith [ha.2], by linarith [ha.1, hσ.1]⟩
  have hcar : Icc (Zr.T - a) Zr.T ⊆ Zr.D.carrier := Zr.interval.out hs hT
  have hregular : Ioo (Zr.T - a) Zr.T ⊆ Zr.D.regular :=
    ((isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hcar)).trans Zr.regular
  -- distances: the closed `g_T`-ball of radius `ϱ` about `z` lies in `B_T(x', 2ϱ)`
  have hdist : ∀ w ∈ riemannianClosedBallOf (Zr.S.base.metric Zr.T) z ϱ,
      weakBckwdsDevDist (X i) (X i).time (x' i) w < 2 * ϱ := by
    intro w hw
    have hw' : riemannianEDistOf ((X i).data.S.base.metric (X i).time) z w ≤
        ENNReal.ofReal ϱ := hw
    have h1 : riemannianEDistOf ((X i).data.S.base.metric (X i).time) (x' i) z ≤
        ENNReal.ofReal (weakBckwdsDevDist (X i) (X i).time (x' i) z) :=
      (ENNReal.le_ofReal_iff_toReal_le
        (DifferentialGeometry.Geometry.riemannianEDistOf_ne_top_of_preconnected _ _ _)
        ENNReal.toReal_nonneg).mpr le_rfl
    have h2 := (riemannianEDistOf_triangle ((X i).data.S.base.metric (X i).time) (x' i) z
      w).trans (add_le_add h1 hw')
    rw [← ENNReal.ofReal_add (show 0 ≤ weakBckwdsDevDist (X i) (X i).time (x' i) z from
      ENNReal.toReal_nonneg) hϱ.le] at h2
    have h3 := ENNReal.toReal_le_of_le_ofReal
      (add_nonneg ENNReal.toReal_nonneg hϱ.le) h2
    have : (riemannianEDistOf ((X i).data.S.base.metric (X i).time) (x' i) z).toReal < ϱ := hz
    exact h3.trans_lt (by linarith)
  -- the metric comparison `g_T ≤ L² g_{T - a}` on that ball
  have hmetric : ∀ w ∈ riemannianClosedBallOf (Zr.S.base.metric Zr.T) z ϱ,
      ∀ v : TangentSpace 𝓘(ℝ, E) w,
        (Zr.S.base.metric Zr.T).inner w v v ≤
          Lc ^ 2 * (Zr.S.base.metric (Zr.T - a)).inner w v v := by
    intro w hw v
    have hb : ∀ r ∈ Icc (Zr.T - a) Zr.T,
        normSq0S (Zr.S.base.metric r) w 4 (Zr.S.base.rm04 r w) ≤ K' ^ 2 := by
      intro r hr
      have hq : weakBckwdsDevRmNorm (X i) r w ≤ K :=
        hKj r ⟨by linarith [hr.1, ha.2, hZT], hr.2⟩ w (hdist w hw)
      have hsq := Real.sq_sqrt (normSq0S_nonneg (Zr.S.base.metric r) w 4 (Zr.S.base.rm04 r w))
      have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hq.trans (le_max_left K 1)) 2
      change Real.sqrt (normSq0S (Zr.S.base.metric r) w 4 (Zr.S.base.rm04 r w)) ^ 2 ≤ K' ^ 2
        at hpow
      linarith
    have hm := (metric_inner_exp_bounds_of_curvature_bound Zr.S Zr.isSolutionOn hcar hregular w
      hb ⟨by linarith [ha.1, hσ.1], le_rfl⟩ ⟨le_rfl, by linarith [ha.1, hσ.1]⟩ v).2
    have habs : |Zr.T - (Zr.T - a)| = a := by
      rw [show Zr.T - (Zr.T - a) = a by ring, abs_of_nonneg (by linarith [ha.1, hσ.1])]
    rw [Real.sqrt_sq hK'0.le, habs] at hm
    have he : Real.exp (2 * (Module.finrank ℝ E : ℝ) ^ 2 * K' * a) ≤ Lc ^ 2 := by
      rw [hLc, ← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      rw [← hN]
      push_cast
      have : N * K' * a ≤ N * K' * 101 :=
        mul_le_mul_of_nonneg_left (by linarith [ha.2]) (by positivity)
      linarith
    exact hm.trans (mul_le_mul_of_nonneg_right he (metric_inner_self_nonneg _ w v))
  have hballs := weakBckwdsDevAnchorRadiusFloor_ballCapture (Zr.S.base.metric Zr.T)
    (Zr.S.base.metric (Zr.T - a)) z hϱ hLc0 hρL
    (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf
      (Zr.S.base.metric Zr.T) z ϱ).isCompact hmetric
  -- `ρ` is an admissible curvature radius at `(z, T - a)`
  have hrad : IsCurvatureRadius Zr.S z (Zr.T - a) ρ := by
    refine ⟨hρ0, fun s hsD hst w hw => ?_⟩
    have hsD' : s ∈ Icc (X i).kernelStart (X i).time := hsD
    have hst' := (abs_le.1 hst).1
    have hwT := hballs (show w ∈ riemannianClosedBallOf (Zr.S.base.metric (Zr.T - a)) z ρ
      from hw.le)
    have hst'' : -(ρ ^ 2) ≤ s - ((X i).time - a) := hst'
    have hq : weakBckwdsDevRmNorm (X i) s w ≤ K :=
      hKj s ⟨by linarith [ha.2], hsD'.2⟩ w (hdist w hwT)
    exact hq.trans ((le_max_left K 1).trans hρK)
  exact (hrad.le_radius : _)

/-- **(Rad‴-s) PROVED**: (Rad‴) from (WC2‴), (D-K‴) and (FX‴), as (PW-R‴) at `ϱ = 10` over
(PW-S‴-s). -/
theorem weakBckwdsDevNoExpansionCurvPastRadiusEarlyOfProducers :
    WeakBckwdsDevNoExpansionCurvPastRadiusEarlyOfProducersStatement.{u} E :=
  fun hWC2 hDK hFX n hdim h2n Y X D ε y U ψ h t ht L hL =>
    weakBckwdsDevNoExpansionCurvPastWideRadiusEarly_of_slabEarly
      (weakBckwdsDevNoExpansionCurvPastWideSlabEarlyOfProducers hWC2 hDK hFX)
      n hdim h2n Y X D ε y U ψ h t ht L hL 10


/-! ## (PW-P‴-s), (Pot‴-s) and (CapP‴-s) -/

section WidePotential
open RicciFlow.Analysis.Heat.SmoothKernel
attribute [local instance] borelOf

variable (E) in
/-- **(PW-W‴)** The frozen (PW-W) `WeakBckwdsDevNoExpansionCurvPastWideKernelW1Statement`
(`WeakBckwdsDevNoExpansionCurvPastWidePotentialProof.lean:86`) with `x'` far at `T - 133`
instead of at `t`. -/
def WeakBckwdsDevNoExpansionCurvPastWideKernelW1EarlyStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ ϱ : ℝ,
  ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) ((X i).time - 133) A (x' i) ∧
        ∀ j, y i j (X i).time (x' i) = 0) →
    ∀ σ : ℝ, σ ∈ Ioo (0 : ℝ) 1 →
    ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
    ∃ D₁ : ℝ, ∀ᶠ j in atTop, ∀ a ∈ Icc σ 100,
      ∀ z : (X (L.subsequence (ξ j))).data.M,
        weakBckwdsDevDist (X (L.subsequence (ξ j))) (X (L.subsequence (ξ j))).time
          (x' (L.subsequence (ξ j))) z < ϱ →
        ∫⁻ w, riemannianEDistOf ((weakBckwdsDevSlabRows h L hξ hD j).S.base.metric
            ((weakBckwdsDevSlabRows h L hξ hD j).T - a)) z w
          ∂conjugateKernelMeasure (weakBckwdsDevSlabRows h L hξ hD j).S.base.metric
            (weakBckwdsDevSlabRows h L hξ hD j).K (weakBckwdsDevSlabRows h L hξ hD j).T
            (weakBckwdsDevSlabRows h L hξ hD j).p ((weakBckwdsDevSlabRows h L hξ hD j).T - a) ≤
          ENNReal.ofReal D₁

variable (E) in
/-- **(PW-P‴)** The frozen (PW-P) `WeakBckwdsDevNoExpansionCurvPastWidePotentialStatement`
(`WeakBckwdsDevNoExpansionCurvPastWideProof.lean:104`) with `x'` far at `T - 133` instead of at
`t`. Weaker than (PW-P) (`weakBckwdsDevKernelFar_of_earlier`). -/
def WeakBckwdsDevNoExpansionCurvPastWidePotentialEarlyStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ ϱ : ℝ,
  ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) ((X i).time - 133) A (x' i) ∧
        ∀ j, y i j (X i).time (x' i) = 0) →
    ∀ σ : ℝ, σ ∈ Ioo (0 : ℝ) 1 →
    ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ j in atTop, ∀ a ∈ Icc σ 100,
      ∀ z : (X (L.subsequence (ξ j))).data.M,
        weakBckwdsDevDist (X (L.subsequence (ξ j))) (X (L.subsequence (ξ j))).time
          (x' (L.subsequence (ξ j))) z < ϱ →
        kernelPotential (weakBckwdsDevSlabRows h L hξ hD j).S.base.metric
          (weakBckwdsDevSlabRows h L hξ hD j).K ((weakBckwdsDevSlabRows h L hξ hD j).T - a)
          (weakBckwdsDevSlabRows h L hξ hD j).T (weakBckwdsDevSlabRows h L hξ hD j).p z ≤ ρ⁻¹

variable (E) in
/-- **(PW-P‴-s)** (PW-P‴) from the ‴ producers (WC2‴), (D-K‴), (FX‴). -/
def WeakBckwdsDevNoExpansionCurvPastWidePotentialEarlyOfProducersStatement : Prop :=
  WeakBckwdsDevWideSlabFarChartEarlyStatement.{u} E →
    WeakBckwdsDevWideSlabCentreCurvEarlyStatement.{u} E →
    WeakBckwdsDevStaticConeFarKernelEarlyStatement.{u} E →
    WeakBckwdsDevNoExpansionCurvPastWidePotentialEarlyStatement.{u} E

/-- **(PW-W‴) from (PW-S‴).** Verbatim copy of `weakBckwdsDevNoExpansionCurvPastWideKernelW1_of_slab
hslab limitRowKernelW1OfCurvBound` (`WeakBckwdsDevNoExpansionCurvPastWideKernelW1Proof.lean:96`),
whose only use of `x'`'s far-ness is the call to the slab statement. -/
theorem weakBckwdsDevNoExpansionCurvPastWideKernelW1Early_of_slabEarly
    (hslab : WeakBckwdsDevNoExpansionCurvPastWideSlabEarlyStatement.{u} E) :
    WeakBckwdsDevNoExpansionCurvPastWideKernelW1EarlyStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL ϱ
  have hloc : LimitRowKernelW1OfCurvBoundStatement.{u} E := limitRowKernelW1OfCurvBound
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨A₀, hA₀⟩ := hslab n hdim h2n Y X D ε y U ψ hrows t ht L hL ϱ
  refine ⟨A₀, fun A hA R x' hx' σ hσ ξ hξ hD => ?_⟩
  obtain ⟨K, hK⟩ := hA₀ A hA R x' hx'
  rcases le_or_gt ϱ 0 with hϱ | hϱ
  · refine ⟨0, Eventually.of_forall fun j a _ z hz => ?_⟩
    exact absurd hz (not_lt.2 (hϱ.trans ENNReal.toReal_nonneg))
  obtain ⟨C, hC0, hC⟩ := hloc ϱ K hϱ
  refine ⟨ϱ + max R 0 + C, ?_⟩
  have hσ' : Tendsto (fun j => L.subsequence (ξ j)) atTop atTop :=
    (L.strictMono.comp hξ).tendsto_atTop
  filter_upwards [hξ.tendsto_atTop.eventually hK,
    hσ'.eventually (hrows.window_tendsto.eventually_ge_atTop 102), hσ'.eventually hx']
    with j hKj hDj hxj
  set i := L.subsequence (ξ j) with hi
  set Zr := weakBckwdsDevSlabRows hrows L hξ hD j with hZr
  intro a ha z hz
  have hZT : Zr.T = (X i).time := rfl
  have hks := hrows.kernel_start i
  have hT : Zr.T ∈ Zr.D.carrier :=
    show (X i).time ∈ Icc (X i).kernelStart (X i).time from ⟨by linarith, le_rfl⟩
  have hs : Zr.T - a ∈ Zr.D.carrier :=
    show (X i).time - a ∈ Icc (X i).kernelStart (X i).time from
      ⟨by linarith [ha.2], by linarith [ha.1, hσ.1]⟩
  -- the finite distances `d_T(x', z) < ϱ` and `d_T(p, x') ≤ R`
  have hxz : riemannianEDistOf ((X i).data.S.base.metric (X i).time) (x' i) z <
      ENNReal.ofReal ϱ := by
    have h1 : riemannianEDistOf ((X i).data.S.base.metric (X i).time) (x' i) z =
        ENNReal.ofReal (weakBckwdsDevDist (X i) (X i).time (x' i) z) :=
      (ENNReal.ofReal_toReal
        (DifferentialGeometry.Geometry.riemannianEDistOf_ne_top_of_preconnected _ _ _)).symm
    rw [h1]
    exact (ENNReal.ofReal_lt_ofReal_iff hϱ).2 hz
  have hpx : riemannianEDistOf ((X i).data.S.base.metric (X i).time) (X i).data.basepoint
      (x' i) ≤ ENNReal.ofReal (max R 0) := by
    have h1 : riemannianEDistOf ((X i).data.S.base.metric (X i).time) (X i).data.basepoint
        (x' i) = ENNReal.ofReal
          (weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i)) :=
      (ENNReal.ofReal_toReal
        (DifferentialGeometry.Geometry.riemannianEDistOf_ne_top_of_preconnected _ _ _)).symm
    rw [h1]
    exact ENNReal.ofReal_le_ofReal (hxj.1.trans (le_max_left _ _))
  -- the curvature bound on `B_T(z, ϱ) × [T - a, T]`
  have hcurv : ∀ s ∈ Icc (Zr.T - a) Zr.T, ∀ w : Zr.M,
      riemannianEDistOf (Zr.S.base.metric Zr.T) z w < ENNReal.ofReal ϱ →
      Real.sqrt (normSq0S (Zr.S.base.metric s) w 4 (Zr.S.base.rm04 s w)) ≤ K := by
    intro s hsI w hw
    have hw' : riemannianEDistOf ((X i).data.S.base.metric (X i).time) z w <
        ENNReal.ofReal ϱ := hw
    have h2 := (riemannianEDistOf_triangle ((X i).data.S.base.metric (X i).time) (x' i) z
      w).trans_lt (ENNReal.add_lt_add hxz hw')
    rw [← ENNReal.ofReal_add hϱ.le hϱ.le] at h2
    have h3 : weakBckwdsDevDist (X i) (X i).time (x' i) w < 2 * ϱ := by
      have h4 := (ENNReal.toReal_lt_toReal
        (DifferentialGeometry.Geometry.riemannianEDistOf_ne_top_of_preconnected _ _ _)
        ENNReal.ofReal_ne_top).2 h2
      rw [ENNReal.toReal_ofReal (by linarith)] at h4
      change (riemannianEDistOf ((X i).data.S.base.metric (X i).time) (x' i) w).toReal < _
      linarith
    exact hKj s ⟨by linarith [hsI.1, ha.2, hZT], hsI.2⟩ w h3
  have hmain := hC Y Zr a ⟨by linarith [ha.1, hσ.1], ha.2⟩ hs hT z hcurv
  refine hmain.trans ?_
  -- `d_T(z, p) ≤ d_T(z, x') + d_T(x', p) ≤ ϱ + max R 0`
  have hzp : riemannianEDistOf (Zr.S.base.metric Zr.T) z Zr.p ≤
      ENNReal.ofReal ϱ + ENNReal.ofReal (max R 0) := by
    change riemannianEDistOf ((X i).data.S.base.metric (X i).time) z (X i).data.basepoint ≤ _
    refine (riemannianEDistOf_triangle _ z (x' i) _).trans (add_le_add ?_ ?_)
    · rw [riemannianEDistOf_comm]
      exact hxz.le
    · rw [riemannianEDistOf_comm]
      exact hpx
  rw [ENNReal.ofReal_add (by positivity) hC0, ENNReal.ofReal_add hϱ.le (le_max_right _ _)]
  exact add_le_add hzp le_rfl

/-- **(PW-P‴) from (PW-R‴) and (PW-W‴).** Copy of
`weakBckwdsDevNoExpansionCurvPastWidePotential'_of_children hrad hW
weakBckwdsDevSlabRowsAlmostStatic hF` (`WeakBckwdsDevWidePotentialRepair.lean:431`) with the
proved (LR-PF′) `limitRowRadiusW1PotentialFloor'_of_density` over the proved `L3-W-V`. -/
theorem weakBckwdsDevNoExpansionCurvPastWidePotentialEarly_of_children
    (hrad : WeakBckwdsDevNoExpansionCurvPastWideRadiusEarlyStatement.{u} E)
    (hW : WeakBckwdsDevNoExpansionCurvPastWideKernelW1EarlyStatement.{u} E) :
    WeakBckwdsDevNoExpansionCurvPastWidePotentialEarlyStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL ϱ
  have hst : WeakBckwdsDevSlabRowsAlmostStaticStatement.{u} E := weakBckwdsDevSlabRowsAlmostStatic
  have hF : LimitRowRadiusW1PotentialFloorStatement'.{u} E :=
    limitRowRadiusW1PotentialFloor'_of_density
      (limitRowsAlmostStaticSelfsimilarNoEarlyDeathDensity_of_reproductionLower
        limitRowStarDensityReproductionLower)
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨A₁, h₁⟩ := hrad n hdim h2n Y X D ε y U ψ hrows t ht L hL ϱ
  obtain ⟨A₂, h₂⟩ := hW n hdim h2n Y X D ε y U ψ hrows t ht L hL ϱ
  refine ⟨max A₁ A₂, fun A hA R x' hx' σ hσ ξ hξ hD => ?_⟩
  obtain ⟨ρ₁, hρ₁, hfl₁⟩ := h₁ A ((le_max_left _ _).trans hA) R x' hx' σ hσ ξ hξ hD
  obtain ⟨D₁, hfl₂⟩ := h₂ A ((le_max_right _ _).trans hA) R x' hx' σ hσ ξ hξ hD
  have htol := (hrows.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow_tolerance_tendsto hD
  obtain ⟨ρ, hρ, hfl₃⟩ := hF Y (weakBckwdsDevSlabRows hrows L hξ hD) htol
    (hst n Y X D ε y U ψ hrows t L ξ hξ hD) σ 100 ρ₁ D₁ hσ.1 hρ₁
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [hfl₁, hfl₂, hfl₃] with j h1 h2 h3 a ha z hz
  exact h3 a ha z (h1 a ha z hz) (h2 a ha z hz)

/-- **(PW-P‴-s) PROVED**: (PW-P‴) from (WC2‴), (D-K‴) and (FX‴). -/
theorem weakBckwdsDevNoExpansionCurvPastWidePotentialEarlyOfProducers :
    WeakBckwdsDevNoExpansionCurvPastWidePotentialEarlyOfProducersStatement.{u} E :=
  fun hWC2 hDK hFX =>
    have hPWS := weakBckwdsDevNoExpansionCurvPastWideSlabEarlyOfProducers hWC2 hDK hFX
    weakBckwdsDevNoExpansionCurvPastWidePotentialEarly_of_children
      (weakBckwdsDevNoExpansionCurvPastWideRadiusEarly_of_slabEarly hPWS)
      (weakBckwdsDevNoExpansionCurvPastWideKernelW1Early_of_slabEarly hPWS)

/-- **(Pot‴-s) PROVED**: (Pot‴) from (WC2‴), (D-K‴) and (FX‴), as (PW-P‴) at `ϱ = 10`. -/
theorem weakBckwdsDevNoExpansionCurvPastPotentialEarlyOfProducers :
    WeakBckwdsDevNoExpansionCurvPastPotentialEarlyOfProducersStatement.{u} E :=
  fun hWC2 hDK hFX n hdim h2n Y X D ε y U ψ h t ht L hL =>
    weakBckwdsDevNoExpansionCurvPastWidePotentialEarlyOfProducers hWC2 hDK hFX
      n hdim h2n Y X D ε y U ψ h t ht L hL 10

/-- **(CapP‴) from (PW-P‴).** Verbatim copy of
`weakBckwdsDevNoExpansionCapturePotential_of_widePotential`
(`WeakBckwdsDevNoExpansionCurvPastWidePotentialProof.lean:186`): (PW-P‴) at `ϱ = 1`, `σ = 1/2`,
`z = x'ᵢ`, age `Tᵢ - tᵢ ∈ [1, 2]`, along a subsequence of bad indices. -/
theorem weakBckwdsDevNoExpansionCapturePotentialEarly_of_widePotentialEarly
    (hW : WeakBckwdsDevNoExpansionCurvPastWidePotentialEarlyStatement.{u} E) :
    WeakBckwdsDevNoExpansionCapturePotentialEarlyStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨A₀, hA₀⟩ := hW n hdim h2n Y X D ε y U ψ hrows t ht L hL 1
  refine ⟨A₀, fun A hA R x' hx' => ?_⟩
  by_contra hne
  have hD1 : ∀ᶠ i in atTop, 1 < D (L.subsequence i) :=
    L.strictMono.tendsto_atTop.eventually (hrows.window_tendsto.eventually_gt_atTop 1)
  have hfreq : ∀ k : ℕ, ∃ᶠ i in atTop, ((k : ℝ) <
      kernelPotential (X (L.subsequence i)).data.S.base.metric (X (L.subsequence i)).kernel
        (t (L.subsequence i)) (X (L.subsequence i)).time (X (L.subsequence i)).data.basepoint
        (x' (L.subsequence i))) ∧ 1 < D (L.subsequence i) := by
    intro k
    have h1 : ¬ ∀ᶠ i in atTop,
        kernelPotential (X (L.subsequence i)).data.S.base.metric (X (L.subsequence i)).kernel
          (t (L.subsequence i)) (X (L.subsequence i)).time (X (L.subsequence i)).data.basepoint
          (x' (L.subsequence i)) ≤ (k : ℝ) := fun hev => hne ⟨_, hev⟩
    rw [Filter.not_eventually] at h1
    exact (h1.mono fun i hi => not_le.mp hi).and_eventually hD1
  obtain ⟨ξ, hξ, hξP⟩ := Filter.extraction_forall_of_frequently hfreq
  obtain ⟨ρ, -, hev⟩ := hA₀ A hA R x' hx' (1 / 2) ⟨by norm_num, by norm_num⟩ ξ hξ
    (fun j => (hξP j).2)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  obtain ⟨k, hk⟩ := exists_nat_gt ρ⁻¹
  set j := max N k with hjdef
  set i := L.subsequence (ξ j) with hidef
  have hage : (X i).time - t i ∈ Icc (1 / 2 : ℝ) 100 :=
    ⟨by linarith [(ht i).1], by linarith [(ht i).2]⟩
  have hdist : weakBckwdsDevDist (X i) (X i).time (x' i) (x' i) < 1 := by
    unfold weakBckwdsDevDist
    rw [riemannianEDistOf_self]
    norm_num
  have hb := hN j (le_max_left _ _) _ hage (x' i) hdist
  have e : (X i).time - ((X i).time - t i) = t i := by ring
  have hb' : kernelPotential (X i).data.S.base.metric (X i).kernel
      ((X i).time - ((X i).time - t i)) (X i).time (X i).data.basepoint (x' i) ≤ ρ⁻¹ := hb
  rw [e] at hb'
  have hkj : (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast le_max_right N k
  linarith [(hξP j).1]

/-- **(CapP‴-s) PROVED**: J709's child
`WeakBckwdsDevNoExpansionCapturePotentialEarlyOfProducersStatement`
(`WeakBckwdsFlatDevelopmentWAEarlyFarFarRow.lean:590`). -/
theorem weakBckwdsDevNoExpansionCapturePotentialEarlyOfProducers :
    WeakBckwdsDevNoExpansionCapturePotentialEarlyOfProducersStatement.{u} E :=
  fun hWC2 hDK hFX => weakBckwdsDevNoExpansionCapturePotentialEarly_of_widePotentialEarly
    (weakBckwdsDevNoExpansionCurvPastWidePotentialEarlyOfProducers hWC2 hDK hFX)

end WidePotential

end RicciFlow.Bamler.Structure
