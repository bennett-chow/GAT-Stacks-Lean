/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsFlatDevelopmentWAEarlyFarRewiring
import RicciFlow.Bamler.Structure.WeakBckwdsDevStaticConeSlabLimitSplit

/-! # (T‴): the terminal early-far rewiring, split (job J666)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
`Cl_x_p_i_existence` with `t* = T - 133` (lines 7213–7238) and `Cl_x_pp_no_expansion`
(lines 7240–7281).

J656 (`WeakBckwdsFlatDevelopmentWAEarlyFarRewiring.lean`) closed hDevWA over the early-far
leaves and one glue child (T‴) `WeakBckwdsDevEarlyFarTerminalRewiringStatement`
(hDevWA ⇐ (SL‴) + (1‴) + hKSL). This file splits (T‴).

## Step 1, PROVED here: (FP‴) ⇐ (SL‴)

(FP-1‴), (FP-2‴), (FP‴) are the frozen (FP-1) `WeakBckwdsDevStaticConeFarSliceChartStatement`,
(FP-2) `WeakBckwdsDevStaticConeFarSlabFlatStatement` (`WeakBckwdsDevStaticConeFarPointSplit.lean`
:164, :217) and (FP) `WeakBckwdsDevStaticConeFarPointLimitStatement`
(`WeakBckwdsDevStaticConeFarChartSplit.lean:87`), each with the one extra hypothesis
`A₀ ≤ weakBckwdsDevEarlyKernelSeparation X s₀ₖ zₖ` of (SL‴). The proofs are copies of
`weakBckwdsDevStaticConeFarSliceChart_of_slabLimit`, `…SlabFlat_of_slabLimit`
(`WeakBckwdsDevStaticConeSlabLimitSplit.lean:202, :260`) and J185's closer
`weakBckwdsDevStaticConeFarPointLimit_of_children` (`…FarPointSplit.lean:270`), threading the
extra hypothesis. Only the generic proved helpers `weakBckwdsDevSlabChart_capture`,
`slabLimit_precision_bounds`, `farPoint_precision_bounds`,
`weakBckwdsDevDist_lt_of_chartControlled` and `wideSlabRecentredChart_*` are cited.

## The children of (T‴), in dependency order

Content statements (each a frozen statement weakened in one place, so implied by its frozen
sibling): (SC‴), (KP-up‴), (KP-lo‴), (FX‴), (e12‴), (WC2‴), (D-K‴), (K1-a‴). The open children
are the nine steps between them, stated as implications:

1. (SC-F‴) (FP‴) ⇒ (SC‴) (150–250);
2. (KP-up‴-s) (FP‴) ⇒ (KP-up‴); (KP-lo‴-s) hKSL ∧ (FP‴) ⇒ (KP-lo‴); (e12‴-s) (FP‴) ⇒ (e12‴)
   (100–200 each);
3. (FX‴-s) (KP-lo‴) ∧ (KP-up‴) ⇒ (FX‴) (150–250);
4. (WC2‴-s) (SC‴) ⇒ (WC2‴) (PROVED here); (D-K‴-s), (K1-a‴-s) (SC‴) ∧ (FX‴) ⇒ (D-K‴), (K1-a‴)
   (150–250 each);
5. (sweep‴) (e12‴) ∧ (WC2‴) ∧ (D-K‴) ∧ (K1-a‴) ∧ (FX‴) ∧ (1‴) ⇒ hDevWA (150–300 plus the
   `x'`-threading copies; split further if needed).

The (T‴) glue `weakBckwdsDevEarlyFarTerminalRewiring_of_children` is PROVED over these nine, and
`…_of_openChildren` over the eight still open (WC2‴-s proved). The row-level bridge
`weakBckwdsDevEarlyKernelSeparation_ge_of_earlyFar` (PROVED) gives the early separation of points
near an early-far `x'`.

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
open TopologicalSpace (Opens)
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The ‴ far-point statements -/

variable (E) in
/-- **(FP-1‴)** The frozen (FP-1) `WeakBckwdsDevStaticConeFarSliceChartStatement` with the extra
hypothesis `A₀ ≤ weakBckwdsDevEarlyKernelSeparation X s₀ₖ zₖ` (`Cl_x_p_i_existence` (b),
line 7216, at `t* = T - 133`). Weaker than (FP-1); proved below from (SL‴). -/
def WeakBckwdsDevStaticConeFarSliceChartEarlyStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ C R : ℝ, 0 < R → ∃ A₀ : ℝ, ∀ D' : ℝ,
  ∀ φ : ℕ → ℕ, StrictMono φ →
  ∀ (s₀ : ℕ → ℝ) (z : ∀ k, (X (L.subsequence (φ k))).data.M),
    (∀ k, s₀ k ∈ Icc ((X (L.subsequence (φ k))).time - 131) (t (L.subsequence (φ k)))) →
    (∀ k, A₀ ≤
        (∫ w, weakBckwdsDevDist (X (L.subsequence (φ k))) (s₀ k) (z k) w
          ∂(conjugateKernelMeasure (X (L.subsequence (φ k))).data.S.base.metric
            (X (L.subsequence (φ k))).kernel (X (L.subsequence (φ k))).time
            (X (L.subsequence (φ k))).data.basepoint (s₀ k)))) →
    (∀ k, A₀ ≤ weakBckwdsDevEarlyKernelSeparation (X (L.subsequence (φ k))) (s₀ k) (z k)) →
    (∀ k, (∫ w, weakBckwdsDevDist (X (L.subsequence (φ k))) (s₀ k) (z k) w
          ∂(conjugateKernelMeasure (X (L.subsequence (φ k))).data.S.base.metric
            (X (L.subsequence (φ k))).kernel (X (L.subsequence (φ k))).time
            (X (L.subsequence (φ k))).data.basepoint (s₀ k))) ≤ D') →
    (∀ k j, |y (L.subsequence (φ k)) j (s₀ k) (z k)| ≤ C) →
    ∃ φ' : ℕ → ℕ, StrictMono φ' ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ᶠ k in atTop,
      ∃ Ψ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (𝓡 (Module.finrank ℝ E)) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (ModelChanged E (X (L.subsequence (φ (φ' k)))).data.M) ∞,
        Ψ.source = Metric.ball 0 R ∧
        Ψ 0 = (z (φ' k) : ModelChanged E (X (L.subsequence (φ (φ' k)))).data.M) ∧
        WideSlabChartControlled (X (L.subsequence (φ (φ' k)))) (s₀ (φ' k)) δ Ψ ∧
        ∀ w : (X (L.subsequence (φ (φ' k)))).data.M,
          weakBckwdsDevDist (X (L.subsequence (φ (φ' k)))) (s₀ (φ' k)) (z (φ' k)) w < R / 2 →
          ∃ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) R,
            Ψ v = (w : ModelChanged E (X (L.subsequence (φ (φ' k)))).data.M)

variable (E) in
/-- **(FP-2‴)** The frozen (FP-2) `WeakBckwdsDevStaticConeFarSlabFlatStatement` with the extra
hypothesis `A₀ ≤ weakBckwdsDevEarlyKernelSeparation X s₀ₖ zₖ`. Weaker than (FP-2); proved below
from (SL‴). -/
def WeakBckwdsDevStaticConeFarSlabFlatEarlyStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ C R : ℝ, 0 < R → ∃ A₀ : ℝ, ∀ D' : ℝ,
  ∀ φ : ℕ → ℕ, StrictMono φ →
  ∀ (s₀ : ℕ → ℝ) (z : ∀ k, (X (L.subsequence (φ k))).data.M),
    (∀ k, s₀ k ∈ Icc ((X (L.subsequence (φ k))).time - 131) (t (L.subsequence (φ k)))) →
    (∀ k, A₀ ≤
        (∫ w, weakBckwdsDevDist (X (L.subsequence (φ k))) (s₀ k) (z k) w
          ∂(conjugateKernelMeasure (X (L.subsequence (φ k))).data.S.base.metric
            (X (L.subsequence (φ k))).kernel (X (L.subsequence (φ k))).time
            (X (L.subsequence (φ k))).data.basepoint (s₀ k)))) →
    (∀ k, A₀ ≤ weakBckwdsDevEarlyKernelSeparation (X (L.subsequence (φ k))) (s₀ k) (z k)) →
    (∀ k, (∫ w, weakBckwdsDevDist (X (L.subsequence (φ k))) (s₀ k) (z k) w
          ∂(conjugateKernelMeasure (X (L.subsequence (φ k))).data.S.base.metric
            (X (L.subsequence (φ k))).kernel (X (L.subsequence (φ k))).time
            (X (L.subsequence (φ k))).data.basepoint (s₀ k))) ≤ D') →
    (∀ k j, |y (L.subsequence (φ k)) j (s₀ k) (z k)| ≤ C) →
    ∃ φ' : ℕ → ℕ, StrictMono φ' ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop,
      ∀ s ∈ Icc ((X (L.subsequence (φ (φ' k)))).time - 131) (t (L.subsequence (φ (φ' k)))),
      ∀ w : (X (L.subsequence (φ (φ' k)))).data.M,
        weakBckwdsDevDist (X (L.subsequence (φ (φ' k)))) (s₀ (φ' k)) (z (φ' k)) w < R →
        Real.sqrt (normSq0S ((X (L.subsequence (φ (φ' k)))).data.S.base.metric s) w 4
            ((X (L.subsequence (φ (φ' k)))).data.S.base.rm04 s w)) ≤ δ ∧
        ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
          (1 - δ) * (modelChangedMetric
              ((X (L.subsequence (φ (φ' k)))).data.S.base.metric (s₀ (φ' k)))).inner
              (w : ModelChanged E (X (L.subsequence (φ (φ' k)))).data.M) v v ≤
            (modelChangedMetric ((X (L.subsequence (φ (φ' k)))).data.S.base.metric s)).inner
              (w : ModelChanged E (X (L.subsequence (φ (φ' k)))).data.M) v v ∧
          (modelChangedMetric ((X (L.subsequence (φ (φ' k)))).data.S.base.metric s)).inner
              (w : ModelChanged E (X (L.subsequence (φ (φ' k)))).data.M) v v ≤
            (1 + δ) * (modelChangedMetric
              ((X (L.subsequence (φ (φ' k)))).data.S.base.metric (s₀ (φ' k)))).inner
              (w : ModelChanged E (X (L.subsequence (φ (φ' k)))).data.M) v v

variable (E) in
/-- **(FP‴) far-point limits, given early far-ness.** The frozen (FP)
`WeakBckwdsDevStaticConeFarPointLimitStatement` (`WeakBckwdsDevStaticConeFarChartSplit.lean:87`)
with the extra hypothesis `A₀ ≤ weakBckwdsDevEarlyKernelSeparation X s₀ₖ zₖ`. Weaker than (FP);
proved below from (SL‴). -/
def WeakBckwdsDevStaticConeFarPointLimitEarlyStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ C R : ℝ, 0 < R → ∃ A₀ : ℝ, ∀ D' : ℝ,
  ∀ φ : ℕ → ℕ, StrictMono φ →
  ∀ (s₀ : ℕ → ℝ) (z : ∀ k, (X (L.subsequence (φ k))).data.M),
    (∀ k, s₀ k ∈ Icc ((X (L.subsequence (φ k))).time - 131) (t (L.subsequence (φ k)))) →
    (∀ k, A₀ ≤
        (∫ w, weakBckwdsDevDist (X (L.subsequence (φ k))) (s₀ k) (z k) w
          ∂(conjugateKernelMeasure (X (L.subsequence (φ k))).data.S.base.metric
            (X (L.subsequence (φ k))).kernel (X (L.subsequence (φ k))).time
            (X (L.subsequence (φ k))).data.basepoint (s₀ k)))) →
    (∀ k, A₀ ≤ weakBckwdsDevEarlyKernelSeparation (X (L.subsequence (φ k))) (s₀ k) (z k)) →
    (∀ k, (∫ w, weakBckwdsDevDist (X (L.subsequence (φ k))) (s₀ k) (z k) w
          ∂(conjugateKernelMeasure (X (L.subsequence (φ k))).data.S.base.metric
            (X (L.subsequence (φ k))).kernel (X (L.subsequence (φ k))).time
            (X (L.subsequence (φ k))).data.basepoint (s₀ k))) ≤ D') →
    (∀ k j, |y (L.subsequence (φ k)) j (s₀ k) (z k)| ≤ C) →
    ∃ φ' : ℕ → ℕ, StrictMono φ' ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ᶠ k in atTop,
      ∃ Ψ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (𝓡 (Module.finrank ℝ E)) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (ModelChanged E (X (L.subsequence (φ (φ' k)))).data.M) ∞,
        Ψ.source = Metric.ball 0 R ∧
        Ψ 0 = (z (φ' k) : ModelChanged E (X (L.subsequence (φ (φ' k)))).data.M) ∧
        (∀ s ∈ Icc ((X (L.subsequence (φ (φ' k)))).time - 131) (t (L.subsequence (φ (φ' k)))),
          WideSlabChartControlled (X (L.subsequence (φ (φ' k)))) s δ Ψ ∧
          ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) R,
            Real.sqrt (normSq0S ((X (L.subsequence (φ (φ' k)))).data.S.base.metric s) (Ψ v) 4
              ((X (L.subsequence (φ (φ' k)))).data.S.base.rm04 s (Ψ v))) ≤ δ) ∧
        ∀ w : (X (L.subsequence (φ (φ' k)))).data.M,
          weakBckwdsDevDist (X (L.subsequence (φ (φ' k)))) (s₀ (φ' k)) (z (φ' k)) w < R / 2 →
          ∃ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) R,
            Ψ v = (w : ModelChanged E (X (L.subsequence (φ (φ' k)))).data.M)


variable (E) in
/-- **(SC‴) far smooth flat convergence, given early far-ness.** The frozen (SC)
`WeakBckwdsDevStaticConeFarFlatStatement` (`WeakBckwdsDevStaticConeLimitSplit.lean:91`) with the
extra hypothesis `A₀ ≤ weakBckwdsDevEarlyKernelSeparation X s₀ z` (the separation of `(z, s₀)`
from the pole at `T - 133`). Weaker than (SC). *Why true.* (SC)'s proof, with the far-point step
of (FP‴); the early separation is only used through (SL‴), in (b-1‴). -/
def WeakBckwdsDevStaticConeFarFlatEarlyStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ C η : ℝ, 0 < η → ∀ ρ : ℝ, 0 < ρ → ∃ A₀ : ℝ, ∀ D' : ℝ,
    ∀ᶠ k in atTop,
    ∀ s₀ ∈ Icc ((X (L.subsequence k)).time - 131) (t (L.subsequence k)),
    ∀ z : (X (L.subsequence k)).data.M,
      A₀ ≤
        (∫ w, weakBckwdsDevDist (X (L.subsequence k)) s₀ z w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (X (L.subsequence k)).data.basepoint s₀)) →
      A₀ ≤ weakBckwdsDevEarlyKernelSeparation (X (L.subsequence k)) s₀ z →
      (∫ w, weakBckwdsDevDist (X (L.subsequence k)) s₀ z w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (X (L.subsequence k)).data.basepoint s₀)) ≤ D' →
      (∀ j, |y (L.subsequence k) j s₀ z| ≤ C) →
      (∃ Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (𝓡 (Module.finrank ℝ E)) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (ModelChanged E (X (L.subsequence k)).data.M) ∞,
        Φ.source = Metric.ball 0 ρ ∧ Φ 0 = (z : ModelChanged E (X (L.subsequence k)).data.M) ∧
        ∀ s ∈ Icc ((X (L.subsequence k)).time - 131) (t (L.subsequence k)),
          WideSlabChartControlled (X (L.subsequence k)) s η Φ) ∧
      ∀ s ∈ Icc ((X (L.subsequence k)).time - 131) (X (L.subsequence k)).time,
      ∀ s' ∈ Icc ((X (L.subsequence k)).time - 131) (X (L.subsequence k)).time,
      ∀ w : (X (L.subsequence k)).data.M,
        weakBckwdsDevDist (X (L.subsequence k)) s' z w < ρ →
        Real.sqrt (normSq0S ((X (L.subsequence k)).data.S.base.metric s) w 4
          ((X (L.subsequence k)).data.S.base.rm04 s w)) ≤ η


/-! ## Step 1: (FP‴) ⇐ (SL‴) -/

/-- **(FP-1‴) from (SL‴).** Copy of `weakBckwdsDevStaticConeFarSliceChart_of_slabLimit`. -/
theorem weakBckwdsDevStaticConeFarSliceChartEarly_of_slabLimitEarly
    (hI : WeakBckwdsDevSlabLimitEarlyStatement.{u} E) :
    WeakBckwdsDevStaticConeFarSliceChartEarlyStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL C R hR
  obtain ⟨A₀, hA⟩ := hI n hdim h2n Y X D ε y U ψ hrows t ht L hL C R hR
  refine ⟨A₀, fun D' φ hφ s₀ z hs₀ hlo hearly hup hy => ?_⟩
  obtain ⟨φ', hφ', χ, w, η, hw, hη, hev⟩ := hA D' φ hφ s₀ z hs₀ hlo hearly hup hy
  refine ⟨φ', hφ', fun δ hδ hδ1 => ?_⟩
  have hwR : ∀ᶠ k in atTop, ‖w k‖ < R :=
    (tendsto_norm_zero.comp hw).eventually (gt_mem_nhds hR)
  have hηs : ∀ᶠ k in atTop, η k < min (δ / 2) (1 / 4) :=
    hη.eventually (gt_mem_nhds (lt_min (by positivity) (by norm_num)))
  filter_upwards [hev, hwR, hηs] with k hk hwk hηk
  obtain ⟨hsrc, hzk, hctl⟩ := hk
  have hη2 : η k < δ / 2 := hηk.trans_le (min_le_left _ _)
  have hη4 : η k < 1 / 4 := hηk.trans_le (min_le_right _ _)
  have hsub : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) R,
      x + w k ∈ (χ k).source := by
    intro x hx
    rw [hsrc, mem_ball_zero_iff]
    rw [mem_ball_zero_iff] at hx
    calc ‖x + w k‖ ≤ ‖x‖ + ‖w k‖ := norm_add_le _ _
      _ < 4 * R := by linarith
  have hsrc' := wideSlabRecentredChart_source (χ k) (w k) (Metric.ball 0 R) Metric.isOpen_ball hsub
  have hw4 : w k ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (4 * R) := by
    rw [mem_ball_zero_iff]
    linarith
  have hη0 : 0 ≤ η k :=
    (Real.sqrt_nonneg _).trans ((hctl (s₀ (φ' k)) (hs₀ (φ' k))).2 (w k) hw4)
  have hctlΨ : WideSlabChartControlled (X (L.subsequence (φ (φ' k)))) (s₀ (φ' k)) (η k)
      (wideSlabRecentredChart (χ k) (w k) (Metric.ball 0 R) Metric.isOpen_ball) := by
    intro x hx v
    rw [hsrc'] at hx
    rw [wideSlabRecentredChart_mfderiv (χ k) (w k) (Metric.ball 0 R) Metric.isOpen_ball (hsub x hx)]
    exact (hctl (s₀ (φ' k)) (hs₀ (φ' k))).1 (x + w k) (hsub x hx) v
  have h0 : wideSlabRecentredChart (χ k) (w k) (Metric.ball 0 R) Metric.isOpen_ball 0 =
      (z (φ' k) : ModelChanged E (X (L.subsequence (φ (φ' k)))).data.M) := by
    rw [wideSlabRecentredChart_apply, zero_add, hzk]
  refine ⟨wideSlabRecentredChart (χ k) (w k) (Metric.ball 0 R) Metric.isOpen_ball, hsrc', h0,
    hctlΨ.mono hη0 (by linarith) hδ1, fun w' hw' => ?_⟩
  obtain ⟨v, hv, hvw⟩ := weakBckwdsDevSlabChart_capture (L := 2 * R / 3) hη4.le
    (by positivity) (by linarith) _ hsrc' hctlΨ h0
    (by linarith : weakBckwdsDevDist _ (s₀ (φ' k)) (z (φ' k)) w' < 3 / 4 * (2 * R / 3))
  exact ⟨v, Metric.ball_subset_ball (by linarith) hv, hvw⟩

/-- **(FP-2‴) from (SL‴).** Copy of `weakBckwdsDevStaticConeFarSlabFlat_of_slabLimit`. -/
theorem weakBckwdsDevStaticConeFarSlabFlatEarly_of_slabLimitEarly
    (hI : WeakBckwdsDevSlabLimitEarlyStatement.{u} E) :
    WeakBckwdsDevStaticConeFarSlabFlatEarlyStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL C R hR
  obtain ⟨A₀, hA⟩ := hI n hdim h2n Y X D ε y U ψ hrows t ht L hL C R hR
  refine ⟨A₀, fun D' φ hφ s₀ z hs₀ hlo hearly hup hy => ?_⟩
  obtain ⟨φ', hφ', χ, w, η, hw, hη, hev⟩ := hA D' φ hφ s₀ z hs₀ hlo hearly hup hy
  refine ⟨φ', hφ', fun δ hδ => ?_⟩
  have hwR : ∀ᶠ k in atTop, ‖w k‖ < R :=
    (tendsto_norm_zero.comp hw).eventually (gt_mem_nhds hR)
  have hηs : ∀ᶠ k in atTop, η k < min (δ / 8) (1 / 8) :=
    hη.eventually (gt_mem_nhds (lt_min (by positivity) (by norm_num)))
  filter_upwards [hev, hwR, hηs] with k hk hwk hηk
  obtain ⟨hsrc, hzk, hctl⟩ := hk
  have hη8 : η k ≤ δ / 8 := (hηk.trans_le (min_le_left _ _)).le
  have hη18 : η k ≤ 1 / 8 := (hηk.trans_le (min_le_right _ _)).le
  have hsub : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (2 * R),
      x + w k ∈ (χ k).source := by
    intro x hx
    rw [hsrc, mem_ball_zero_iff]
    rw [mem_ball_zero_iff] at hx
    calc ‖x + w k‖ ≤ ‖x‖ + ‖w k‖ := norm_add_le _ _
      _ < 4 * R := by linarith
  have hsrc' :=
    wideSlabRecentredChart_source (χ k) (w k) (Metric.ball 0 (2 * R)) Metric.isOpen_ball hsub
  have hw4 : w k ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (4 * R) := by
    rw [mem_ball_zero_iff]
    linarith
  have hη0 : 0 ≤ η k :=
    (Real.sqrt_nonneg _).trans ((hctl (s₀ (φ' k)) (hs₀ (φ' k))).2 (w k) hw4)
  have hctlΨ : WideSlabChartControlled (X (L.subsequence (φ (φ' k)))) (s₀ (φ' k)) (η k)
      (wideSlabRecentredChart (χ k) (w k) (Metric.ball 0 (2 * R)) Metric.isOpen_ball) := by
    intro x hx v
    rw [hsrc'] at hx
    rw [wideSlabRecentredChart_mfderiv (χ k) (w k) (Metric.ball 0 (2 * R)) Metric.isOpen_ball
      (hsub x hx)]
    exact (hctl (s₀ (φ' k)) (hs₀ (φ' k))).1 (x + w k) (hsub x hx) v
  have h0 : wideSlabRecentredChart (χ k) (w k) (Metric.ball 0 (2 * R)) Metric.isOpen_ball 0 =
      (z (φ' k) : ModelChanged E (X (L.subsequence (φ (φ' k)))).data.M) := by
    rw [wideSlabRecentredChart_apply, zero_add, hzk]
  intro s hs w' hw'
  obtain ⟨x, hx, hxw⟩ := weakBckwdsDevSlabChart_capture (L := 4 * R / 3) (by linarith)
    (by positivity) (by linarith) _ hsrc' hctlΨ h0
    (by linarith : weakBckwdsDevDist _ (s₀ (φ' k)) (z (φ' k)) w' < 3 / 4 * (4 * R / 3))
  have hx2 : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (2 * R) :=
    Metric.ball_subset_ball (by linarith) hx
  have hxs := hsub x hx2
  have hq : χ k (x + w k) =
      (w' : ModelChanged E (X (L.subsequence (φ (φ' k)))).data.M) := hxw
  have hx4 : x + w k ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (4 * R) :=
    hsrc ▸ hxs
  refine ⟨?_, fun v => ?_⟩
  · have hc := (hctl s hs).2 (x + w k) hx4
    rw [hq] at hc
    exact hc.trans (by linarith)
  · have htgt : (w' : ModelChanged E (X (L.subsequence (φ (φ' k)))).data.M) ∈ (χ k).target :=
      hq ▸ (χ k).map_source' hxs
    have hsymm : (χ k).symm
        (w' : ModelChanged E (X (L.subsequence (φ (φ' k)))).data.M) = x + w k := by
      rw [← hq]
      exact (χ k).left_inv' hxs
    set u := mfderiv (𝓡 (Module.finrank ℝ E)) (𝓡 (Module.finrank ℝ E)) (χ k).symm
      (w' : ModelChanged E (X (L.subsequence (φ (φ' k)))).data.M) v with hu
    have hinv : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
        (𝓡 (Module.finrank ℝ E)) (χ k) (x + w k) u = v := by
      have h := RicciFlow.Geometry.mfderiv_apply_mfderiv_symm_apply (χ k) htgt v
      rw [hsymm] at h
      exact h
    have key : ∀ r : ℝ,
        (modelChangedMetric ((X (L.subsequence (φ (φ' k)))).data.S.base.metric r)).inner
          (w' : ModelChanged E (X (L.subsequence (φ (φ' k)))).data.M) v v =
        (modelChangedMetric ((X (L.subsequence (φ (φ' k)))).data.S.base.metric r)).inner
          (χ k (x + w k))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
            (𝓡 (Module.finrank ℝ E)) (χ k) (x + w k) u)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
            (𝓡 (Module.finrank ℝ E)) (χ k) (x + w k) u) := by
      intro r
      rw [hinv, hq]
    obtain ⟨a1, a2⟩ := (hctl s hs).1 (x + w k) hxs u
    obtain ⟨b1, b2⟩ := (hctl (s₀ (φ' k)) (hs₀ (φ' k))).1 (x + w k) hxs u
    obtain ⟨e1, e2⟩ := slabLimit_precision_bounds hδ hη0 hη8 hη18
    have hN0 : 0 ≤ ‖u‖ ^ 2 := by positivity
    have hlo0 : 0 ≤ (1 - η k) ^ 2 * ‖u‖ ^ 2 := by positivity
    rw [key s, key (s₀ (φ' k))]
    constructor
    · rcases le_or_gt 1 δ with h1 | h1
      · exact (mul_le_mul_of_nonneg_right (show 1 - δ ≤ 0 by linarith) (hlo0.trans b1)).trans
          (by rw [zero_mul]; exact hlo0.trans a1)
      · calc _ ≤ (1 - δ) * ((1 + η k) ^ 2 * ‖u‖ ^ 2) :=
              mul_le_mul_of_nonneg_left b2 (by linarith)
          _ = ((1 - δ) * (1 + η k) ^ 2) * ‖u‖ ^ 2 := by ring
          _ ≤ (1 - η k) ^ 2 * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right e2 hN0
          _ ≤ _ := a1
    · calc _ ≤ (1 + η k) ^ 2 * ‖u‖ ^ 2 := a2
        _ ≤ ((1 + δ) * (1 - η k) ^ 2) * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right e1 hN0
        _ = (1 + δ) * ((1 - η k) ^ 2 * ‖u‖ ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left b1 (by linarith)

/-- **(FP‴) from (FP-1‴) and (FP-2‴).** Copy of J185's closer
`weakBckwdsDevStaticConeFarPointLimit_of_children`, threading the early separation. -/
theorem weakBckwdsDevStaticConeFarPointLimitEarly_of_children
    (h1 : WeakBckwdsDevStaticConeFarSliceChartEarlyStatement.{u} E)
    (h2 : WeakBckwdsDevStaticConeFarSlabFlatEarlyStatement.{u} E) :
    WeakBckwdsDevStaticConeFarPointLimitEarlyStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL C R hR
  obtain ⟨A₁, hA₁⟩ := h1 n hdim h2n Y X D ε y U ψ hrows t ht L hL C R hR
  obtain ⟨A₂, hA₂⟩ := h2 n hdim h2n Y X D ε y U ψ hrows t ht L hL C (2 * R) (by positivity)
  refine ⟨max A₁ A₂, fun D' φ hφ s₀ z hs₀ hlo hearly hup hy => ?_⟩
  obtain ⟨φ₁, hφ₁, hc₁⟩ := hA₁ D' φ hφ s₀ z hs₀
    (fun k => (le_max_left _ _).trans (hlo k)) (fun k => (le_max_left _ _).trans (hearly k))
    hup hy
  obtain ⟨φ₂, hφ₂, hc₂⟩ := hA₂ D' (φ ∘ φ₁) (hφ.comp hφ₁) (fun k => s₀ (φ₁ k))
    (fun k => z (φ₁ k)) (fun k => hs₀ (φ₁ k))
    (fun k => (le_max_right _ _).trans (hlo (φ₁ k)))
    (fun k => (le_max_right _ _).trans (hearly (φ₁ k))) (fun k => hup (φ₁ k))
    (fun k => hy (φ₁ k))
  refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, fun δ hδ hδ1 => ?_⟩
  have hδ4 : 0 < δ / 4 := by positivity
  obtain ⟨e1, e2⟩ := farPoint_precision_bounds hδ hδ1
  have hR2 : (1 + δ / 4) * R ≤ 2 * R := by nlinarith
  filter_upwards [hφ₂.tendsto_atTop.eventually (hc₁ (δ / 4) hδ4 (by linarith)), hc₂ (δ / 4) hδ4]
    with k hk1 hk2
  dsimp only [Function.comp_apply] at hk1 hk2 ⊢
  obtain ⟨Ψ, hsrc, h0, hctl, hcap⟩ := hk1
  refine ⟨Ψ, hsrc, h0, fun s hs => ⟨fun x hx v => ?_, fun v hv => ?_⟩, hcap⟩
  · have hd := weakBckwdsDevDist_lt_of_chartControlled hδ4.le Ψ hsrc hctl (hsrc ▸ hx)
    rw [h0] at hd
    obtain ⟨hlo', hhi'⟩ := (hk2 s hs (Ψ x) (hd.trans_le hR2)).2
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
        (𝓡 (Module.finrank ℝ E)) Ψ x v)
    obtain ⟨c1, c2⟩ := hctl x hx v
    have hv0 : 0 ≤ ‖v‖ ^ 2 := by positivity
    constructor
    · calc _ ≤ (1 - δ / 4) ^ 3 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right e1 hv0
        _ = (1 - δ / 4) * ((1 - δ / 4) ^ 2 * ‖v‖ ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left c1 (by linarith)
        _ ≤ _ := hlo'
    · calc _ ≤ _ := hhi'
        _ ≤ (1 + δ / 4) * ((1 + δ / 4) ^ 2 * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left c2 (by linarith)
        _ = (1 + δ / 4) ^ 3 * ‖v‖ ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right e2 hv0
  · have hd := weakBckwdsDevDist_lt_of_chartControlled hδ4.le Ψ hsrc hctl hv
    rw [h0] at hd
    exact (hk2 s hs (Ψ v) (hd.trans_le hR2)).1.trans (by linarith)

/-- **(FP‴) from (SL‴).** -/
theorem weakBckwdsDevStaticConeFarPointLimitEarly_of_slabLimitEarly
    (hI : WeakBckwdsDevSlabLimitEarlyStatement.{u} E) :
    WeakBckwdsDevStaticConeFarPointLimitEarlyStatement.{u} E :=
  weakBckwdsDevStaticConeFarPointLimitEarly_of_children
    (weakBckwdsDevStaticConeFarSliceChartEarly_of_slabLimitEarly hI)
    (weakBckwdsDevStaticConeFarSlabFlatEarly_of_slabLimitEarly hI)

/-- **Early far-ness gives the early separation of nearby points.** If `x'` is far at `T - 133`
by `A` and `∫ d_{s₀}(z, ·) dν_{x', T; s₀} ≤ C`, then
`A - C ≤ weakBckwdsDevEarlyKernelSeparation X s₀ z`: `weakBckwdsDevKernelFar_repointed_of_close`
(J641) followed by `weakBckwdsDevEarlyKernelSeparation_ge_of_test` (J656). This is how every ‴
consumer below feeds (SC‴) and (FP‴). -/
theorem weakBckwdsDevEarlyKernelSeparation_ge_of_earlyFar (X : ClosedUnitRicciSource.{u} E)
    (hreg : Icc X.kernelStart X.time ⊆ X.domain.regular) {s₀ A C : ℝ} {x' z : X.data.M}
    (has : X.kernelStart ≤ X.time - 133) (hss : X.time - 133 < s₀) (hsT : s₀ ≤ X.time)
    (hfar : WeakBckwdsDevKernelFar X (X.time - 133) A x')
    (hclose : ∫ w, weakBckwdsDevDist X s₀ z w
        ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time x' s₀) ≤ C) :
    A - C ≤ weakBckwdsDevEarlyKernelSeparation X s₀ z := by
  obtain ⟨h, hh, hA⟩ := weakBckwdsDevKernelFar_repointed_of_close X hreg has hss hsT hfar hclose
  exact weakBckwdsDevEarlyKernelSeparation_ge_of_test X has hss.le hsT h hh hA

/-! ## The ‴ consumer statements

Each is a frozen statement made weaker in one place, so each is implied by its frozen sibling
(for the `x'`-statements: early far-ness at `T - 133` gives far-ness at `t` by
`weakBckwdsDevKernelFar_of_earlier`, once `D ≥ 133`). Where a ‴ proof applies (SC‴) or (FP‴) at
a point `z` near `x'` (`∫ d_{s₀}(z, ·) dν_{x', T; s₀} ≤ C`), the early separation of `z` is
`≥ A - C` by `weakBckwdsDevKernelFar_repointed_of_close` and
`weakBckwdsDevEarlyKernelSeparation_ge_of_test`. Where it applies them at a point `z'` of time
`s₀ ≤ s` instead of the hypothesis point `(q, s)`, use the reproduction formula
`ν_{q, s; T-133} = ∫ ν_{z, s₀; T-133} dν_{q, s; s₀}(z)` and the `1`-Lipschitz dependence of
`weakBckwdsDevEarlyKernelSeparation X s₀ z` on `z` for `d_{s₀}` (W₁ monotonicity). -/

variable (E) in
/-- **(KP-up‴)** The frozen (KP-up) `WeakBckwdsDevStaticConeFarMomentUpperStatement`
(`WeakBckwdsDevStaticConeFarKernelSplit.lean:122`) with the far point `x'` far at `T - 133`
(`WeakBckwdsDevKernelFar (X i) (Tᵢ - 133) A (x' i)`) instead of at `tᵢ`. -/
def WeakBckwdsDevStaticConeFarMomentUpperEarlyStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ C₀ : ℝ, ∃ B A₁ : ℝ, ∀ A : ℝ, A₁ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) ((X i).time - 133) A (x' i) ∧ ∀ j, y i j (X i).time (x' i) = 0) →
    ∀ᶠ k in atTop,
    ∀ s₀ ∈ Icc ((X (L.subsequence k)).time - 131) (t (L.subsequence k)),
    ∀ q : (X (L.subsequence k)).data.M,
      (∫ w, weakBckwdsDevDist (X (L.subsequence k)) (t (L.subsequence k)) q w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (x' (L.subsequence k)) (t (L.subsequence k)))) ≤ C₀ →
      (∫ w, weakBckwdsDevDist (X (L.subsequence k)) s₀ q w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (x' (L.subsequence k)) s₀)) ≤ B

variable (E) in
/-- **(KP-lo‴)** The frozen (KP-lo′) `WeakBckwdsDevStaticConeBaseMomentLowerStatement'`
(`WeakBckwdsDevStaticConeBaseMomentLowerProof.lean:67`) with the extra hypothesis
`A₀ ≤ weakBckwdsDevEarlyKernelSeparation X t q`. -/
def WeakBckwdsDevStaticConeBaseMomentLowerEarlyStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ Cy : ℝ, ∃ B A₀ : ℝ, ∀ D' : ℝ, ∀ᶠ k in atTop,
    ∀ s₀ ∈ Icc ((X (L.subsequence k)).time - 131) (t (L.subsequence k)),
    ∀ q : (X (L.subsequence k)).data.M,
      A₀ ≤ (∫ w, weakBckwdsDevDist (X (L.subsequence k)) (t (L.subsequence k)) q w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (X (L.subsequence k)).data.basepoint (t (L.subsequence k)))) →
      A₀ ≤ weakBckwdsDevEarlyKernelSeparation (X (L.subsequence k)) (t (L.subsequence k)) q →
      (∫ w, weakBckwdsDevDist (X (L.subsequence k)) (t (L.subsequence k)) q w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (X (L.subsequence k)).data.basepoint (t (L.subsequence k)))) ≤ D' →
      (∀ j, |y (L.subsequence k) j (t (L.subsequence k)) q| ≤ Cy) →
      (∫ w, weakBckwdsDevDist (X (L.subsequence k)) (t (L.subsequence k)) q w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (X (L.subsequence k)).data.basepoint (t (L.subsequence k)))) - B ≤
        ∫ w, weakBckwdsDevDist (X (L.subsequence k)) s₀ q w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (X (L.subsequence k)).data.basepoint s₀)

variable (E) in
/-- **(FX‴)** The frozen (FX) `WeakBckwdsDevStaticConeFarKernelStatement`
(`WeakBckwdsDevStaticConeLimitSplit.lean:148`) with `x'` far at `T - 133` instead of at `t`. -/
def WeakBckwdsDevStaticConeFarKernelEarlyStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ C : ℝ, ∃ B A₁ : ℝ, ∀ A : ℝ, A₁ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) ((X i).time - 133) A (x' i) ∧ ∀ j, y i j (X i).time (x' i) = 0) →
    ∀ᶠ k in atTop,
    ∀ s₀ ∈ Icc ((X (L.subsequence k)).time - 131) (t (L.subsequence k)),
    ∀ z : (X (L.subsequence k)).data.M,
      (∫ w, weakBckwdsDevDist (X (L.subsequence k)) s₀ z w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (x' (L.subsequence k)) s₀)) ≤ C →
      A / 2 - B ≤
        (∫ w, weakBckwdsDevDist (X (L.subsequence k)) s₀ z w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (X (L.subsequence k)).data.basepoint s₀)) ∧
      (∫ w, weakBckwdsDevDist (X (L.subsequence k)) s₀ z w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (X (L.subsequence k)).data.basepoint s₀)) ≤ R + B ∧
      ∀ j, |y (L.subsequence k) j s₀ z| ≤ B

variable (E) in
/-- **(e12‴)** The frozen (e12) `WeakBckwdsDevFarCentreEarlyChartStatement`
(`WeakBckwdsDevNoExpansionFarEarlyChartProof.lean:91`) with `x'` far at `T - 133` instead of at
`t`. -/
def WeakBckwdsDevFarCentreEarlyChartEarlyStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ η₀ : ℝ, 0 < η₀ → ∀ r₁ : ℝ, 0 < r₁ →
  ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) ((X i).time - 133) A (x' i) ∧ ∀ j, y i j (X i).time (x' i) = 0) →
    ∀ᶠ i in atTop, ∀ z : (X (L.subsequence i)).data.M,
      IsHnCenter (X (L.subsequence i)).data.S.base.metric (X (L.subsequence i)).kernel
        (x' (L.subsequence i)) (X (L.subsequence i)).time (t (L.subsequence i)) z →
      ∃ Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (𝓡 (Module.finrank ℝ E)) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (ModelChanged E (X (L.subsequence i)).data.M) ∞,
        Φ.source = Metric.ball 0 r₁ ∧
        Φ 0 = (z : ModelChanged E (X (L.subsequence i)).data.M) ∧
        ∀ s ∈ Icc ((X (L.subsequence i)).time - 131) (t (L.subsequence i)),
          WideSlabChartControlled (X (L.subsequence i)) s η₀ Φ ∧
          ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) r₁,
            Real.sqrt (normSq0S ((X (L.subsequence i)).data.S.base.metric s) (Φ v) 4
              ((X (L.subsequence i)).data.S.base.rm04 s (Φ v))) ≤ η₀

variable (E) in
/-- **(WC2‴)** The frozen (WC2) `WeakBckwdsDevWideSlabFarChartStatement`
(`WeakBckwdsDevWideSlabWorldlineChartSplit.lean:128`) with the extra hypothesis
`A₀ ≤ weakBckwdsDevEarlyKernelSeparation X (T - 125) z`. -/
def WeakBckwdsDevWideSlabFarChartEarlyStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ C η : ℝ, 0 < η → ∀ ρ : ℝ, 0 < ρ → ∃ A₀ : ℝ, ∀ D' : ℝ,
    ∀ᶠ k in atTop, ∀ z : (X (L.subsequence k)).data.M,
      A₀ ≤
        (∫ w, weakBckwdsDevDist (X (L.subsequence k)) ((X (L.subsequence k)).time - 125) z w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (X (L.subsequence k)).data.basepoint ((X (L.subsequence k)).time - 125))) →
      A₀ ≤ weakBckwdsDevEarlyKernelSeparation (X (L.subsequence k))
        ((X (L.subsequence k)).time - 125) z →
      (∫ w, weakBckwdsDevDist (X (L.subsequence k)) ((X (L.subsequence k)).time - 125) z w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (X (L.subsequence k)).data.basepoint ((X (L.subsequence k)).time - 125))) ≤ D' →
      (∀ j, |y (L.subsequence k) j ((X (L.subsequence k)).time - 125) z| ≤ C) →
      ∃ Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (𝓡 (Module.finrank ℝ E)) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (ModelChanged E (X (L.subsequence k)).data.M) ∞,
        Φ.source = Metric.ball 0 ρ ∧ Φ 0 = (z : ModelChanged E (X (L.subsequence k)).data.M) ∧
        ∀ τ ∈ Icc (120 : ℝ) 130,
          WideSlabChartControlled (X (L.subsequence k)) ((X (L.subsequence k)).time - τ) η Φ

variable (E) in
/-- **(D-K‴)** The frozen (D-K) `WeakBckwdsDevWideSlabCentreCurvStatement`
(`WeakBckwdsDevWideSlabCentreDriftProof.lean:77`) with `x'` far at `T - 133` instead of at
`t`. -/
def WeakBckwdsDevWideSlabCentreCurvEarlyStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ r : ℝ, 0 < r →
  ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) ((X i).time - 133) A (x' i) ∧ ∀ j, y i j (X i).time (x' i) = 0) →
    ∀ c : ∀ i, (X i).data.M,
    (∀ᶠ i in atTop, IsHnCenter (X i).data.S.base.metric (X i).kernel (x' i) (X i).time
      ((X i).time - 125) (c i)) →
    ∀ᶠ k in atTop,
      ∀ s ∈ Icc ((X (L.subsequence k)).time - 130) ((X (L.subsequence k)).time - 120),
      ∀ w : (X (L.subsequence k)).data.M,
        riemannianEDistOf ((X (L.subsequence k)).data.S.base.metric s) (c (L.subsequence k)) w <
          ENNReal.ofReal r →
        RicciFlow.Pseudolocality.curvatureNorm ((X (L.subsequence k)).data.S.base.metric s) w ≤ 1

variable (E) in
/-- **(K1-a‴)** The frozen (K1-a) `WeakBckwdsDevFarKernelFlatBallStatement`
(`WeakBckwdsDevFarKernelMassBallSplit.lean:77`) with `x'` far at `T - 133` instead of at `t`. -/
def WeakBckwdsDevFarKernelFlatBallEarlyStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∃ A'₁ : ℝ, ∀ A' : ℝ, A'₁ ≤ A' → ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A →
    ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) ((X i).time - 133) A (x' i) ∧ ∀ j, y i j (X i).time (x' i) = 0) →
    ∀ᶠ i in atTop, ∃ z : (X (L.subsequence i)).data.M,
      4 / 5 ≤ (conjugateKernelMeasure (X (L.subsequence i)).data.S.base.metric
          (X (L.subsequence i)).kernel (X (L.subsequence i)).time (x' (L.subsequence i))
          (t (L.subsequence i))).real
        {w | weakBckwdsDevDist (X (L.subsequence i)) (t (L.subsequence i)) z w < A' / 4} ∧
      ∀ s ∈ Icc (t (L.subsequence i)) (X (L.subsequence i)).time,
        ∀ w : (X (L.subsequence i)).data.M,
          weakBckwdsDevDist (X (L.subsequence i)) (t (L.subsequence i)) z w < A' →
          Real.sqrt (normSq0S ((X (L.subsequence i)).data.S.base.metric s) w 4
            ((X (L.subsequence i)).data.S.base.rm04 s w)) ≤ 1

/-! ## The children of (T‴), in dependency order, and the glue -/

variable (E) in
/-- **(SC-F‴) (SC‴) from (FP‴)** (Bamler III, lines 7262–7283; Perelman pseudolocality). The
copy of `weakBckwdsDevStaticConeFarFlat_of_farPoint` (`WeakBckwdsDevStaticConeFarPointSplit.lean`
:135) with the early separation threaded: ‴ copies of (SCa-C)
`weakBckwdsDevStaticConeFarChart_of_farPoint` and (SCa-K)
`weakBckwdsDevStaticConeFarImageCurv_of_farPoint` (each applies (FP) to bad far points
`(s₀ₖ, zₖ)`, which now also carry the early separation), of J163's (SC-a) closer
`weakBckwdsDevStaticConeFarChartCurv_of_children` and of J152's (SC) closer
`weakBckwdsDevStaticConeFarFlat_of_children`, with the proved hypothesis-free (SC-P)
`weakBckwdsDevPseudolocalFlatBall`. *Why true.* The frozen route with one more hypothesis
carried along. Size 150–250 lines. -/
def WeakBckwdsDevStaticConeFarFlatEarlyOfFarPointStatement : Prop :=
  WeakBckwdsDevStaticConeFarPointLimitEarlyStatement.{u} E →
    WeakBckwdsDevStaticConeFarFlatEarlyStatement.{u} E

variable (E) in
/-- **(KP-up‴-s) (KP-up‴) from (FP‴).** Copy of `weakBckwdsDevKPup_of_bandSurvival'`'s
composition `weakBckwdsDevStaticConeFarMomentUpper_of_poleDrift` ∘
`weakBckwdsDevStaticConeFarPoleDrift_of_secondMoment weakBckwdsDevOffAxisPoleSecondMoment`, with
(FP‴) for (FP); `x'` early-far supplies the early separation at the points where (FP‴) is
applied. Size 100–200 lines. -/
def WeakBckwdsDevStaticConeFarMomentUpperEarlyOfFarPointStatement : Prop :=
  WeakBckwdsDevStaticConeFarPointLimitEarlyStatement.{u} E →
    WeakBckwdsDevStaticConeFarMomentUpperEarlyStatement.{u} E

variable (E) in
/-- **(KP-lo‴-s) (KP-lo‴) from hKSL and (FP‴).** Copy of `weakBckwdsDevKPlo'_of_bandSurvival'`'s
composition `weakBckwdsDevStaticConeBaseMomentLower'_of_slabSeparation hKSL` ∘
`weakBckwdsDevStaticConeBasePoleDrift_of_secondMoment weakBckwdsDevOffAxisPoleSecondMoment`, with
(FP‴) for (FP); the early separation of `(q, t)` is the new hypothesis of (KP-lo‴). hKSL is
opaque (J654). Size 100–200 lines. -/
def WeakBckwdsDevStaticConeBaseMomentLowerEarlyOfFarPointStatement : Prop :=
  WeakBckwdsDevStaticConeBaseKernelSeparationSlabStatement.{u} E →
    WeakBckwdsDevStaticConeFarPointLimitEarlyStatement.{u} E →
    WeakBckwdsDevStaticConeBaseMomentLowerEarlyStatement.{u} E

variable (E) in
/-- **(FX‴-s) (FX‴) from (KP-lo‴) and (KP-up‴).** Copy of
`weakBckwdsDevStaticConeFarKernel_of_children (weakBckwdsDevStaticConeFarKernelPersist_of_children'
hKPlo' hKPup fc) fc` with `fc = weakBckwdsDevStaticConeFarCoord_of_secondMoment
weakBckwdsDevStaticConeFarPoleSecondMoment` (proved). In the (KP) copy, (KP-lo‴) is applied at the
`H_n`-centre `q` of `ν_{x', T; t}`, whose early separation is `≥ A - √(2 H_n)` (repointed
far-ness of `x'` at `T - 133`). Size 150–250 lines. -/
def WeakBckwdsDevStaticConeFarKernelEarlyOfMomentsStatement : Prop :=
  WeakBckwdsDevStaticConeBaseMomentLowerEarlyStatement.{u} E →
    WeakBckwdsDevStaticConeFarMomentUpperEarlyStatement.{u} E →
    WeakBckwdsDevStaticConeFarKernelEarlyStatement.{u} E

variable (E) in
/-- **(e12‴-s) (e12‴) from (FP‴).** Copy of `weakBckwdsDevFarCentreEarlyChart_of_coordBound
weakBckwdsDevFarCentreCoordBound` (`WeakBckwdsDevCentreKernelDistProof.lean:117`) with (FP‴);
the `H_n`-centre at the slice `t` is close to `x'`, so it carries the early separation. Size
100–200 lines. -/
def WeakBckwdsDevFarCentreEarlyChartEarlyOfFarPointStatement : Prop :=
  WeakBckwdsDevStaticConeFarPointLimitEarlyStatement.{u} E →
    WeakBckwdsDevFarCentreEarlyChartEarlyStatement.{u} E

variable (E) in
/-- **(WC2‴-s) (WC2‴) from (SC‴).** Copy of `weakBckwdsDevWideSlabFarChart_of_staticCone`
(`WeakBckwdsDevStaticConeLimitSplit.lean:195`): (SC‴) at the slice `s₀ = T - 125`, with the
early separation passed through. PROVED below. -/
def WeakBckwdsDevWideSlabFarChartEarlyOfStaticConeStatement : Prop :=
  WeakBckwdsDevStaticConeFarFlatEarlyStatement.{u} E →
    WeakBckwdsDevWideSlabFarChartEarlyStatement.{u} E

/-- **(WC2‴-s) PROVED.** Copy of `weakBckwdsDevWideSlabFarChart_of_staticCone`. -/
theorem weakBckwdsDevWideSlabFarChartEarly_of_staticConeEarly :
    WeakBckwdsDevWideSlabFarChartEarlyOfStaticConeStatement.{u} E := by
  intro hSC n hdim h2n Y X D ε y U ψ hrows t ht L hL C η hη ρ hρ
  obtain ⟨A₀, h⟩ := hSC n hdim h2n Y X D ε y U ψ hrows t ht L hL C η hη ρ hρ
  refine ⟨A₀, fun D' => ?_⟩
  filter_upwards [h D'] with k hk z hlo hearly hup hy
  have hts := ht (L.subsequence k)
  obtain ⟨⟨Φ, hsrc, h0, hctl⟩, -⟩ := hk ((X (L.subsequence k)).time - 125)
    ⟨by linarith, by linarith [hts.2]⟩ z hlo hearly hup hy
  exact ⟨Φ, hsrc, h0, fun τ hτ => hctl _ ⟨by linarith [hτ.2], by linarith [hτ.1, hts.2]⟩⟩

variable (E) in
/-- **(D-K‴-s) (D-K‴) from (SC‴) and (FX‴).** Copy of
`weakBckwdsDevWideSlabCentreCurv_of_staticCone` (`WeakBckwdsDevStaticConeLimitSplit.lean:237`);
(SC‴) is applied at `H_n`-centres close to `x'`. Size 150–250 lines. -/
def WeakBckwdsDevWideSlabCentreCurvEarlyOfStaticConeStatement : Prop :=
  WeakBckwdsDevStaticConeFarFlatEarlyStatement.{u} E →
    WeakBckwdsDevStaticConeFarKernelEarlyStatement.{u} E →
    WeakBckwdsDevWideSlabCentreCurvEarlyStatement.{u} E

variable (E) in
/-- **(K1-a‴-s) (K1-a‴) from (SC‴) and (FX‴).** Copy of
`weakBckwdsDevFarKernelFlatBall_of_staticCone` (`WeakBckwdsDevStaticConeLimitSplit.lean:276`);
(SC‴) is applied at points close to `x'`. Size 150–250 lines. -/
def WeakBckwdsDevFarKernelFlatBallEarlyOfStaticConeStatement : Prop :=
  WeakBckwdsDevStaticConeFarFlatEarlyStatement.{u} E →
    WeakBckwdsDevStaticConeFarKernelEarlyStatement.{u} E →
    WeakBckwdsDevFarKernelFlatBallEarlyStatement.{u} E

variable (E) in
/-- **(sweep‴) the terminal with `x'` from (1‴)** (Bamler III, lines 7240–7298). hDevWA from
(e12‴), (WC2‴), (D-K‴), (K1-a‴), (FX‴) and (1‴). The J646 terminal composition
(`weakBckwdsFlatDevelopmentWA_of_bandSurvival'`, `WeakBckwdsDevSlabFarLimitFlatBandPrime.lean:219`)
with ‴ copies of its `x'`-consumers: `weakBckwdsDevWideSlabWorldlinePoint_of_staticCone`,
`weakBckwdsDevWideSlabWorldlineChart_of_children`, `weakBckwdsDevWideSlabCentreDrift_of_children`
(with the proved `weakBckwdsDevWideSlabRowDrift`), `weakBckwdsDevFarKernelMassBall_of_children`
(with the proved `weakBckwdsDevFarPStarContainment`),
`weakBckwdsDevNoExpansionFarKernelConcentration_of_massBall`,
`weakBckwdsDevNoExpansionCurvBallSliceChart_of_centreChart`, `…FarEarlyChart_of_centreChart`,
`weakBckwdsDevFarWorldlineCurv_of_farEarlyChart`, `…FarCoordBound_of_worldlineCurv_lipI`, and of
the terminal chain `weakBckwdsFlatDevelopmentWA_of_sweepSlab_of_capture'` →
`…_of_sweep_of_capture'` → … → `weakBckwdsFlatDevelopmentWA_of_children_of_capture'`
(`WeakBckwdsDevNoExpansionCapturePrimeConsumer.lean:183`), where `x'` is chosen by (1‴)
(`KernelFar` at `T - 133`) instead of by the proved (1). The far-ness-free leaves (lip, hVol,
hKDTime, hLapTime, `weakBckwdsDevWideSlabCentreLocate`) are the proved ones used there. *Why true.*
The source's route (`Cl_x_p_i_existence` at `t* = T - 133`); the conclusion is hDevWA. Size
150–300 lines for the sweep closers, plus the `x'`-threading copies of the intermediate closers
(split further if they exceed 400 lines). -/
def WeakBckwdsDevEarlyFarSweepTerminalStatement : Prop :=
  WeakBckwdsDevFarCentreEarlyChartEarlyStatement.{u} E →
    WeakBckwdsDevWideSlabFarChartEarlyStatement.{u} E →
    WeakBckwdsDevWideSlabCentreCurvEarlyStatement.{u} E →
    WeakBckwdsDevFarKernelFlatBallEarlyStatement.{u} E →
    WeakBckwdsDevStaticConeFarKernelEarlyStatement.{u} E →
    WeakBckwdsDevEarlyFarPointStatement.{u} E →
    WeakBckwdsFlatDevelopmentWAStatement.{u} E

/-- **(T‴) over its children.** (FP‴) ⇐ (SL‴) is step 1 above; (SC‴) ⇐ (FP‴) by (SC-F‴); then
(KP-up‴), (KP-lo‴) (over hKSL), (FX‴), (e12‴), (WC2‴), (D-K‴), (K1-a‴) and (sweep‴). -/
theorem weakBckwdsDevEarlyFarTerminalRewiring_of_children
    (hSCF : WeakBckwdsDevStaticConeFarFlatEarlyOfFarPointStatement.{u} E)
    (hKPup : WeakBckwdsDevStaticConeFarMomentUpperEarlyOfFarPointStatement.{u} E)
    (hKPlo : WeakBckwdsDevStaticConeBaseMomentLowerEarlyOfFarPointStatement.{u} E)
    (hFX : WeakBckwdsDevStaticConeFarKernelEarlyOfMomentsStatement.{u} E)
    (he12 : WeakBckwdsDevFarCentreEarlyChartEarlyOfFarPointStatement.{u} E)
    (hWC2 : WeakBckwdsDevWideSlabFarChartEarlyOfStaticConeStatement.{u} E)
    (hDK : WeakBckwdsDevWideSlabCentreCurvEarlyOfStaticConeStatement.{u} E)
    (hK1a : WeakBckwdsDevFarKernelFlatBallEarlyOfStaticConeStatement.{u} E)
    (hsweep : WeakBckwdsDevEarlyFarSweepTerminalStatement.{u} E) :
    WeakBckwdsDevEarlyFarTerminalRewiringStatement.{u} E := fun hSL hE hKSL =>
  let fp := weakBckwdsDevStaticConeFarPointLimitEarly_of_slabLimitEarly hSL
  let sc := hSCF fp
  let fx := hFX (hKPlo hKSL fp) (hKPup fp)
  hsweep (he12 fp) (hWC2 sc) (hDK sc fx) (hK1a sc fx) fx hE

/-- **(T‴) over its eight open children**, with (WC2‴-s) filled by
`weakBckwdsDevWideSlabFarChartEarly_of_staticConeEarly`. -/
theorem weakBckwdsDevEarlyFarTerminalRewiring_of_openChildren
    (hSCF : WeakBckwdsDevStaticConeFarFlatEarlyOfFarPointStatement.{u} E)
    (hKPup : WeakBckwdsDevStaticConeFarMomentUpperEarlyOfFarPointStatement.{u} E)
    (hKPlo : WeakBckwdsDevStaticConeBaseMomentLowerEarlyOfFarPointStatement.{u} E)
    (hFX : WeakBckwdsDevStaticConeFarKernelEarlyOfMomentsStatement.{u} E)
    (he12 : WeakBckwdsDevFarCentreEarlyChartEarlyOfFarPointStatement.{u} E)
    (hDK : WeakBckwdsDevWideSlabCentreCurvEarlyOfStaticConeStatement.{u} E)
    (hK1a : WeakBckwdsDevFarKernelFlatBallEarlyOfStaticConeStatement.{u} E)
    (hsweep : WeakBckwdsDevEarlyFarSweepTerminalStatement.{u} E) :
    WeakBckwdsDevEarlyFarTerminalRewiringStatement.{u} E :=
  weakBckwdsDevEarlyFarTerminalRewiring_of_children hSCF hKPup hKPlo hFX he12
    weakBckwdsDevWideSlabFarChartEarly_of_staticConeEarly hDK hK1a hsweep

end RicciFlow.Bamler.Structure
