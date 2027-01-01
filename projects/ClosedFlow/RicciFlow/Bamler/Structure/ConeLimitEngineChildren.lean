/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitEngineCone
import RicciFlow.Bamler.Structure.ConeLimitRowCompactness

/-! # The cone-limit engine closed over its three children

Skeleton node T3.ConeEngine. The frozen engine statement is
`SplitConeLimitStatement E k m Δ` (Bamler III, arXiv:2009.03243v2,
`RF-30-arxiv-2.tex`, `Thm_limit_from_almost_cone`, line 5742). The split
dimension `k` and the link dimension `m` are parameters. This file closes it
over three named children:

* **time normalization** `SplitConeLimitTimeShiftStatement`: the engine for
  rows with pole time `0` gives the engine for all rows (time translation of
  the closed sources);
* **row adapter and `ofConjugateHeatFlowSupport` alignment**: the kernel-slab
  pairs `ClosedUnitRicciSource.kernelSlabPair` (`ConeLimitRowAdapter`), and their
  `𝔽`-limit `exists_kernelSlabPair_limit` (`ConeLimitRowCompactness`). Both are
  proved, and they enter here as the proposition `KernelSlabPairLimit`;
* **almost-cone** `SplitConeLimitOfPairLimitStatement`: given an actual
  `𝔽`-limit of the row pairs, the rows have a cone limit.

The almost-cone child is stated over the actual `𝔽`-limit rather than over an
arbitrary `SplitStaticLimit`. The fields of `SplitStaticLimit` do not force
its `Limit` to be the whole regular part: an empty `Limit`, or a small open
piece of `R*`, satisfies all of them. So "every static limit carries the
cone" would be false.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The `𝔽`-limit conclusion of `exists_kernelSlabPair_limit`, as a proposition
about the rows. -/
def KernelSlabPairLimit [NeZero (Module.finrank ℝ E)] (X : ℕ → ClosedUnitRicciSource.{u} E)
    (h : ∀ i, (X i).HasRegularKernelSlab) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∃ R : MetricFlowPair.{u} (Iic (0 : ℝ)), R.times = Iic 0 ∧ R.flow.IsFutureContinuous ∧
      (∀ J ⊆ Iic (0 : ℝ),
        R.CompactnessBounds J (bamlerHn (Module.finrank ℝ E)) 0 (fun _ => 1) 1) ∧
      R.HasSingletonSlice 0 ∧
      ∃ C : MetricFlow.Correspondence.{u, u}
          (fun o => (varyingFamily
            (I := fun n => Icc (X (φ n)).kernelStart (X (φ n)).time)
            (fun n => (X (φ n)).kernelSlabPair (h (φ n))) R o).flow) (Iic (0 : ℝ)),
        (∀ t, CompleteSpace (C.Space t)) ∧ (∀ t, TopologicalSpace.SeparableSpace (C.Space t)) ∧
        ConvergesWithinOnCompacts (varyingFamily
            (I := fun n => Icc (X (φ n)).kernelStart (X (φ n)).time)
            (fun n => (X (φ n)).kernelSlabPair (h (φ n))) R) C ∅

/-- Split static rows with pole time zero have kernel starts tending to `-∞`. -/
theorem SplitStaticRows.kernelStart_tendsto_atBot {k : ℕ} {A : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} (h : SplitStaticRows k A X δ y)
    (htime : ∀ i, (X i).time = 0) :
    Tendsto (fun i => (X i).kernelStart) atTop atBot := by
  have hpos : Tendsto δ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h.tolerance_tendsto, Eventually.of_forall h.tolerance_pos⟩
  have hinv : Tendsto (fun i => -(δ i)⁻¹) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hpos.inv_tendsto_nhdsGT_zero
  refine tendsto_atBot_mono (fun i => ?_) hinv
  have := h.kernel_start i
  simpa [splittingStart, htime i] using this

/-- The row adapter and its `𝔽`-limit, packaged for split static rows with pole
time zero. -/
theorem SplitStaticRows.kernelSlabPairLimit [NeZero (Module.finrank ℝ E)] {k : ℕ} {A : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} (h : SplitStaticRows k A X δ y)
    (htime : ∀ i, (X i).time = 0) :
    KernelSlabPairLimit X h.hasRegularKernelSlab :=
  exists_kernelSlabPair_limit X h.hasRegularKernelSlab htime
    (h.kernelStart_tendsto_atBot htime)

/-- The engine statement restricted to rows with pole time zero. -/
def SplitConeLimitZeroStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k m Δ : ℕ) : Prop :=
  Module.finrank ℝ E = 4 → m + k = 3 → WorkingAssumptionStatement.{u} E Δ →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ),
  SplitStaticRows k A X δ y → (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
    Nonempty (SplitConeLimit k m X y t)

/-- **Child 1 (time normalization).** The engine for rows with pole time zero
gives the engine for all rows, by translating the closed sources in time. -/
def SplitConeLimitTimeShiftStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k m Δ : ℕ) : Prop :=
  SplitConeLimitZeroStatement.{u} E k m Δ → SplitConeLimitStatement.{u} E k m Δ

/-- **Child 3 (almost-cone, `Thm_limit_from_almost_cone`).** Split static,
selfsimilar rows with pole time zero, an actual `𝔽`-limit of their kernel-slab
pairs and slices of age in `[1, 2]` have a cone limit, given the working
assumption at `Δ` with `k = n - Δ` (`k + Δ = 4`). The source derives a compact
link only in that case (line 5776); for other `Δ` the link may be noncompact. -/
def SplitConeLimitOfPairLimitStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k m Δ : ℕ) : Prop :=
  ∀ hdim : Module.finrank ℝ E = 4, m + k = 3 → k + Δ = 4 → WorkingAssumptionStatement.{u} E Δ →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) (hrows : SplitStaticRows k A X δ y),
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  letI : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  KernelSlabPairLimit X hrows.hasRegularKernelSlab →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
    Nonempty (SplitConeLimit k m X y t)

/-- **T3.ConeEngine closed over its children.** The proved row adapter and
`𝔽`-limit supply the pair limit; the almost-cone child gives the cone limit for
rows with pole time zero; time normalization removes that restriction. Only
the case `k + Δ = 4` is claimed (the consumers use `(k, Δ) = (1, 3)` and `(2, 2)`). -/
theorem splitConeLimitStatement_of_children {k m Δ : ℕ} (hkΔ : k + Δ = 4)
    (hshift : SplitConeLimitTimeShiftStatement.{u} E k m Δ)
    (hcone : SplitConeLimitOfPairLimitStatement.{u} E k m Δ) :
    SplitConeLimitStatement.{u} E k m Δ := by
  refine hshift ?_
  intro hdim hmk hWA A X δ y hrows htime hself t hage
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  exact hcone hdim hmk hkΔ hWA A X δ y hrows htime hself (hrows.kernelSlabPairLimit htime) t
    hage

end RicciFlow.Bamler.Structure
