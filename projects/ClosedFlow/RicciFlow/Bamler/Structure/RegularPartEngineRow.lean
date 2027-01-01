/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitFromStrongSplitting

/-! # The general slice engine over limit rows

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Subsection `subsec_setup_limit` and
`Cor_RRstar_RR` (line 5264): along an `𝔽`-limit of Ricci flows at scale one with an entropy
bound, the convergence is smooth on the whole regular part `ℛ` of the limit (Paper II,
Theorems 9.31 and 9.58, with `ℛ* = ℛ`).

This file states that smooth convergence **per time slice `s < 0`** for a general family of
limit rows `LimitRow E Y` (no splitting or badness fields), as the frozen engine
`LimitRowSliceEngineStatement E`:

* `LimitRow.slabPair`: the metric-flow pair of a limit row on its translated slab
  `[-tolerance⁻¹, 0]`, the same construction as `CodimTwoBadRowGen.slabPair`; the two agree
  definitionally along `CodimTwoBadRowGen.toLimitRow` (`CodimTwoBadRowGen.toLimitRow_slabPair`).
* `IsLimitRowSlabLimit Z φ R C`: the `𝔽`-limit data of `IsBadRowSlabLimit` for limit rows.
* `LimitRowSliceEngineStatement E`: for every regular chart `c` of the limit and every chart
  time `s < 0`, a nonempty chart has dimension `dim E`, and the rows at times `Tᵢ + s`
  converge to `(c.Carrier, c.metric s)` in the sense of `SliceConvergence` (`C^∞` on compact
  sets of the chart pullbacks of the row metric at the single time `Tᵢ + s`).
* `isLimitRowSlabLimit_of_isBadRowSlabLimit`: the bad-row specialization of the hypotheses.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Bamler.Entropy Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace LimitRow

variable {Y : ℝ}

/-- A limit row lives on a connected manifold: its kernel slab is nondegenerate. -/
instance connectedSpace (Z : LimitRow.{u} E Y) : ConnectedSpace Z.M :=
  haveI := Z.heatKernel.preconnectedSpace Z.start_lt
  ⟨⟨Z.p⟩⟩

/-- The row metric translated so that the pole is at time `0`. -/
def shiftMetric (Z : LimitRow.{u} E Y) : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) Z.M :=
  rescaledMetricFamily Z.S.base.metric 1 one_pos Z.T

/-- The row kernel translated so that the pole is at time `0`. -/
def shiftKernel (Z : LimitRow.{u} E Y) : KernelFunction Z.M :=
  rescaledKernel (Module.finrank ℝ E) Z.K 1 Z.T

/-- The start of the translated slab, `-tolerance⁻¹`. -/
def shiftStart (Z : LimitRow.{u} E Y) : ℝ := splittingStart 0 Z.tolerance 1

theorem shiftStart_eq (Z : LimitRow.{u} E Y) :
    Z.shiftStart = splittingStart Z.T Z.tolerance 1 - Z.T := by
  simp only [shiftStart, splittingStart]
  ring

theorem shiftStart_lt (Z : LimitRow.{u} E Y) : Z.shiftStart < 0 := by
  have h := Z.start_lt
  rw [shiftStart_eq]
  linarith

/-- The translated slab is mapped into the row window. -/
theorem shift_slab_subset (Z : LimitRow.{u} E Y) :
    Icc Z.shiftStart 0 ⊆ (fun s => Z.T + s / 1) ⁻¹' Z.D.carrier := by
  intro s hs
  apply Z.window
  change Z.T + s / 1 ∈ _
  rw [div_one]
  have h1 := hs.1
  rw [shiftStart_eq] at h1
  exact ⟨by linarith, by linarith [hs.2]⟩

/-- The translated row is a Ricci flow on its slab, closed at the pole. -/
theorem shift_isRicciFlowOn (Z : LimitRow.{u} E Y) :
    RicciFlow.Geometry.Flow.IsRicciFlowOn Z.shiftMetric (Icc Z.shiftStart 0) :=
  (Z.flow.parabolic 1 one_pos Z.T).mono Z.shift_slab_subset

/-- The translated kernel is an interval kernel on the translated slab. -/
theorem shift_isEvolvingHeatKernelOn (Z : LimitRow.{u} E Y) :
    IsEvolvingHeatKernelOn Z.shiftMetric (Icc Z.shiftStart 0) Z.shiftKernel :=
  (Z.kernel.parabolic_rescale Z.flow.metric_local_extension 1 one_pos Z.T).mono
    Z.shift_slab_subset

/-- The pole is the greatest time of the translated slab. -/
theorem isGreatest_slab (Z : LimitRow.{u} E Y) : IsGreatest (Icc Z.shiftStart 0) 0 :=
  isGreatest_Icc Z.shiftStart_lt.le

variable [NeZero (Module.finrank ℝ E)]

/-- The original metric flow of the translated row on its slab, closed at the pole. -/
def slabFlow (Z : LimitRow.{u} E Y) : MetricFlow.{u} (Icc Z.shiftStart 0) :=
  metricFlowOfRicciFlowOn ordConnected_Icc Z.shift_isRicciFlowOn
    Z.shift_isEvolvingHeatKernelOn

/-- The conjugate heat kernel based at the pole of the row. -/
def slabConjugate (Z : LimitRow.{u} E Y) : Z.slabFlow.ConjugateHeatFlow :=
  Z.slabFlow.conjugateHeatKernelOfGreatest Z.isGreatest_slab (show Z.M from Z.p)

/-- The metric-flow pair of the row: the support pair of the pole kernel. -/
def slabPair (Z : LimitRow.{u} E Y) : MetricFlowPair.{u} (Icc Z.shiftStart 0) :=
  MetricFlowPair.ofConjugateHeatFlowSupport Z.slabConjugate

end LimitRow

/-- The slab pair of a bad row is the slab pair of its limit row. -/
theorem CodimTwoBadRowGen.toLimitRow_slabPair [NeZero (Module.finrank ℝ E)] {n : ℕ} {Y : ℝ}
    (Z : CodimTwoBadRowGen.{u} E n Y) : Z.toLimitRow.slabPair = Z.slabPair :=
  rfl

/-- `(φ, R, C)` is an `𝔽`-limit of the limit rows `Z`: the data of `IsBadRowSlabLimit`. -/
def IsLimitRowSlabLimit [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (varyingFamily (I := fun k => Icc (Z (φ k)).shiftStart 0)
        (fun k => (Z (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))) : Prop :=
  StrictMono φ ∧ R.times = Iic 0 ∧ R.flow.IsFutureContinuous ∧
    (∀ J ⊆ Iic (0 : ℝ),
      R.CompactnessBounds J (bamlerHn (Module.finrank ℝ E)) 0 (fun _ => 1) 1) ∧
    R.HasSingletonSlice 0 ∧
    (∀ t, CompleteSpace (C.Space t)) ∧ (∀ t, TopologicalSpace.SeparableSpace (C.Space t)) ∧
    ConvergesWithinOnCompacts (varyingFamily (I := fun k => Icc (Z (φ k)).shiftStart 0)
      (fun k => (Z (φ k)).slabPair) R) C ∅

/-- A bad-row slab limit is a limit-row slab limit of the underlying limit rows. -/
theorem isLimitRowSlabLimit_of_isBadRowSlabLimit [NeZero (Module.finrank ℝ E)] {n : ℕ} {Y : ℝ}
    {X : ℕ → CodimTwoBadRowGen.{u} E n Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u}
      (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
        (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))}
    (h : IsBadRowSlabLimit X φ R C) :
    IsLimitRowSlabLimit (fun i => (X i).toLimitRow) φ R C :=
  h

variable (E) in
/-- **The engine: smooth convergence on `ℛ_s` at one slice `s < 0`** (Paper II, Theorems
9.31 and 9.58; Bamler III, `Cor_RRstar_RR`). Along an `𝔽`-limit `(φ, R, C)` of limit rows
with tolerances tending to zero, for every regular chart `c` of the limit and every chart
time `s < 0`:

1. a nonempty chart has dimension `dim E`;
2. the rows at times `Tᵢ + s` converge along `φ` to the slice `(c.Carrier, c.metric s)` in
   the sense of `SliceConvergence`: chart maps on an exhaustion of `c.Carrier`, `C^∞`
   convergence on compact sets of the pulled back row metrics at the single time
   `Tᵢ + s`, a curvature-radius floor and a conjugate-kernel floor on chart images of
   compact sets. -/
def LimitRowSliceEngineStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (Z (φ k)).shiftStart 0)
          (fun k => (Z (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (c : R.flow.RegularChart) (s : ℝ), s ∈ c.times → s < 0 →
        (Nonempty c.Carrier → c.dim = Module.finrank ℝ E) ∧
        Nonempty (SliceConvergence Z φ s (c.metric s))

end RicciFlow.Bamler.Structure
