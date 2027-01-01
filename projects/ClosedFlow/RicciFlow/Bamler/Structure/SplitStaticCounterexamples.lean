/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.EntropyRegularityScaling
import RicciFlow.Bamler.Regularity.CurvatureRadiusNorm
import RicciFlow.Analysis.Heat.Evolving.KernelOverlapUniqueness
import RicciFlow.Bamler.Structure.AlmostStatic
import RicciFlow.Bamler.Structure.StrongSplitting
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences

/-! # Native source counterexamples for the one-coordinate static branch

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`,
`Prop_reg_codim_4`, proof at lines 6011–6043. Failure of a uniform
unit-scale radius theorem produces actual closed source rows, one strong
coordinate, staticity, tolerances decreasing to zero, and curvature radii
tending to zero. On the native full-carrier Ricci profile, Bamler I
Theorem 10.2 forces a fixed negative entropy gap on these same rows.
This does not construct the orientable cone link.
-/

set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal

universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle

/-- An actual closed connected Ricci flow, supplied slab kernel, and pole.
The source time domain is retained in its entirety. -/
structure ClosedUnitRicciSource (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] where
  /-- The actual source time interval. -/
  domain : RealTimeInterval
  /-- The pointed source manifold and its original solution. -/
  data : PointedFlowData.{u, uE, uE} 𝓘(ℝ, E) domain
  /-- The source manifold is closed. -/
  [compact : CompactSpace data.M]
  /-- The accepted source profile is connected. -/
  [connected : ConnectedSpace data.M]
  /-- Time is order connected. -/
  interval : OrdConnected domain.carrier
  /-- Every interior source time is regular. -/
  regular : interior domain.carrier ⊆ domain.regular
  /-- The actual original density. -/
  kernel : KernelFunction data.M
  /-- The beginning of the supplied kernel slab. -/
  kernelStart : ℝ
  /-- The physical pole time. -/
  time : ℝ
  /-- The literal receiving kernel contract, only on its supplied past slab. -/
  isKernel : IsEvolvingHeatKernel data.S.base.metric kernelStart time kernel

attribute [local instance] ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

namespace ClosedUnitRicciSource
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Original pointed Nash entropy at backward scale one. -/
def entropy (X : ClosedUnitRicciSource.{u} E) : ℝ :=
  pointedNashEntropy X.data.S.base.metric X.kernel (X.time - 1) X.time X.data.basepoint

/-- The original two-sided curvature radius at the actual pole. -/
def radius (X : ClosedUnitRicciSource.{u} E) : ℝ≥0∞ :=
  curvatureRadius X.data.S X.data.basepoint X.time

/-- Exactly the one-coordinate splitting hypothesis of the four-dimensional
second branch; no additional splitting coordinate is assumed. -/
def oneSplit (X : ClosedUnitRicciSource.{u} E) (η : ℝ) : Prop :=
  IsStronglySplit X.data.S.base.metric X.kernel X.time η 1 X.data.basepoint 1

/-- Literal almost staticity for the same original flow, kernel and pole. -/
def almostStatic (X : ClosedUnitRicciSource.{u} E) (η : ℝ) : Prop :=
  IsAlmostStatic X.data.S X.kernel X.time η 1 X.data.basepoint

/-- A static unit source admits the original backward unit entropy slab. -/
theorem unit_slab {X : ClosedUnitRicciSource.{u} E} {η : ℝ}
    (h : X.almostStatic η) : Icc (X.time - 1) X.time ⊆ X.domain.carrier := by
  have hi : 1 ≤ η⁻¹ := (one_le_inv₀ h.epsilon_pos).mpr h.epsilon_lt_one.le
  have hstart : splittingStart X.time η 1 ≤ X.time - 1 := by
    simp only [splittingStart, one_pow, mul_one]
    linarith only [hi]
  exact (Icc_subset_Icc hstart le_rfl).trans h.time_domain

end ClosedUnitRicciSource

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The uniform unit-radius implication of the one-coordinate static branch,
before exporting its strict-radius curvature inequalities. -/
def UnitOneSplitStaticRadiusBound (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (A : ℝ) : Prop :=
  ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc 0 η₀, ∀ X : ClosedUnitRicciSource.{u} E,
    X.kernelStart ≤ splittingStart X.time η 1 →
    -A ≤ X.entropy → X.oneSplit η → X.almostStatic η →
      ENNReal.ofReal η ≤ X.radius

/-- One genuine bad source row, retaining its tolerance, flow, density and pole. -/
structure UnitOneSplitStaticCounterexample (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (A : ℝ) where
  /-- The actual positive splitting tolerance. -/
  tolerance : ℝ
  /-- Tolerance is positive. -/
  positive : 0 < tolerance
  /-- The splitting and staticity time windows are physical. -/
  small : tolerance < 1
  /-- The actual closed source. -/
  source : ClosedUnitRicciSource.{u} E
  /-- The supplied kernel slab includes the original splitting window. -/
  kernel_start_before : source.kernelStart ≤ splittingStart source.time tolerance 1
  /-- The original entropy budget. -/
  entropy_lower : -A ≤ source.entropy
  /-- One strong coordinate. -/
  split : source.oneSplit tolerance
  /-- Staticity on the same source row. -/
  static : source.almostStatic tolerance
  /-- Failure of the desired original radius lower bound. -/
  bad_radius : source.radius < ENNReal.ofReal tolerance

/-- The actual radii on bad source rows tend to zero whenever their
positive failure tolerances tend to zero. -/
theorem UnitOneSplitStaticCounterexample.radius_tendsto_zero {A : ℝ}
    (X : ℕ → UnitOneSplitStaticCounterexample.{u} E A)
    (hlim : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0)) :
    Tendsto (fun i => (X i).source.radius) atTop (𝓝 0) := by
  have hupper : Tendsto (fun i => ENNReal.ofReal (X i).tolerance) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun _ => bot_le) (fun i => (X i).bad_radius.le)

/-- Failure of the uniform native one-coordinate theorem produces actual
counterexamples at strictly decreasing tolerances tending to zero. Their
original two-sided curvature radii tend to zero on those same rows. -/
theorem exists_oneSplitStatic_counterexample_sequence {A : ℝ}
    (hfail : ¬ UnitOneSplitStaticRadiusBound.{u} E A) :
    ∃ X : ℕ → UnitOneSplitStaticCounterexample.{u} E A,
      StrictAnti (fun i => (X i).tolerance) ∧
      Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) ∧
      Tendsto (fun i => (X i).source.radius) atTop (𝓝 0) := by
  classical
  have hpick (b : ℝ) (hb : 0 < b) :
      ∃ X : UnitOneSplitStaticCounterexample.{u} E A, X.tolerance ≤ b := by
    by_contra hnone
    apply hfail
    refine ⟨min b (1 / 2), lt_min hb (by norm_num), ?_⟩
    intro η hη X ha hN hs ht
    by_contra hr
    apply hnone
    refine ⟨⟨η, hη.1, (hη.2.trans (min_le_right _ _)).trans_lt (by norm_num),
      X, ha, hN, hs, ht, lt_of_not_ge hr⟩, ?_⟩
    exact hη.2.trans (min_le_left _ _)
  let pick (b : ℝ) (hb : 0 < b) := (hpick b hb).choose
  have hpick_le (b : ℝ) (hb : 0 < b) : (pick b hb).tolerance ≤ b :=
    (hpick b hb).choose_spec
  let X : ℕ → UnitOneSplitStaticCounterexample.{u} E A :=
    Nat.rec (pick (1 / 2) (by norm_num)) (fun i prev =>
      pick (min (prev.tolerance / 2) (1 / ((i : ℝ) + 3)))
        (lt_min (by linarith only [prev.positive]) (by positivity)))
  have hstep (i : ℕ) : (X (i + 1)).tolerance ≤
      min ((X i).tolerance / 2) (1 / ((i : ℝ) + 3)) := by
    exact hpick_le _ (lt_min (by linarith only [(X i).positive]) (by positivity))
  have hanti : StrictAnti (fun i => (X i).tolerance) := by
    apply strictAnti_nat_of_succ_lt
    intro i
    have hle := (hstep i).trans (min_le_left _ _)
    linarith only [hle, (X i).positive]
  have hbound (i : ℕ) : (X i).tolerance ≤ 1 / ((i : ℝ) + 2) := by
    cases i with
    | zero =>
      simpa only [X, Nat.rec_zero, Nat.cast_zero, zero_add] using
        hpick_le (1 / 2) (by norm_num)
    | succ i =>
      convert (hstep i).trans (min_le_right _ _) using 1
      norm_num [Nat.cast_add]
      ring
  have hlimit : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) := by
    have hupper : Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc,
        one_add_one_eq_two] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat 1)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun i => (X i).positive.le) hbound
  exact ⟨X, hanti, hlimit, UnitOneSplitStaticCounterexample.radius_tendsto_zero X hlimit⟩

/-- The supplied original kernel slab includes the backward unit entropy row. -/
theorem UnitOneSplitStaticCounterexample.kernel_start_before_unit {A : ℝ}
    (X : UnitOneSplitStaticCounterexample.{u} E A) :
    X.source.kernelStart ≤ X.source.time - 1 := by
  have hi : 1 ≤ X.tolerance⁻¹ := (one_le_inv₀ X.positive).mpr X.small.le
  have hbefore := X.kernel_start_before
  simp only [splittingStart, one_pow, mul_one] at hbefore
  linarith only [hbefore, hi]

set_option maxHeartbeats 2000000 in
-- Elaborating the canonical full-source kernel and its varying manifold needs extra fuel.
/-- Native full-carrier Ricci geometry gives the unit entropy theorem for the
supplied local kernel, even when that density is unconstrained outside its
slab. The curvature radius is always that of the original full solution. -/
theorem exists_native_unit_slab_entropy_regularity (hdim : Module.finrank ℝ E = 4) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ Y : ClosedUnitRicciSource.{u} E,
      RicciFlow.Geometry.Flow.IsRicciFlowOn Y.data.S.base.metric Y.domain.carrier →
      Y.kernelStart ≤ Y.time - 1 → Icc (Y.time - 1) Y.time ⊆ Y.domain.carrier →
      -ε ≤ Y.entropy → ENNReal.ofReal ε ≤ Y.radius := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨ε, hε, hregularity⟩ :=
    RicciFlow.Bamler.Regularity.exists_entropy_regularity_scale.{u, uE, uE}
      (I := 𝓘(ℝ, E))
  refine ⟨ε, hε, ?_⟩
  intro Y hflow hstart hwindow hN
  let K : KernelFunction Y.data.M :=
    intervalHeatKernel Y.data.S.base.metric Y.interval hflow.metric_local_extension
  have hK : IsEvolvingHeatKernelOn Y.data.S.base.metric Y.domain.carrier K :=
    isEvolvingHeatKernelOn_intervalHeatKernel Y.data.S.base.metric Y.interval
      hflow.metric_local_extension
  have hKunit := hK (Y.time - 1) Y.time (by linarith) hwindow
  have hrow (y : Y.data.M) : Y.kernel Y.data.basepoint Y.time y (Y.time - 1) =
      K Y.data.basepoint Y.time y (Y.time - 1) := by
    exact Y.isKernel.eqOn_overlap hKunit
      (x := ((Y.time, Y.data.basepoint), (Y.time - 1, y)))
      ⟨max_le hstart le_rfl, by linarith, le_min le_rfl le_rfl⟩
  have hNcanonical : -ε ≤ pointedNashEntropy Y.data.S.base.metric K
      (Y.time - 1) Y.time Y.data.basepoint := by
    rw [← pointedNashEntropy_eq_of_kernel_row_eq Y.data.S.base.metric hrow]
    exact hN
  have hbound := hregularity Y.domain Y.data Y.interval Y.regular hflow K hK
    Y.time 1 zero_lt_one (by simpa only [one_pow] using hwindow)
    Y.data.basepoint (by simpa only [one_pow] using hNcanonical)
  simpa only [ClosedUnitRicciSource.radius, mul_one] using hbound

/-- Bamler I forces a fixed strictly negative entropy gap on the same native
counterexample rows when the actual Ricci law is available on the original
carrier. No condition on out-of-slab values of the supplied kernel is added. -/
theorem exists_negative_entropy_gap_of_native_oneSplitStatic_counterexamples
    (hdim : Module.finrank ℝ E = 4) {A : ℝ}
    (X : ℕ → UnitOneSplitStaticCounterexample.{u} E A)
    (hlim : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0))
    (hflow : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn
      (X i).source.data.S.base.metric (X i).source.domain.carrier) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ i in atTop, (X i).source.entropy < -ε := by
  obtain ⟨ε, hε, hregularity⟩ := exists_native_unit_slab_entropy_regularity.{u} hdim
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hlim.eventually_lt_const hε] with i hi
  by_contra hn
  have hbound := hregularity (X i).source (hflow i) (X i).kernel_start_before_unit
    (ClosedUnitRicciSource.unit_slab (X i).static) (le_of_not_gt hn)
  exact (not_lt_of_ge ((ENNReal.ofReal_le_ofReal hi.le).trans hbound)) (X i).bad_radius

/-- A fixed eventual negative gap and the original finite entropy budget
produce a strictly selected convergent entropy sequence with negative limit,
on those same actual source rows and their supplied kernels. -/
theorem exists_negative_entropy_subsequence_of_eventual_gap
    {A ε : ℝ} (X : ℕ → UnitOneSplitStaticCounterexample.{u} E A)
    (hε : 0 < ε) (hgap : ∀ᶠ i in atTop, (X i).source.entropy < -ε) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ W : ℝ, W < 0 ∧
      Tendsto (fun i => (X (φ i)).source.entropy) atTop (𝓝 W) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hgap
  have hmem (i : ℕ) : (X (i + N)).source.entropy ∈ Icc (-A) (-ε) :=
    ⟨(X (i + N)).entropy_lower, (hN (i + N) (Nat.le_add_left N i)).le⟩
  obtain ⟨W, hW, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hmem
  refine ⟨fun i => φ i + N, ?_, W, ?_, hlim⟩
  · intro i j hij
    exact Nat.add_lt_add_right (hφ hij) N
  · linarith only [hW.2, hε]

/-- On the native full-carrier flow profile, Bamler I supplies an actual
negative entropy limit on an increasing subsequence of the specified
one-coordinate static bad rows. No limit space is assumed. -/
theorem exists_negative_entropy_limit_of_native_oneSplitStatic_counterexamples
    (hdim : Module.finrank ℝ E = 4) {A : ℝ}
    (X : ℕ → UnitOneSplitStaticCounterexample.{u} E A)
    (hlim : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0))
    (hflow : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn
      (X i).source.data.S.base.metric (X i).source.domain.carrier) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ W : ℝ, W < 0 ∧
      Tendsto (fun i => (X (φ i)).source.entropy) atTop (𝓝 W) := by
  obtain ⟨ε, hε, hgap⟩ :=
    exists_negative_entropy_gap_of_native_oneSplitStatic_counterexamples hdim X hlim hflow
  exact exists_negative_entropy_subsequence_of_eventual_gap X hε hgap

end RicciFlow.Bamler.Structure
