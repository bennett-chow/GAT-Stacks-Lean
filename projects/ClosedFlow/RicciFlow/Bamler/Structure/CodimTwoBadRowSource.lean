/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoAlmostStaticGeneric
import RicciFlow.Bamler.Structure.ConeLimitRowCompactness

/-! # Bad rows of Prop 16.1 as kernel-slab pairs with the exact pole

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Prop_eps_reg_codim_2` (lines 5876–5914), first step: the `𝔽`-limit
`eq_F_convergence_codim_2` of the bad rows.

The shared engine `exists_kernelSlabPair_limit` takes closed unit sources with a
regular kernel slab. A bad row `CodimTwoBadRowGen E n Y` only has
`interior D.carrier ⊆ D.regular`, and its pole time `T` may be the right endpoint of
`D.carrier`. Since `D.regular` is open and `D.carrier` is a neighbourhood of each
regular time, no closed unit source with pole `T` and a regular kernel slab need
exist. Passing to an earlier pole would change the conjugate measures of the band,
which the good-region child reads at the pole `T`.

The kernel-slab pair only uses regularity to get a Ricci flow and an interval kernel
on the slab, and a bad row has both on its whole domain. So the pair is built here
directly from the row, with the exact pole `T`, after translating `T` to `0`
(parabolic normalization at scale one):

* `CodimTwoBadRowGen.shiftMetric`, `shiftKernel`, `shiftStart`: the translated row;
  `shiftMetric_apply`, `shiftKernel_apply`; scalar curvature and conjugate measures
  agree with the row's (`shift_conjugateKernelMeasure`);
* `shift_isRicciFlowOn`, `shift_isEvolvingHeatKernelOn`: Ricci flow and kernel on the
  translated slab, no regularity needed;
* `shift_entropy`, `shift_split`: entropy and strong splitting transfer exactly;
* `slabFlow`, `slabConjugate`, `slabPair`: the metric flow pair, with
  `slabConjugate_probability` (row conjugate measures at pole `T`),
  `slabPair_isFullyDefinedOn`, `slabPair_compactnessBounds`,
  `slabPair_hasSingletonSlice`;
* `exists_badRowSlabPair_limit`: the `𝔽`-limit of bad rows with tolerances tending to
  zero, in the native form of `exists_kernelSlabPair_limit`.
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
  {n : ℕ} {Y : ℝ}

namespace CodimTwoBadRowGen

private local instance (X : CodimTwoBadRowGen.{u} E n Y) : MeasurableSpace X.M := borel _
private local instance (X : CodimTwoBadRowGen.{u} E n Y) : BorelSpace X.M := ⟨rfl⟩

/-- A bad row lives on a connected manifold: its kernel slab is nondegenerate. -/
instance connectedSpace (Z : CodimTwoBadRowGen.{u} E n Y) : ConnectedSpace Z.M :=
  haveI := Z.heatKernel.preconnectedSpace Z.start_lt
  ⟨⟨Z.p⟩⟩

/-! ## The translated row -/

/-- The row metric translated so that the pole is at time `0`. -/
def shiftMetric (Z : CodimTwoBadRowGen.{u} E n Y) : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) Z.M :=
  rescaledMetricFamily Z.S.base.metric 1 one_pos Z.T

/-- The row kernel translated so that the pole is at time `0`. -/
def shiftKernel (Z : CodimTwoBadRowGen.{u} E n Y) : KernelFunction Z.M :=
  rescaledKernel (Module.finrank ℝ E) Z.K 1 Z.T

/-- The start of the translated slab, `-tolerance⁻¹`. -/
def shiftStart (Z : CodimTwoBadRowGen.{u} E n Y) : ℝ := splittingStart 0 Z.tolerance 1

theorem shiftStart_eq (Z : CodimTwoBadRowGen.{u} E n Y) :
    Z.shiftStart = splittingStart Z.T Z.tolerance 1 - Z.T := by
  simp only [shiftStart, splittingStart]
  ring

theorem shiftStart_lt (Z : CodimTwoBadRowGen.{u} E n Y) : Z.shiftStart < 0 := by
  have h := Z.start_lt
  rw [shiftStart_eq]
  linarith

theorem shiftMetric_apply (Z : CodimTwoBadRowGen.{u} E n Y) (s : ℝ) :
    Z.shiftMetric s = Z.S.base.metric (Z.T + s) := by
  change scaleMetric 1 one_pos (Z.S.base.metric (Z.T + s / 1)) = _
  rw [div_one]
  exact SmoothRiemannianMetric.ext_inner fun x v w => by
    rw [scaleMetric_inner, one_mul]

theorem shiftKernel_apply (Z : CodimTwoBadRowGen.{u} E n Y) (x : Z.M) (t : ℝ) (y : Z.M)
    (s : ℝ) : Z.shiftKernel x t y s = Z.K x (Z.T + t) y (Z.T + s) := by
  change (1 : ℝ) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Z.K x (Z.T + t / 1) y (Z.T + s / 1) = _
  rw [Real.one_rpow, one_mul, div_one, div_one]

/-- The translated scalar curvature is the row's. -/
theorem shift_scalar (Z : CodimTwoBadRowGen.{u} E n Y) (s : ℝ) (x : Z.M) :
    metricScalarAt (Z.shiftMetric s) x = metricScalarAt (Z.S.base.metric (Z.T + s)) x := by
  rw [shiftMetric_apply]

/-- The translated conjugate measures at pole `0` are the row's at pole `T`. -/
theorem shift_conjugateKernelMeasure (Z : CodimTwoBadRowGen.{u} E n Y) (s : ℝ) :
    conjugateKernelMeasure Z.shiftMetric Z.shiftKernel 0 Z.p s =
      conjugateKernelMeasure Z.S.base.metric Z.K Z.T Z.p (Z.T + s) := by
  have hk : ∀ y : Z.M, Z.shiftKernel Z.p 0 y s = Z.K Z.p Z.T y (Z.T + s) := fun y => by
    rw [shiftKernel_apply, add_zero]
  have hiff : (Z.T + s = Z.T) ↔ s = 0 := add_eq_left
  unfold conjugateKernelMeasure sliceVolume
  simp only [shiftMetric_apply, hk, hiff]

/-- The band of the row, read in translated time. -/
theorem shift_conjugateKernelMeasure_sub (Z : CodimTwoBadRowGen.{u} E n Y) (t : ℝ) :
    conjugateKernelMeasure Z.shiftMetric Z.shiftKernel 0 Z.p (t - Z.T) =
      conjugateKernelMeasure Z.S.base.metric Z.K Z.T Z.p t := by
  rw [shift_conjugateKernelMeasure, add_sub_cancel]

/-- The translated slab is mapped into the row window. -/
theorem shift_slab_subset (Z : CodimTwoBadRowGen.{u} E n Y) :
    Icc Z.shiftStart 0 ⊆ (fun s => Z.T + s / 1) ⁻¹' Z.D.carrier := by
  intro s hs
  apply Z.window
  change Z.T + s / 1 ∈ _
  rw [div_one]
  have h1 := hs.1
  rw [shiftStart_eq] at h1
  exact ⟨by linarith, by linarith [hs.2]⟩

/-- The translated row is a Ricci flow on its slab, closed at the pole. -/
theorem shift_isRicciFlowOn (Z : CodimTwoBadRowGen.{u} E n Y) :
    RicciFlow.Geometry.Flow.IsRicciFlowOn Z.shiftMetric (Icc Z.shiftStart 0) :=
  (Z.flow.parabolic 1 one_pos Z.T).mono Z.shift_slab_subset

/-- The translated kernel is an interval kernel on the translated slab. -/
theorem shift_isEvolvingHeatKernelOn (Z : CodimTwoBadRowGen.{u} E n Y) :
    IsEvolvingHeatKernelOn Z.shiftMetric (Icc Z.shiftStart 0) Z.shiftKernel :=
  (Z.kernel.parabolic_rescale Z.flow.metric_local_extension 1 one_pos Z.T).mono
    Z.shift_slab_subset

/-- The unit entropy transfers to the translated row. -/
theorem shift_entropy (Z : CodimTwoBadRowGen.{u} E n Y) :
    pointedNashEntropy Z.shiftMetric Z.shiftKernel (0 - 1) 0 Z.p =
      pointedNashEntropy Z.S.base.metric Z.K (Z.T - 1) Z.T Z.p := by
  have h := pointedNashEntropy_parabolic_rescale Z.heatKernel Z.start_le_sub_one
    (sub_lt_self _ one_pos) le_rfl 1 one_pos Z.T Z.p
  rw [show (1 : ℝ) * (Z.T - 1 - Z.T) = 0 - 1 by ring,
    show (1 : ℝ) * (Z.T - Z.T) = 0 by ring] at h
  exact h

/-- The entropy bound of the row transfers to the translated row. -/
theorem shift_entropy_ge (Z : CodimTwoBadRowGen.{u} E n Y) :
    -Y ≤ pointedNashEntropy Z.shiftMetric Z.shiftKernel (0 - 1) 0 Z.p := by
  rw [shift_entropy]
  exact Z.entropy

/-- Strong splitting transfers to the translated row, at the same tolerance. -/
theorem shift_split (Z : CodimTwoBadRowGen.{u} E n Y) :
    IsStronglySplit Z.shiftMetric Z.shiftKernel 0 Z.tolerance 1 Z.p ((n : ℤ) - 1) := by
  have h := Z.split.rescaled one_pos Z.T Z.tolerance_mem one_pos
  rw [sub_self, mul_zero, Real.sqrt_one, one_mul] at h
  exact h

/-! ## The kernel-slab pair -/

variable [NeZero (Module.finrank ℝ E)]

/-- The original metric flow of the translated row on its slab, closed at the pole. -/
def slabFlow (Z : CodimTwoBadRowGen.{u} E n Y) : MetricFlow.{u} (Icc Z.shiftStart 0) :=
  metricFlowOfRicciFlowOn ordConnected_Icc Z.shift_isRicciFlowOn
    Z.shift_isEvolvingHeatKernelOn

omit [NeZero (Module.finrank ℝ E)] in
/-- The pole is the greatest time of the translated slab. -/
theorem isGreatest_slab (Z : CodimTwoBadRowGen.{u} E n Y) :
    IsGreatest (Icc Z.shiftStart 0) 0 :=
  isGreatest_Icc Z.shiftStart_lt.le

/-- The conjugate heat kernel based at the pole of the row. -/
def slabConjugate (Z : CodimTwoBadRowGen.{u} E n Y) : Z.slabFlow.ConjugateHeatFlow :=
  Z.slabFlow.conjugateHeatKernelOfGreatest Z.isGreatest_slab (show Z.M from Z.p)

/-- The metric-flow pair of the row: the support pair of the pole kernel. -/
def slabPair (Z : CodimTwoBadRowGen.{u} E n Y) : MetricFlowPair.{u} (Icc Z.shiftStart 0) :=
  MetricFlowPair.ofConjugateHeatFlowSupport Z.slabConjugate

/-- The distinguished probabilities of the pair are the row conjugate measures at the
pole `T`, at the untranslated times. -/
theorem slabConjugate_probability (Z : CodimTwoBadRowGen.{u} E n Y)
    (s : Icc Z.shiftStart 0) :
    ((Z.slabConjugate.probability s : Measure (Z.slabFlow.Slice s))) =
      conjugateKernelMeasure Z.S.base.metric Z.K Z.T Z.p (Z.T + s) :=
  ((MetricFlow.conjugateHeatKernelOfGreatest_probability _ _ _ s).trans
    (metricFlowOfRicciFlowOn_kernel _ _ _ _ _)).trans (Z.shift_conjugateKernelMeasure s)

/-- The row flow is `H_n`-concentrated. -/
theorem slabFlow_isHConcentrated (Z : CodimTwoBadRowGen.{u} E n Y) :
    Z.slabFlow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) :=
  isHConcentrated_metricFlowOfRicciFlowOn _ _ _

/-- The row pair is defined at every time of its slab. -/
theorem slabPair_isFullyDefinedOn (Z : CodimTwoBadRowGen.{u} E n Y) :
    Z.slabPair.IsFullyDefinedOn (Icc Z.shiftStart 0) :=
  MetricFlowPair.isFullyDefinedOn_ofConjugateHeatFlowSupport _ subset_rfl

/-- The row pair satisfies Bamler III, Definition 7.1, with `V = 0` and `H_n`. -/
theorem slabPair_compactnessBounds (Z : CodimTwoBadRowGen.{u} E n Y) {J : Set ℝ}
    (hJ : J ⊆ Icc Z.shiftStart 0) {b : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hb : ∀ δ ∈ Ioc (0 : ℝ) 1, b δ ≤ 1) :
    Z.slabPair.CompactnessBounds J (bamlerHn (Module.finrank ℝ E)) 0 b r :=
  MetricFlowPair.compactnessBounds_ofConjugateHeatFlowSupport_conjugateHeatKernelOfGreatest
    _ _ hJ Z.slabFlow_isHConcentrated hr hb

/-- The pole slice of the row pair is a single point. -/
theorem slabPair_hasSingletonSlice (Z : CodimTwoBadRowGen.{u} E n Y) :
    Z.slabPair.HasSingletonSlice 0 :=
  MetricFlowPair.hasSingletonSlice_ofConjugateHeatFlowSupport_conjugateHeatKernelOfGreatest _ _

end CodimTwoBadRowGen

/-! ## The `𝔽`-limit of bad rows -/

/-- Bad rows with tolerances tending to zero have translated slab starts tending
to `-∞`. -/
theorem CodimTwoBadRowGen.shiftStart_tendsto_atBot (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (hlim : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0)) :
    Tendsto (fun i => (X i).shiftStart) atTop atBot := by
  have hpos : Tendsto (fun i => (X i).tolerance) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall fun i => (X i).tolerance_mem.1⟩
  have hinv : Tendsto (fun i => -((X i).tolerance)⁻¹) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hpos.inv_tendsto_nhdsGT_zero
  refine hinv.congr fun i => ?_
  simp only [CodimTwoBadRowGen.shiftStart, splittingStart, one_pow, mul_one, zero_sub]

/-- **The `𝔽`-limit of bad rows** (`eq_F_convergence_codim_2`), in the native form of
`exists_kernelSlabPair_limit`: the translated kernel-slab pairs of bad rows with
tolerances tending to zero, with the exact poles `T i`, have an ancient
future-continuous `H_n`-concentrated limit over `(-∞, 0]` with a singleton pole and
one complete separable correspondence realizing the convergence on compact time
intervals. -/
theorem exists_badRowSlabPair_limit [NeZero (Module.finrank ℝ E)]
    (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (hlim : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ R : MetricFlowPair.{u} (Iic (0 : ℝ)), R.times = Iic 0 ∧ R.flow.IsFutureContinuous ∧
        (∀ J ⊆ Iic (0 : ℝ),
          R.CompactnessBounds J (bamlerHn (Module.finrank ℝ E)) 0 (fun _ => 1) 1) ∧
        R.HasSingletonSlice 0 ∧
        ∃ C : MetricFlow.Correspondence.{u, u}
            (fun o => (varyingFamily
              (I := fun k => Icc (X (φ k)).shiftStart 0)
              (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ)),
          (∀ t, CompleteSpace (C.Space t)) ∧ (∀ t, TopologicalSpace.SeparableSpace (C.Space t)) ∧
          ConvergesWithinOnCompacts (varyingFamily
              (I := fun k => Icc (X (φ k)).shiftStart 0)
              (fun k => (X (φ k)).slabPair) R) C ∅ := by
  have hstart := CodimTwoBadRowGen.shiftStart_tendsto_atBot X hlim
  let I : ℕ → Set ℝ := fun k => Icc (X k).shiftStart 0
  have hsup : sSup (Iic (0 : ℝ)) = 0 := csSup_Iic
  have hmem (t : ℝ) : t ∈ Iic (0 : ℝ) ↔ ∀ᶠ k in atTop, t ∈ I k := by
    constructor
    · intro ht
      filter_upwards [hstart.eventually (eventually_le_atBot t)] with k hk
      exact ⟨hk, ht⟩
    · intro ht
      obtain ⟨k, hk⟩ := ht.exists
      exact hk.2
  have hIsup (k : ℕ) : I k ⊆ Iic (sSup (Iic (0 : ℝ))) := by
    rw [hsup]
    exact fun t ht => ht.2
  have hJ (k : ℕ) : Iic (0 : ℝ) ∩ {sSup (Iic (0 : ℝ))} ⊆ I k := by
    rintro t ⟨-, rfl⟩
    rw [hsup]
    exact ⟨(X k).shiftStart_lt.le, le_rfl⟩
  obtain ⟨φ, hφ, -, -, -, R, hR, hfc, hRb, -, -, C, hCc, hCs, -, hnorm, -⟩ :=
    exists_futureContinuous_limit_of_varying_intervals (I := I) (Iinf := Iic (0 : ℝ))
      (H := bamlerHn (Module.finrank ℝ E)) (V := 0) (b := fun _ => 1) (r := 1)
      (fun _ => ordConnected_Icc) ordConnected_Iic bddAbove_Iic hIsup hmem zero_lt_one
      (fun _ _ => zero_lt_one) (fun k => (X k).slabPair)
      (fun k => (X k).slabPair_isFullyDefinedOn)
      (fun k => (X k).slabPair_compactnessBounds (hJ k) zero_le_one (fun _ _ => le_rfl))
  have hT : sSup (Iic (0 : ℝ)) ∈ Iic (0 : ℝ) := by
    rw [hsup]
    exact mem_Iic.mpr (le_refl (0 : ℝ))
  have hp := RicciFlow.VolumeDichotomy.hasSingletonSlice_of_terminal_zero_variance R hT
    (hRb _ Subset.rfl)
  rw [hsup] at hp
  exact ⟨φ, hφ, R, hR, hfc, hRb, hp, C, hCc, hCs, hnorm⟩

end RicciFlow.Bamler.Structure
