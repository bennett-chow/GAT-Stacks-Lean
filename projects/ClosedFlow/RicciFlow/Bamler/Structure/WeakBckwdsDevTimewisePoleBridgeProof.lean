/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevTimewisePoleConvergenceProof
import RicciFlow.Bamler.Structure.LimitRowRegularStarParabolic
import RicciFlow.Bamler.Structure.LimitRowWholePrimeDenseWindow

/-! # (TW-c-M) and (TW-c-Br): the slab-slice reading of a limit row (job J695)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`
(line 7200, "the convergence … is time-wise at time `t*`").

Both children of J681's glue `weakBckwdsDevTimewisePoleConvergence_of_children` are proved here,
generically over one `LimitRow`:
* `LimitRow.continuous_slabSliceAt` (generic, reusable for (TW-b-M)): at a slab time `τ < 0` the
  slab-slice reading `w ↦ ⟨w, _⟩` is continuous for the manifold topology, because the slab
  slice is the full-support subtype of the Riemannian slice of `g(T + τ)`, whose topology is
  (definitionally) the manifold topology, and the support inclusion is then an isometric
  equivalence (`ofConjugateHeatFlowSupportSliceIsometry`);
* (TW-c-M) `limitRowSlabSliceMeasurable`: hence Borel measurable;
* (TW-c-Br) `limitRowSlabPoleBridge`: the `Subtype.val` image of the slab-pair probability is
  the pole kernel of the slab flow (`ofConjugateHeatFlowSupport_map_probability`), which is the
  row conjugate measure `conjugateKernelMeasure g K T p (T + τ)`
  (`LimitRow.slabConjugate_probability`); the reading is a left inverse of `Subtype.val`.

Closed: `weakBckwdsDevTimewisePoleConvergence` ((TW-c)).

No proof here uses `LemWeakBckwdsPseudoStatement`, (SC), (SC-a), (FX), (WC1), (WC2), (PW-*),
(K′), (D), (D-K), (K1)/(K1-a), CurvBall lemmas, `hstar`, `NashRowOriginalRadius*`, `hDevWA`,
any spine box, `d_s|ℛ = d_g` or time-shift invariance.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open RicciFlow.Geometry.ModelChange RicciFlow.Bamler.Transport
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open MeasureTheory.ProbabilityMeasure
open scoped Manifold ContDiff ENNReal NNReal Topology BoundedContinuousFunction
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : MeasurableSpace X.M := borel _
private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : BorelSpace X.M := ⟨rfl⟩

/-! ## Generic: the inverse of a full-support inclusion -/

/-- At a time where `μ_t` has full support, the inverse of the support inclusion pushes `μ_t`
forward to the distinguished probability of the support pair. -/
theorem map_ofConjugateHeatFlowSupportSliceIsometry_symm_probability {I : Set ℝ}
    {F : MetricFlow.{u} I} (μ : F.ConjugateHeatFlow) (t : I)
    (h : (μ.probability t : Measure (F.Slice t)).support = univ) :
    (μ.probability t : Measure (F.Slice t)).map
        (ofConjugateHeatFlowSupportSliceIsometry μ t h).symm =
      ((ofConjugateHeatFlowSupport μ).conjugate.probability t :
        Measure ((ofConjugateHeatFlowSupport μ).flow.Slice t)) := by
  refine (congrArg (Measure.map _) (ofConjugateHeatFlowSupport_map_probability μ t).symm).trans ?_
  refine (Measure.map_map
    (ofConjugateHeatFlowSupportSliceIsometry μ t h).symm.continuous.measurable
    (μ.restrictSupport_measurableEmbedding t).measurable).trans ?_
  exact Measure.map_id

/-! ## The slab-slice reading is continuous (generic) -/

/-- The slab-slice reading of a limit row, written with a slab time of `Icc shiftStart 0`, is
continuous: the slab slice of `g(T + t)` carries the manifold topology (`RiemannianSlice`), and
the support inclusion is an isometric equivalence at `t < 0`. -/
theorem LimitRow.continuous_slabSliceAt_Icc [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : LimitRow.{u} E Y) (t : Icc Z.shiftStart 0) (ht : (t : ℝ) < 0) :
    Continuous fun w : Z.M => (ofConjugateHeatFlowSupportSliceIsometry Z.slabConjugate t
      (Z.slabConjugate_support_eq_univ_of_lt t ht)).symm (w : Z.slabFlow.Slice t) :=
  (ofConjugateHeatFlowSupportSliceIsometry Z.slabConjugate t
    (Z.slabConjugate_support_eq_univ_of_lt t ht)).symm.continuous.comp continuous_id

/-- **Generic: the slab-slice reading of a limit row is continuous** (reusable for (TW-b-M)). -/
theorem LimitRow.continuous_slabSliceAt [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : LimitRow.{u} E Y) (τ : Z.slabPair.times) (hτ : (τ : ℝ) < 0) :
    Continuous (Z.slabSliceAt τ hτ) :=
  Z.continuous_slabSliceAt_Icc τ hτ

/-- **(TW-c-M) proved.** -/
theorem limitRowSlabSliceMeasurable : LimitRowSlabSliceMeasurableStatement.{u} E := by
  intro _ Y Z τ hτ
  exact (Z.continuous_slabSliceAt τ hτ).measurable

/-! ## The conjugate bridge -/

/-- The bridge, written with a slab time of `Icc shiftStart 0`. -/
theorem LimitRow.map_slabSliceAt_Icc_conjugateKernelMeasure [NeZero (Module.finrank ℝ E)]
    {Y : ℝ} (Z : LimitRow.{u} E Y) (t : Icc Z.shiftStart 0) (ht : (t : ℝ) < 0) :
    (conjugateKernelMeasure Z.S.base.metric Z.K Z.T Z.p (Z.T + t)).map
        (ofConjugateHeatFlowSupportSliceIsometry Z.slabConjugate t
          (Z.slabConjugate_support_eq_univ_of_lt t ht)).symm =
      ((ofConjugateHeatFlowSupport Z.slabConjugate).conjugate.probability t :
        Measure ((ofConjugateHeatFlowSupport Z.slabConjugate).flow.Slice t)) :=
  (congrArg (Measure.map _) (Z.slabConjugate_probability t).symm).trans
    (map_ofConjugateHeatFlowSupportSliceIsometry_symm_probability Z.slabConjugate t
      (Z.slabConjugate_support_eq_univ_of_lt t ht))

/-- **(TW-c-Br) proved.** -/
theorem limitRowSlabPoleBridge : LimitRowSlabPoleBridgeStatement.{u} E := by
  intro _ Y Z τ hτ
  exact Z.map_slabSliceAt_Icc_conjugateKernelMeasure τ hτ

/-! ## (TW-c) closed -/

/-- **(TW-c) proved**: J681's glue over (TW-c-M) and (TW-c-Br). -/
theorem weakBckwdsDevTimewisePoleConvergence :
    WeakBckwdsDevTimewisePoleConvergenceStatement.{u} E :=
  weakBckwdsDevTimewisePoleConvergence_of_children limitRowSlabSliceMeasurable
    limitRowSlabPoleBridge

end RicciFlow.Bamler.Structure
