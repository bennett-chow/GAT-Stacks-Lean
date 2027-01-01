/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Measure.BallProbability
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.MeasureTheory.ConditionalMap
import DifferentialGeometry.Geometry.Metric.Distance.MetricLocality

/-!
# Compatibility of normalized volumes on nested balls

Canonical subtype inclusions transport the smaller ball probability to the
conditional larger probability. Weighting by Vol(B_r)/Vol(B_1) makes restrictions
agree exactly, through those same inclusions. This is the source compatibility
law required by Cheeger--Colding I, (1.5), Theorems 1.6 and 1.10; compatible
pointed limit realizations are a separate construction.
-/

noncomputable section
open Set MeasureTheory
open scoped ProbabilityTheory ENNReal
open Bundle Manifold
open scoped Manifold ContDiff
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Integral.Measure
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Canonical nested-ball inclusion transports the smaller conditional volume
onto conditioning of the larger ball probability. -/
theorem map_inclusion_riemannianBallProbability_of_center_mem
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o x : M) {a s R : ℝ} (ha : 0 ≤ a) (hs : 0 < s) (hmargin : a + s ≤ R)
    (hx : x ∈ riemannianClosedBallOf g o a) :
    let hsub := riemannianClosedBallOf_subset_of_add_radius_le g ha hs.le hmargin hx
    (riemannianBallProbability g hg x s hs : Measure (riemannianClosedBallOf g x s)).map
      (Set.inclusion hsub) =
      (riemannianBallProbability g hg o R (by linarith) :
        Measure (riemannianClosedBallOf g o R))[|
          (Subtype.val : riemannianClosedBallOf g o R → M) ⁻¹' riemannianBallOf g x s] := by
  dsimp only
  have hRclosed : MeasurableSet (riemannianClosedBallOf g o R) :=
    (isClosed_le (continuous_riemannianEDist g o) continuous_const).measurableSet
  have hRopen : MeasurableSet (riemannianBallOf g o R) :=
    (isOpen_lt (continuous_riemannianEDist g o) continuous_const).measurableSet
  have hsopen : MeasurableSet (riemannianBallOf g x s) :=
    (isOpen_lt (continuous_riemannianEDist g x) continuous_const).measurableSet
  have hsRopen : riemannianBallOf g x s ⊆ riemannianBallOf g o R :=
    fun y hy => by
      calc
        riemannianEDistOf g o y ≤ riemannianEDistOf g o x + riemannianEDistOf g x y :=
          riemannianEDistOf_triangle g o x y
        _ ≤ ENNReal.ofReal a + riemannianEDistOf g x y := add_le_add hx le_rfl
        _ < ENNReal.ofReal a + ENNReal.ofReal s :=
          ENNReal.add_lt_add_left ENNReal.ofReal_ne_top hy
        _ = ENNReal.ofReal (a + s) := (ENNReal.ofReal_add ha hs.le).symm
        _ ≤ ENNReal.ofReal R := ENNReal.ofReal_le_ofReal hmargin
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hRfin : μ (riemannianBallOf g o R) ≠ ⊤ := ne_of_lt
    ((measure_mono (show riemannianBallOf g o R ⊆ riemannianClosedBallOf g o R from
      fun x hx => (show riemannianEDistOf g o x < ENNReal.ofReal R from hx).le)).trans_lt
      (hg.closedEBall_isCompact o R).measure_lt_top)
  apply (MeasurableEmbedding.subtype_coe hRclosed).map_injective
  rw [Measure.map_map measurable_subtype_coe (continuous_inclusion _).measurable,
    Set.val_comp_inclusion, map_subtype_riemannianBallProbability,
    ProbabilityTheory.map_cond_preimage _ measurable_subtype_coe hsopen,
    map_subtype_riemannianBallProbability,
    ProbabilityTheory.cond_cond_eq_cond_inter' hRopen hsopen hRfin,
    inter_eq_right.mpr hsRopen]

/-- Canonical nested-ball inclusion transports the smaller conditional volume
onto conditioning of the larger ball probability. -/
theorem map_inclusion_riemannianBallProbability
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) {s R : ℝ} (hs : 0 < s) (hsR : s ≤ R) :
    let hsub : riemannianClosedBallOf g o s ⊆ riemannianClosedBallOf g o R :=
      fun _ hx => hx.trans (ENNReal.ofReal_le_ofReal hsR)
    (riemannianBallProbability g hg o s hs : Measure (riemannianClosedBallOf g o s)).map
      (Set.inclusion hsub) =
      (riemannianBallProbability g hg o R (hs.trans_le hsR) :
        Measure (riemannianClosedBallOf g o R))[|
          (Subtype.val : riemannianClosedBallOf g o R → M) ⁻¹' riemannianBallOf g o s] := by
  have hx : o ∈ riemannianClosedBallOf g o 0 := by
    change riemannianEDistOf g o o ≤ ENNReal.ofReal 0
    rw [riemannianEDistOf_self]
    exact bot_le
  exact map_inclusion_riemannianBallProbability_of_center_mem g hg o o
    le_rfl hs (by simpa only [zero_add] using hsR) hx

private theorem scaled_cond {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : Set Ω) (c : ℝ≥0∞)
    (h0 : μ A ≠ 0) (hfin : μ A ≠ ⊤) :
    (c * μ A) • μ[|A] = c • μ.restrict A := by
  rw [ProbabilityTheory.cond, smul_smul, mul_assoc, ENNReal.mul_inv_cancel h0 hfin, mul_one]

/-- Weighting every canonical ball probability by its volume relative to one
unit ball gives exact compatibility under the original nested inclusions. -/
theorem map_inclusion_unit_normalized_riemannianBallProbability
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) {s R : ℝ} (hs : 0 < s) (hsR : s ≤ R) :
    let μ := riemannianVolumeMeasure I M g
    let hsub : riemannianClosedBallOf g o s ⊆ riemannianClosedBallOf g o R :=
      fun _ hx => hx.trans (ENNReal.ofReal_le_ofReal hsR)
    ((μ (riemannianBallOf g o s) / μ (riemannianBallOf g o 1)) •
      (riemannianBallProbability g hg o s hs : Measure (riemannianClosedBallOf g o s))).map
      (Set.inclusion hsub) =
      ((μ (riemannianBallOf g o R) / μ (riemannianBallOf g o 1)) •
        (riemannianBallProbability g hg o R (hs.trans_le hsR) :
          Measure (riemannianClosedBallOf g o R))).restrict
          ((Subtype.val : riemannianClosedBallOf g o R → M) ⁻¹' riemannianBallOf g o s) := by
  dsimp only
  let μ := riemannianVolumeMeasure I M g
  let c := (μ (riemannianBallOf g o 1))⁻¹
  have hsvol := riemannianBall_volume_ne_zero_ne_top g hg o hs
  have hRvol := riemannianBall_volume_ne_zero_ne_top g hg o (hs.trans_le hsR)
  have hRclosed : MeasurableSet (riemannianClosedBallOf g o R) :=
    (isClosed_le (continuous_riemannianEDist g o) continuous_const).measurableSet
  have hsopen : MeasurableSet (riemannianBallOf g o s) :=
    (isOpen_lt (continuous_riemannianEDist g o) continuous_const).measurableSet
  have hsRopen : riemannianBallOf g o s ⊆ riemannianBallOf g o R :=
    fun _ hx => hx.trans_le (ENNReal.ofReal_le_ofReal hsR)
  have hsub : riemannianClosedBallOf g o s ⊆ riemannianClosedBallOf g o R :=
    fun _ hx => hx.trans (ENNReal.ofReal_le_ofReal hsR)
  have hincl : Measurable (Set.inclusion hsub) := (continuous_inclusion hsub).measurable
  simp only [div_eq_mul_inv]
  rw [mul_comm _ ((riemannianVolumeMeasure I M g) (riemannianBallOf g o 1))⁻¹,
    mul_comm ((riemannianVolumeMeasure I M g) (riemannianBallOf g o R))]
  change ((c * μ (riemannianBallOf g o s)) •
    (riemannianBallProbability g hg o s hs : Measure (riemannianClosedBallOf g o s))).map
      (Set.inclusion hsub) =
      ((c * μ (riemannianBallOf g o R)) •
        (riemannianBallProbability g hg o R (hs.trans_le hsR) :
          Measure (riemannianClosedBallOf g o R))).restrict
          ((Subtype.val : riemannianClosedBallOf g o R → M) ⁻¹' riemannianBallOf g o s)
  apply (MeasurableEmbedding.subtype_coe hRclosed).map_injective
  rw [Measure.map_map measurable_subtype_coe hincl, Set.val_comp_inclusion,
    Measure.map_smul, map_subtype_riemannianBallProbability,
    ← Measure.restrict_map measurable_subtype_coe hsopen, Measure.map_smul,
    map_subtype_riemannianBallProbability, scaled_cond μ _ c hsvol.1 hsvol.2,
    scaled_cond μ _ c hRvol.1 hRvol.2, Measure.restrict_smul,
    Measure.restrict_restrict hsopen, inter_eq_left.mpr hsRopen]
  all_goals exact measurable_subtype_coe.aemeasurable

/-- Unit-ball normalization identifies every localized source outer mass with
its actual ambient Riemannian volume divided by the original unit-ball volume. -/
theorem unit_normalized_riemannianBallProbability_apply
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) (R : ℝ) (hR : 0 < R)
    (S : Set (riemannianClosedBallOf g o R))
    (hS : Subtype.val '' S ⊆ riemannianBallOf g o R) :
    let μ := riemannianVolumeMeasure I M g
    (μ (riemannianBallOf g o R) / μ (riemannianBallOf g o 1)) *
      (riemannianBallProbability g hg o R hR : Measure (riemannianClosedBallOf g o R)) S =
      μ (Subtype.val '' S) / μ (riemannianBallOf g o 1) := by
  dsimp only
  let μ := riemannianVolumeMeasure I M g
  have hvol := riemannianBall_volume_ne_zero_ne_top g hg o hR
  have hC : MeasurableSet (riemannianClosedBallOf g o R) :=
    (isClosed_le (continuous_riemannianEDist g o) continuous_const).measurableSet
  have hB : MeasurableSet (riemannianBallOf g o R) :=
    (isOpen_lt (continuous_riemannianEDist g o) continuous_const).measurableSet
  rw [riemannianBallProbability_toMeasure, comap_subtype_coe_apply hC,
    ProbabilityTheory.cond, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' hB,
    inter_eq_left.mpr hS]
  change (μ (riemannianBallOf g o R) / μ (riemannianBallOf g o 1)) *
    ((μ (riemannianBallOf g o R))⁻¹ * μ (Subtype.val '' S)) =
      μ (Subtype.val '' S) / μ (riemannianBallOf g o 1)
  rw [div_eq_mul_inv, div_eq_mul_inv]
  calc
    _ = (μ (riemannianBallOf g o R) * (μ (riemannianBallOf g o R))⁻¹) *
        μ (Subtype.val '' S) * (μ (riemannianBallOf g o 1))⁻¹ := by ring
    _ = _ := by rw [ENNReal.mul_inv_cancel hvol.1 hvol.2, one_mul]

/-- The exact finite-measure weight used by the normalized exhaustion producer. -/
theorem unit_normalized_finiteBallProbability_apply
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) (R : ℝ) (hR : 0 < R)
    (S : Set (riemannianClosedBallOf g o R))
    (hS : Subtype.val '' S ⊆ riemannianBallOf g o R) :
    let μ := riemannianVolumeMeasure I M g
    (((μ (riemannianBallOf g o R) / μ (riemannianBallOf g o 1)).toNNReal •
      (riemannianBallProbability g hg o R hR).toFiniteMeasure :
        FiniteMeasure (riemannianClosedBallOf g o R)) :
        Measure (riemannianClosedBallOf g o R)) S =
      μ (Subtype.val '' S) / μ (riemannianBallOf g o 1) := by
  dsimp only
  have hvolR := riemannianBall_volume_ne_zero_ne_top g hg o hR
  have hvol1 := riemannianBall_volume_ne_zero_ne_top g hg o (by norm_num : 0 < (1 : ℝ))
  simp only [FiniteMeasure.toMeasure_smul,
    ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  rw [ENNReal.coe_toNNReal (ENNReal.div_ne_top hvolR.2 hvol1.1)]
  exact unit_normalized_riemannianBallProbability_apply g hg o R hR S hS


end DifferentialGeometry
