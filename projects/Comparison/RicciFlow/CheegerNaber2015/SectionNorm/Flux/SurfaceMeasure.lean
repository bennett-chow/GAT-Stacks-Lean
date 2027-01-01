import RicciFlow.CheegerNaber2015.SectionNorm.Flux.Green
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

/-! Weighted induced level-set area as a locally finite ambient Borel measure. -/

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Topology.Morse
open Geometry.Operator Integral.Measure

variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (f : M → ℝ) (a : ℝ) : MeasurableSpace (LevelSetSpace f a) :=
  borel (LevelSetSpace f a)
private local instance (f : M → ℝ) (a : ℝ) : BorelSpace (LevelSetSpace f a) := ⟨rfl⟩

/-- The inclusion of a regular level pushes its weighted hypersurface area
to an ambient Borel measure. The weight is the positive part of w. -/
def regularLevelWeightedMeasure (g : SmoothRiemannianMetric I M) (f : M → ℝ) (a : ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hreg : ∀ x, f x = a → ¬ IsCriticalPointAt I f x)
    (w : M → ℝ) : Measure M :=
  letI := manifoldLevelSetChartedSpace I f a hf hreg
  letI := manifoldLevelSetIsManifold I f a hf hreg
  letI : SigmaCompactSpace (LevelSetSpace f a) :=
    (isClosed_eq hf.continuous continuous_const).sigmaCompactSpace
  let A := riemannianVolumeMeasure 𝓘(ℝ, MorseModel m) (LevelSetSpace f a)
    (levelSetMetric I g f a hf hreg)
  (A.withDensity (fun y => ENNReal.ofReal (w y.1))).map Subtype.val

theorem regularLevelWeightedMeasure_finiteOnCompacts (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (a : ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ x, f x = a → ¬ IsCriticalPointAt I f x) {w : M → ℝ}
    (hw : Continuous (fun y : LevelSetSpace f a => w y.1)) :
    IsFiniteMeasureOnCompacts (regularLevelWeightedMeasure I g f a hf hreg w) := by
  let := manifoldLevelSetChartedSpace I f a hf hreg
  let := manifoldLevelSetIsManifold I f a hf hreg
  let : SigmaCompactSpace (LevelSetSpace f a) :=
    (isClosed_eq hf.continuous continuous_const).sigmaCompactSpace
  let gL := levelSetMetric I g f a hf hreg
  let A := riemannianVolumeMeasure 𝓘(ℝ, MorseModel m) (LevelSetSpace f a) gL
  let : IsLocallyFiniteMeasure A := riemannianVolumeMeasure_isLocallyFiniteMeasure gL
  let : IsLocallyFiniteMeasure (A.withDensity (fun y => ENNReal.ofReal (w y.1))) :=
    IsLocallyFiniteMeasure.withDensity_ofReal hw
  constructor
  intro K hK
  change (A.withDensity (fun y => ENNReal.ofReal (w y.1))).map Subtype.val K < ⊤
  rw [Measure.map_apply continuous_subtype_val.measurable hK.measurableSet]
  exact ((isClosed_eq hf.continuous continuous_const).isClosedEmbedding_subtypeVal
    |>.isCompact_preimage hK).measure_lt_top

theorem integral_regularLevelWeightedMeasure (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (a : ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ x, f x = a → ¬ IsCriticalPointAt I f x) {w : M → ℝ}
    (hw : Continuous (fun y : LevelSetSpace f a => w y.1))
    (hw0 : ∀ x, f x = a → 0 ≤ w x) {φ : M → ℝ} (hφ : Continuous φ) :
    (∫ x, φ x ∂regularLevelWeightedMeasure I g f a hf hreg w) =
      regularLevelIntegral I g f a hf hreg (fun x => φ x * w x) := by
  let := manifoldLevelSetChartedSpace I f a hf hreg
  let := manifoldLevelSetIsManifold I f a hf hreg
  let : SigmaCompactSpace (LevelSetSpace f a) :=
    (isClosed_eq hf.continuous continuous_const).sigmaCompactSpace
  let A := riemannianVolumeMeasure 𝓘(ℝ, MorseModel m) (LevelSetSpace f a)
    (levelSetMetric I g f a hf hreg)
  let d := fun y : LevelSetSpace f a => ENNReal.ofReal (w y.1)
  change (∫ x, φ x ∂(A.withDensity d).map Subtype.val) =
    ∫ y : LevelSetSpace f a, φ y.1 * w y.1 ∂A
  rw [integral_map continuous_subtype_val.measurable.aemeasurable hφ.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (f := d)
      (ENNReal.measurable_ofReal.comp hw.measurable)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with y
  change (ENNReal.ofReal (w y.1)).toReal • φ y.1 = φ y.1 * w y.1
  rw [ENNReal.toReal_ofReal (hw0 y.1 y.2), smul_eq_mul, mul_comm]

end DifferentialGeometry.Topology.Morse
