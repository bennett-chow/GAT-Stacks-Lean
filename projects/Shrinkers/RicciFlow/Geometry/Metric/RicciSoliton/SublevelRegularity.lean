/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.CriticalSetNull
import RicciFlow.MeasureTheory.Distribution.AbsolutelyContinuous
import DifferentialGeometry.Geometry.Metric.RicciSoliton.PotentialGrowth

/-! # Absolute continuity of actual shrinker sublevel integrals

Above half the dimension, nullity of the critical set removes the singular
part of the potential distribution. Properness gives finite mass on compact
height bands. These statements use the actual volume and scalar integrals.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open scoped ContDiff Manifold ENNReal

namespace DifferentialGeometry.Geometry
variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 1))) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem sublevelMeasure_ac_of_absolutelyContinuous
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hsol : normalizedGradientRicciSoliton g f) (ν : Measure M)
    (hν : ν ≪ riemannianVolumeMeasure (I := I) (M := M) g)
    {a b : ℝ} (ha : ((n + 1 : ℕ) : ℝ) / 2 < a) (hab : a ≤ b)
    (hfinite : ν {x | f x ≤ b} ≠ (⊤ : ℝ≥0∞)) :
    AbsolutelyContinuousOnInterval (fun s => ν.real {x | f x < s}) a b := by
  apply Measure.absolutelyContinuousOnInterval_sublevelMeasure ν
    f.contMDiff.continuous.measurable hab hfinite
  have hvol :=
    RicciFlow.Analysis.Manifold.Coarea.map_volume_restrict_absolutelyContinuous_of_critical_null
      g f.contMDiff
      (measurableSet_Icc.preimage f.contMDiff.continuous.measurable)
      (show riemannianVolumeMeasure (I := I) (M := M) g
        ((f ⁻¹' Icc a b) ∩ {x | mfderiv I 𝓘(ℝ, ℝ) f x = 0}) = 0 from by
        apply measure_mono_null _
          (normalizedGradientRicciSoliton_volume_critical_above_half_dim_eq_zero hsol)
        exact fun x hx => ⟨ha.trans_le hx.1.1, hx.2⟩)
  exact ((hν.restrict _).map f.contMDiff.continuous.measurable).trans hvol

variable [ConnectedSpace M]

/-- The actual sublevel-volume function of a complete connected normalized
shrinker is absolutely continuous on every compact height band strictly
above half the dimension, including critical heights. -/
theorem normalizedGradientRicciSoliton_absolutelyContinuous_sublevelVolume
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hsol : normalizedGradientRicciSoliton g f)
    {a b : ℝ} (ha : ((n + 1 : ℕ) : ℝ) / 2 < a) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval
      (fun s => (riemannianVolumeMeasure (I := I) (M := M) g).real {x | f x < s}) a b := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) := ⟨by simp⟩
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hc := normalizedGradientRicciSoliton_isCompact_sublevel_of_isProperMap hsol
    (normalizedGradientRicciSoliton_potential_isProperMap hsol) b
  exact sublevelMeasure_ac_of_absolutelyContinuous hsol _ .rfl ha hab hc.measure_lt_top.ne

/-- The actual scalar-curvature mass of shrinker sublevels is absolutely
continuous on the same height bands. Scalar nonnegativity and compact-band
integrability identify it with the cumulative scalar-weighted volume measure. -/
theorem normalizedGradientRicciSoliton_absolutelyContinuous_sublevelScalarMass
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hsol : normalizedGradientRicciSoliton g f)
    {a b : ℝ} (ha : ((n + 1 : ℕ) : ℝ) / 2 < a) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval
      (fun s => ∫ x in {x | f x < s}, metricScalarAt g x
        ∂riemannianVolumeMeasure (I := I) (M := M) g) a b := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let ν := μ.withDensity (fun x => ENNReal.ofReal (metricScalarAt g x))
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) := ⟨by simp⟩
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hc := normalizedGradientRicciSoliton_isCompact_sublevel_of_isProperMap hsol
    (normalizedGradientRicciSoliton_potential_isProperMap hsol) b
  have hnonneg : ∀ x, 0 ≤ metricScalarAt g x := normalizedGradientRicciSoliton_scalar_nonneg hsol
  have hint : IntegrableOn (metricScalarAt g) {x | f x ≤ b} μ :=
    (metricScalar_smooth g).continuous.continuousOn.integrableOn_compact hc
  have hfinite : ν {x | f x ≤ b} ≠ (⊤ : ℝ≥0∞) := by
    dsimp only [ν]
    rw [withDensity_apply _ (isClosed_le f.contMDiff.continuous continuous_const).measurableSet,
      ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnonneg)]
    exact ENNReal.ofReal_ne_top
  have hac := sublevelMeasure_ac_of_absolutelyContinuous hsol ν
    (withDensity_absolutelyContinuous _ _) ha hab hfinite
  apply hac.congr
  intro s hs
  have hs' : s ≤ b := (show s ∈ Icc a b by simpa only [uIcc_of_le hab] using hs).2
  have hint' := hint.mono_set (show {x | f x < s} ⊆ {x | f x ≤ b} from
    fun _ hx => hx.le.trans hs')
  change (ν {x | f x < s}).toReal = _
  dsimp only [ν]
  rw [withDensity_apply _ (isOpen_lt f.contMDiff.continuous continuous_const).measurableSet,
    ← ofReal_integral_eq_lintegral_ofReal hint' (Filter.Eventually.of_forall hnonneg),
    ENNReal.toReal_ofReal (integral_nonneg hnonneg)]

end DifferentialGeometry.Geometry
