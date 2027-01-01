import RicciFlow.VolumeDichotomy.GaussianCalibrationRemainder
import RicciFlow.VolumeDichotomy.ScalarLowerBound

/-! # The scalar Gaussian remainder on the actual normalized shrinker

Source: `VolumeDichotomy02.tex`, §4 scalar-band error, and
the project notes, `bridge:calibration-remainder`.
The published fixed-model moment and the proved scalar floor give the actual
sublevel volume input; no Gaussian remainder estimate is assumed.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] in
/-- The scalar floor turns every Li–Wang scalar moment into an actual
sublevel-volume estimate. Growth of arbitrary positive order is allowed. -/
theorem sublevel_mass_growth_of_liWangMoment
    (hLW : LiWangMomentStatement g f) {m : ℝ} (hm : 0 < m)
    (hlower : ∀ x, m ≤ metricScalarAt g x) :
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      IntegrableOn (fun _ : M => (1:ℝ)) {x | f x ≤ t} (riemannianVolumeMeasure I M g) ∧
        (∫ _x in {x | f x ≤ t}, (1:ℝ) ∂riemannianVolumeMeasure I M g) ≤
          C*(1+t)^(1+δ) := by
  intro δ hδ
  let η := min δ (1/2:ℝ)
  have hη : 0 < η := lt_min hδ (by norm_num)
  have hη1 : η < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hηδ : η ≤ δ := min_le_left _ _
  obtain ⟨C,hC,hsub⟩ := hLW η hη hη1
  let L := (m^(2-η))⁻¹
  have hmp : 0 < m^(2-η) := Real.rpow_pos_of_pos hm _
  have hL : 0 < L := inv_pos.mpr hmp
  have hdom (x : M) : 1 ≤ L*(metricScalarAt g x)^(2-η) := by
    have hpow := Real.rpow_le_rpow hm.le (hlower x) (show 0 ≤ 2-η by linarith)
    have hh := (one_le_div hmp).mpr hpow
    simpa only [L,div_eq_inv_mul] using hh
  refine ⟨L*C,mul_pos hL hC,?_⟩
  intro t ht
  have hi : IntegrableOn (fun _ : M => (1:ℝ)) {x | f x ≤ t}
      (riemannianVolumeMeasure I M g) := by
    apply ((hsub t ht).1.const_mul L).mono' measurable_const.aestronglyMeasurable
    exact ae_of_all _ fun x => by simpa using hdom x
  refine ⟨hi,?_⟩
  calc
    _ ≤ ∫ x in {x | f x ≤ t}, L*(metricScalarAt g x)^(2-η)
        ∂riemannianVolumeMeasure I M g :=
      integral_mono hi ((hsub t ht).1.const_mul L) hdom
    _ = L * ∫ x in {x | f x ≤ t}, (metricScalarAt g x)^(2-η)
        ∂riemannianVolumeMeasure I M g := integral_const_mul _ _
    _ ≤ L*(C*(1+t)^(1+η)) := mul_le_mul_of_nonneg_left (hsub t ht).2 hL.le
    _ ≤ _ := by
      have hp := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 1+t by linarith)
        (show 1+η ≤ 1+δ by linarith)
      have hh := mul_le_mul_of_nonneg_left hp (mul_pos hL hC).le
      nlinarith

/-- The scalar Gaussian remainder estimate on the actual normalized shrinker. -/
theorem gaussian_calibration_remainder_of_liWangMoment
    (hn : normalizedGradientRicciSoliton g f) (hLW : LiWangMomentStatement g f)
    {m : ℝ} (hm : 0 < m) (hlower : ∀ x, m ≤ metricScalarAt g x)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ D : ℝ, 0 < D ∧ ∀ T : ℝ, 1 ≤ T →
      Integrable (fun x => ((1+f x)^(-(1/2:ℝ))+T⁻¹)*gaussianWeight (f : M → ℝ) T x)
        (riemannianVolumeMeasure I M g) ∧
      (∫ x, ((1+f x)^(-(1/2:ℝ))+T⁻¹)*gaussianWeight (f : M → ℝ) T x
        ∂riemannianVolumeMeasure I M g) ≤ D*(T^(1/2+ε)+T^ε) := by
  exact gaussian_calibration_remainder_of_sublevel_mass _ (f : M → ℝ)
    f.contMDiff.continuous.measurable (normalizedGradientRicciSoliton_potential_nonneg hn)
    (sublevel_mass_growth_of_liWangMoment hLW hm hlower) hε0 hε1

section ZeroAVR
variable [ConnectedSpace M] [T2Space (TangentBundle I M)]

/-- End-to-end scalar-band Gaussian remainder from the fixed-model ball
moment and the same zero-AVR heat/regularity/exclusion inputs as Appendix A. -/
theorem gaussian_calibration_remainder_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (hball : LiWangBallMomentStatement g f) {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ D : ℝ, 0 < D ∧ ∀ T : ℝ, 1 ≤ T →
      Integrable (fun x => ((1+f x)^(-(1/2:ℝ))+T⁻¹)*gaussianWeight (f : M → ℝ) T x)
        (riemannianVolumeMeasure I M g) ∧
      (∫ x, ((1+f x)^(-(1/2:ℝ))+T⁻¹)*gaussianWeight (f : M → ℝ) T x
        ∂riemannianVolumeMeasure I M g) ≤ D*(T^(1/2+ε)+T^ε) := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨m,hm,hlower⟩ := scalar_lower_bound_of_zero_avr_at_center
    hn hdim hzero κ hcompare hreg hexclude
  exact gaussian_calibration_remainder_of_liWangMoment hn
    (liWangMoment_of_ballMoment g f hn hdim hball) hm hlower hε0 hε1

end ZeroAVR
end RicciFlow.VolumeDichotomy
