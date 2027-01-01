/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.ScalarSplitting
import RicciFlow.VolumeDichotomy.CanonicalHeatContinuity
import RicciFlow.VolumeDichotomy.KernelComparison
import RicciFlow.VolumeDichotomy.HeatMoments
import RicciFlow.VolumeDichotomy.ScalarCore

/-! # Uniform positive scalar curvature on the zero-AVR branch
At a large-potential pole of small scalar curvature the explicit centered
heat coordinate passes the Li–Wang tests at radius 3/ε. Zero AVR excludes
this radius. A compact minimum gives a single bound on the entire shrinker.
-/

noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology

namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Recover the caloric first moment and centered second moment on every
negative slice from nonnegative heat comparison. -/
theorem scalarHeatSlice_of_comparison (hn : normalizedGradientRicciSoliton g f)
    (hdim : Module.finrank ℝ E = 4) (μ : M → ℝ → Measure M)
    (hprob : ∀ x t, IsProbabilityMeasure (μ x t))
    (hc : NonnegativeHeatSupersolutionComparisonStatement hn μ)
    (x : M) (s : ℝ) (hs : s < 0) : ScalarHeatSlice hn (μ x s) x s := by
  let Y := scalarCanonicalHeat hn
  have htest (b : ℝ) := quadratic_comparison_of_heat_coordinate hn μ hc Y x s b hs
    (scalarCanonicalPotential_add_time_joint_continuousOn hn s)
    (fun t _ => scalarCanonicalHeat_smooth hn t)
    (fun t ht y =>
      (scalarCanonicalHeat_heat hn hdim (ht.2.trans_lt zero_lt_one) y).hasDerivWithinAt)
    (fun _ _ _ => rfl)
    (fun _ ht => scalarCanonicalPotential_nonneg hn (ht.2.trans_lt zero_lt_one))
    (fun t ht y => by
      dsimp only [Y]
      rw [scalarCanonicalHeat_gradient_identity hn (ht.2.trans_lt zero_lt_one)]
      exact sub_le_self _ (mul_nonneg (sq_nonneg _)
        (scalarCanonicalScalar_nonneg hn (ht.2.trans_lt zero_lt_one) y)))
  have hstart (b : ℝ) : solitonHeatQuadratic Y s b s = fun y => (Y s y - b)^2 := by
    funext y
    simp [solitonHeatQuadratic]
  have hfinish (b : ℝ) : solitonHeatQuadratic Y s b 0 x =
      (f x - b)^2 + (2 * |s| * f x + 2 * s^2) := by
    simp only [solitonHeatQuadratic, Y, scalarCanonicalHeat_zero, abs_of_neg hs]
    ring
  have : IsProbabilityMeasure (μ x s) := hprob x s
  obtain ⟨hi, hmean, hsqi, hvar⟩ := translated_square_bounds_force_mean (μ x s) (Y s)
    (fun b => (hstart b) ▸ (htest b).1)
    (fun b => by simpa only [hstart, hfinish] using (htest b).2)
  refine ⟨hi, hmean, hsqi, hvar.trans ?_⟩
  rw [abs_of_neg hs]
  nlinarith [sq_nonneg s]

/-- On the zero-AVR branch one positive scalar lower bound works at every
point. The fixed-model heat-kernel and Li–Wang facts are explicit parameters. -/
theorem uniform_scalar_lower_bound_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (μ : M → ℝ → Measure M) (hk : FixedModelKernelInputs hn μ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hregular : LiWangRegularityStatement hn μ ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hzero : ∀ o, BallVolumeRatioLimit g o 0) :
    ∃ m : ℝ, 0 < m ∧ ∀ x, m ≤ metricScalarAt g x := by
  let r := 3/ε
  have hr : 0 < r := div_pos (by norm_num) hε
  have hscale : ε * r = 3 := by dsimp [r]; field_simp
  obtain ⟨A, hA, htest⟩ := singleHeatCoordinateTest_of_moments hn hdim hε hε1 hr
  let c := min 1 (ε/r^2)
  have hc : 0 < c := lt_min zero_lt_one (div_pos hε (sq_pos_of_pos hr))
  have hnonemptyDim : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; decide⟩
  apply uniform_positive_lower_bound_of_exterior
    (normalizedGradientRicciSoliton_potential_tendsto_cocompact_atTop hn)
    (metricScalar_smooth g).continuous (scalar_pos_of_zero_avr_cylinder_exclusion hn hexclude hzero)
  refine ⟨A, c, hc, ?_⟩
  intro x hAx
  by_contra! hlow
  have hs1 := hlow.le.trans (min_le_left (1 : ℝ) (ε/r^2))
  have hs2 : r^2 * metricScalarAt g x ≤ ε := by
    rw [mul_comm]
    exact (le_div_iff₀ (sq_pos_of_pos hr)).mp (hlow.le.trans (min_le_right _ _))
  apply no_singleHeatCoordinateTest_of_zero_avr hn hregular hexclude hzero hscale.ge x
    (scalarCanonicalCoordinate hn x)
  apply htest x hAx hs1 hs2 (μ x) (hk.probability x)
    (scalarHeatSlice_of_comparison hn hdim μ hk.probability hk.comparison x)
    (fun s hs => (hk.duhamel x s hs).scalar_integrable)
    (fun s hs => (hk.duhamel x s hs).ricci_integrable)
    (fun s hs => (hk.duhamel x s hs).ricci_time_integrable)
    (fun s hs => (hk.duhamel x s hs).scalar_duhamel)
  apply hk.defect_time_measurable x (f x) _ _ (hA.trans_le hAx)
  · apply (div_le_iff₀ hε).2
    have he : ε^2 ≤ 1 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr he)]
  · exact mul_neg_of_neg_of_pos (neg_neg_of_pos hε) (sq_pos_of_pos hr)

end RicciFlow.VolumeDichotomy
