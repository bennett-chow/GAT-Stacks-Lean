/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOptimalHeightCoupling
import RicciFlow.VolumeDichotomy.ClosedGaussianLawOnDensePoles
import RicciFlow.VolumeDichotomy.ClosedLineFactorKernel
import RicciFlow.Bamler.MetricFlow.Transport

/-! # Gaussian height and spatial product imply independence of the projected transition -/
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory Bamler
open MeasureTheory.ProbabilityMeasure
open scoped Topology ENNReal NNReal
universe u v
namespace RicciFlow.VolumeDichotomy
variable {I : Set ℝ} (P : MetricFlow.{u} I) (X : I → Type u) [∀ t, MetricSpace (X t)]
  (e : ∀ t, WithLp 2 (X t × ℝ) ≃ᵢ P.Slice t)
private local instance (t : I) : MeasurableSpace (X t) := borel (X t)
private local instance (t : I) : BorelSpace (X t) := ⟨rfl⟩

private theorem slice_pythagoras (t : I) (a b : P.Slice t) :
    dist a b ^ 2 =
      dist (closedLineFactorProjection P X e t a) (closedLineFactorProjection P X e t b) ^ 2 +
      (closedLineFactorReal P X e t a - closedLineFactorReal P X e t b) ^ 2 := by
  let x := (e t).symm a
  let y := (e t).symm b
  have same := (e t).symm.isometry.dist_eq a b
  have dist' := WithLp.prod_dist_eq_add (p := 2) (by norm_num) x y
  rw [show (2 : ℝ≥0∞).toReal = (2:ℝ) by norm_num,Real.rpow_two,Real.rpow_two,← Real.sqrt_eq_rpow]
    at dist'
  rw [← same]
  change dist x y ^ 2 = dist x.fst y.fst ^ 2 + (x.snd-y.snd)^2
  rw [dist', Real.sq_sqrt (by positivity),Real.dist_eq,sq_abs]

/-- On completed product slices, native heat transport contraction and the regular Gaussian
height laws force the horizontal marginal to be independent of the later real coordinate.
This applies to the original kernel at every pole, including singular limit points. -/
theorem closedLine_projected_independence_of_dense_gaussian_heights
    (rows : ∀ s t (hs : s < t), ∃ (V : Type v) (m : V → P.Slice t), DenseRange m ∧ ∀ x,
      (P.kernel s t hs.le (m x)).map (closedLineFactorReal P X e s) =
        gaussianReal (closedLineFactorReal P X e t (m x)) (2 * Real.toNNReal ((t : ℝ) - s))) :
    ClosedLineFactorProjectedIndependence P X e := by
  intro s t hst x z
  rcases hst.eq_or_lt with rfl|before
  · rw [P.kernel_refl,Kernel.id_apply,Kernel.id_apply,Measure.map_dirac',Measure.map_dirac']
    · simp only [closedLineFactorProjection,closedLineFactorZero,IsometryEquiv.symm_apply_apply]
    all_goals exact (closedLineFactorProjection_lipschitz P X e s).continuous.measurable
  let π := closedLineFactorProjection P X e s
  let h := closedLineFactorReal P X e s
  let h' := closedLineFactorReal P X e t
  let a := e t (WithLp.toLp 2 (x,z))
  let b := closedLineFactorZero P X e t x
  let μ := P.kernelProbability s t before.le a
  let ν := P.kernelProbability s t before.le b
  have hc := closedLineFactorReal_continuous P X e s
  obtain ⟨V,m,md,mr⟩ := rows s t before
  have allrows := closedLine_gaussian_law_of_dense_poles P s t before.le h h' hc
    (closedLineFactorReal_continuous P X e t) m md mr
  have mean (p : P.Slice t) : Integrable h (P.kernel s t before.le p) ∧
      (∫ y, h y ∂P.kernel s t before.le p) = h' p := by
    have pmap := allrows p
    have hI : Integrable id ((P.kernel s t before.le p).map h) := by
      rw [pmap]; exact (memLp_id_gaussianReal 1).integrable (by norm_num)
    refine ⟨hI.comp_measurable hc.measurable,?_⟩
    rw [← integral_map hc.measurable.aemeasurable (f := fun r : ℝ => r) (by fun_prop),
      pmap,integral_id_gaussianReal]
  refine closedLine_projected_law_of_saturated_height_transport μ ν h π hc
    (closedLineFactorProjection_lipschitz P X e s).continuous.measurable ?_ ?_
    (mean a).1 (mean b).1 ?_
  · intro p q
    have sq := slice_pythagoras P X e s p q
    change dist p q ^ 2 = dist (π p) (π q) ^ 2 + (h p-h q)^2 at sq
    apply (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mp
    rw [sq_abs]
    nlinarith [sq_nonneg (dist (π p) (π q))]
  · intro p q sat
    have sq := slice_pythagoras P X e s p q
    change dist p q ^ 2 = dist (π p) (π q) ^ 2 + (h p-h q)^2 at sq
    rw [← sat,sq_abs] at sq
    exact dist_eq_zero.mp (by nlinarith)
  · have eqn := slice_pythagoras P X e t a b
    have sameπ : closedLineFactorProjection P X e t a = closedLineFactorProjection P X e t b := by
      simp [a,b,closedLineFactorZero,closedLineFactorProjection]
    rw [sameπ,dist_self,zero_pow (by decide : 2 ≠ 0),zero_add] at eqn
    have d : dist a b = |h' a - h' b| := by
      have ha := abs_nonneg (h' a-h' b)
      have hb := dist_nonneg (x := a) (y := b)
      change dist a b ^ 2 = (h' a-h' b)^2 at eqn
      exact (sq_eq_sq₀ hb ha).mp (by rw [sq_abs]; exact eqn)
    change wassersteinOnePrimal μ ν ≤ ENNReal.ofReal
      |(∫ y, h y ∂P.kernel s t before.le a) - ∫ y, h y ∂P.kernel s t before.le b|
    rw [(mean a).2,(mean b).2,← d,← edist_dist]
    exact P.wassersteinOnePrimal_kernel_le_edist s t before.le a b

end RicciFlow.VolumeDichotomy
