import IndexTheory.Analysis.SmoothTwoFormEigenbasis
import IndexTheory.Analysis.TwoFormHeatEvaluation
import IndexTheory.Geometry.MetricFormCauchySchwarz
import IndexTheory.Analysis.TwoFormStarHeatTrace
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The scalar spectral density of the star-inserted two-form heat flow -/
noncomputable section
open Manifold DifferentialGeometry Module.End MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace Topology

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [I.Boundaryless] [T2Space M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private abbrev Mode (g : SmoothRiemannianMetric I M) :=
  Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
    Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ))

private def starDensityTerm (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (t : ℝ) (i : Mode g) (x : M) : ℝ :=
  2 * Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t) *
    metricExteriorInnerAt g x (metricHodgeStarTwoForm g o (hodgeTwoFormEigenform g o i) x)
      (hodgeTwoFormEigenform g o i x)

/-- The scalar spectral density of star-inserted heat flow, with the factor
converting the actual tensor-normalized eigenbasis to the exterior metric. -/
def twoFormStarHeatDensity (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (t : ℝ) (x : M) : ℝ :=
  ∑' i : Mode g, starDensityTerm g o t i x

private theorem densityTerm_continuous (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (t : ℝ) (i : Mode g) :
    Continuous (starDensityTerm g o t i) :=
  continuous_const.mul (contMDiff_metricExteriorInnerAt g
    (metricHodgeStarTwoForm g o (hodgeTwoFormEigenform g o i))
      (hodgeTwoFormEigenform g o i)).continuous

private theorem densityTerm_uniform_majorant (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) {t : ℝ} (ht : 0 < t) :
    ∃ u : Mode g → ℝ, Summable u ∧ ∀ i x, ‖starDensityTerm g o t i x‖ ≤ u i := by
  obtain ⟨C, _, hC⟩ := exists_uniform_twoFormHeat_evaluation_bound g o (t / 4) (by positivity)
  let rate : Mode g → ℝ := fun i =>
    (i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)
  refine ⟨fun i => (2 * C ^ 2) * Real.exp (-rate i * (t / 2)), ?_, ?_⟩
  · have hs := (summable_twoFormHeat_weights g o (half_pos ht)).mul_left (2 * C ^ 2)
    simpa only [rate, neg_mul, mul_neg, mul_comm] using hs
  · intro i x
    let α := hodgeTwoFormEigenform g o i
    let q := metricExteriorInnerAt g x (α x) (α x)
    let w := Real.exp (-rate i * (t / 4))
    have hbound := hC (twoFormCurvatureShiftedResolventEigenbasis g i) x
    rw [smoothTwoFormHeatSemigroup_eigenbasis] at hbound
    simp only [DifferentialForm.smul_apply, metricExteriorInnerAt_smul_left] at hbound
    rw [metricExteriorInnerAt_symm g x (α x), metricExteriorInnerAt_smul_left] at hbound
    have hb : ‖twoFormCurvatureShiftedResolventEigenbasis g i‖ = 1 :=
      (twoFormCurvatureShiftedResolventEigenbasis g).orthonormal.norm_eq_one i
    rw [hb, one_pow, mul_one] at hbound
    change w * (w * q) ≤ C ^ 2 at hbound
    have hw : Real.exp (-rate i * t) = Real.exp (-rate i * (t / 2)) * (w * w) := by
      simp only [w, ← Real.exp_add]
      congr 1
      ring
    have hstar := abs_metricExteriorInnerAt_hodgeStarTwoForm_le g o α x
    calc
      ‖starDensityTerm g o t i x‖ =
          2 * Real.exp (-rate i * t) *
            |metricExteriorInnerAt g x (metricHodgeStarTwoForm g o α x) (α x)| := by
        simp only [starDensityTerm, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        rfl
      _ ≤ 2 * Real.exp (-rate i * t) * q :=
        mul_le_mul_of_nonneg_left hstar (by positivity)
      _ = (2 * Real.exp (-rate i * (t / 2))) * (w * (w * q)) := by rw [hw]; ring
      _ ≤ (2 * Real.exp (-rate i * (t / 2))) * C ^ 2 :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = _ := by ring

/-- At every positive time the actual scalar spectral heat density is
continuous on the whole compact manifold. -/
theorem continuous_twoFormStarHeatDensity (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) {t : ℝ} (ht : 0 < t) :
    Continuous (twoFormStarHeatDensity g o t) := by
  obtain ⟨u, hu, hb⟩ := densityTerm_uniform_majorant g o ht
  exact continuous_tsum (densityTerm_continuous g o t) hu hb

/-- Positive-time spectral heat density is integrable against the actual
Riemannian volume measure. -/
theorem integrable_twoFormStarHeatDensity (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) {t : ℝ} (ht : 0 < t) :
    Integrable (twoFormStarHeatDensity g o t) (riemannianVolumeMeasure (I := I) (M := M) g) := by
  let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  simpa using (continuous_twoFormStarHeatDensity g o ht).continuousOn.integrableOn_compact
    isCompact_univ

private theorem densityTerm_integrable (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (t : ℝ) (i : Mode g) :
    Integrable (starDensityTerm g o t i) (riemannianVolumeMeasure (I := I) (M := M) g) :=
  (integrable_metricExteriorInnerAt g
    (metricHodgeStarTwoForm g o (hodgeTwoFormEigenform g o i))
      (hodgeTwoFormEigenform g o i)).const_mul _

private theorem integral_densityTerm (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) {t : ℝ} (ht : 0 < t) (i : Mode g) :
    (∫ x, starDensityTerm g o t i x ∂riemannianVolumeMeasure (I := I) (M := M) g) =
      ⟪metricHodgeStarTwoFormL2 g o
        (twoFormHeatSemigroup g o t (twoFormCurvatureShiftedResolventEigenbasis g i)),
        twoFormCurvatureShiftedResolventEigenbasis g i⟫_ℝ := by
  let α := hodgeTwoFormEigenform g o i
  let w := Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t)
  have hp := smoothFormToAlternatingL2_inner g (metricHodgeStarTwoForm g o α) α
  rw [← metricHodgeStarTwoFormL2_smoothForm, hodgeTwoFormEigenform_toL2] at hp
  norm_num only [Nat.factorial_two, Nat.cast_ofNat] at hp
  rw [twoFormHeatSemigroup_apply_basis g o ht.le, map_smul]
  rw [real_inner_smul_left
    (metricHodgeStarTwoFormL2 g o (twoFormCurvatureShiftedResolventEigenbasis g i))
    (twoFormCurvatureShiftedResolventEigenbasis g i) w, hp]
  change (∫ x, (2 * w) * metricExteriorInnerAt g x
    (metricHodgeStarTwoForm g o α x) (α x) ∂riemannianVolumeMeasure (I := I) (M := M) g) =
      w * (2 * metricFormL2Inner g (metricHodgeStarTwoForm g o α) α)
  rw [integral_const_mul]
  unfold metricFormL2Inner
  ring

/-- Integrating the actual scalar spectral heat density gives the signature
of the de Rham wedge pairing. This does not assume a diagonal kernel law or
identify de Rham cohomology with singular cohomology. -/
theorem integral_twoFormStarHeatDensity_eq_deRham_signature
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {t : ℝ} (ht : 0 < t) :
    (∫ x, twoFormStarHeatDensity g o t x ∂riemannianVolumeMeasure (I := I) (M := M) g) =
      (sigPos (LinearMap.BilinMap.toQuadraticMap (deRhamTwoFormPairing g o)) : ℝ) -
        (sigNeg (LinearMap.BilinMap.toQuadraticMap (deRhamTwoFormPairing g o)) : ℝ) := by
  let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hc := (summable_twoFormHeat_weights g o ht).countable_support
  have hsupport : Function.support (fun i : Mode g => Real.exp
      (-t * ((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)))) = Set.univ := by
    ext i
    simp only [Function.mem_support, Set.mem_univ]
    exact iff_true_intro (Real.exp_ne_zero _)
  rw [hsupport] at hc
  let : Countable (Mode g) := Set.countable_univ_iff.mp hc
  obtain ⟨u, hu, hb⟩ := densityTerm_uniform_majorant g o ht
  have hnorm : Summable (fun i : Mode g =>
      ∫ x, ‖starDensityTerm g o t i x‖ ∂riemannianVolumeMeasure (I := I) (M := M) g) := by
    apply (hu.mul_left ((riemannianVolumeMeasure (I := I) (M := M) g).real Set.univ)).of_norm_bounded
    intro i
    rw [Real.norm_of_nonneg (integral_nonneg fun x => norm_nonneg _)]
    calc
      _ ≤ ∫ _ : M, u i ∂riemannianVolumeMeasure (I := I) (M := M) g :=
        integral_mono (densityTerm_integrable g o t i).norm (integrable_const _) (hb i)
      _ = _ := by rw [integral_const, smul_eq_mul]
  calc
    _ = ∑' i : Mode g, ∫ x, starDensityTerm g o t i x ∂riemannianVolumeMeasure (I := I) (M := M) g :=
      (integral_tsum_of_summable_integral_norm (densityTerm_integrable g o t) hnorm).symm
    _ = ∑' i : Mode g, ⟪metricHodgeStarTwoFormL2 g o
        (twoFormHeatSemigroup g o t (twoFormCurvatureShiftedResolventEigenbasis g i)),
        twoFormCurvatureShiftedResolventEigenbasis g i⟫_ℝ :=
      tsum_congr (integral_densityTerm g o ht)
    _ = _ := tsum_twoFormStarHeat_diagonal_eq_deRham_signature g o ht

end IndexTheory.Analysis
