import RicciFlow.CheegerNaber2015.FourManifold.RadialCharts.MarkedLimit

/-! The distance squared itself has distributional Laplacian eight in the limit chart. -/
noncomputable section
open Set Filter Manifold Metric MeasureTheory Function
open scoped Topology ContDiff Manifold ENNReal
namespace DifferentialGeometry.HarmonicRadius
open Tensor.Coordinates
variable {n : ℕ} {r : ℝ}
local notation "E" => Coordinates n

theorem continuousOn_limitVolumeDensity (G : C(coordinateBall n r, MetricCoefficients n)) :
    ContinuousOn (limitVolumeDensity G) (ball 0 r) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply (continuous_coefficientJacobian.comp G.continuous).congr
  intro z
  exact (parameterScalar_apply (fun w => coefficientJacobian (G w)) z).symm

theorem continuousOn_limitTestLaplacian {G : C(coordinateBall n r, MetricCoefficients n)}
    (hA : ∀ i j, ContinuousOn (limitInverseEntry G i j) (ball 0 r))
    {u : E → ℝ} (hu : ContDiff ℝ ∞ u) : ContinuousOn (limitTestLaplacian G u) (ball 0 r) :=
  continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
    (hA i j).mul (contDiffOn_partialDeriv isOpen_ball
      (contDiffOn_partialDeriv isOpen_ball hu.contDiffOn j) i).continuousOn

/-- Two distinct cutoff radii eliminate the additive constant from the squared-distance tent
and recover the distributional equation for the actual distance squared. -/
theorem radial_poisson_identity_of_two_tents
    {G : C(coordinateBall n r, MetricCoefficients n)} {d u : E → ℝ} {K : Set E}
    (hK : IsCompact K) (hKr : K ⊆ ball 0 r) (hd : ContinuousOn d K)
    (hA : ∀ i j, ContinuousOn (limitInverseEntry G i j) (ball 0 r))
    (hu : ContDiff ℝ ∞ u) {R S c : ℝ} (hRS : R ^ 2 ≠ S ^ 2)
    (hR : c * (∫ z in K, limitVolumeDensity G z * u z) + (∫ z in K,
      limitVolumeDensity G z * ((R ^ 2 - d z ^ 2) * limitTestLaplacian G u z)) = 0)
    (hS : c * (∫ z in K, limitVolumeDensity G z * u z) + (∫ z in K,
      limitVolumeDensity G z * ((S ^ 2 - d z ^ 2) * limitTestLaplacian G u z)) = 0) :
    (∫ z in K, limitVolumeDensity G z * (d z ^ 2 * limitTestLaplacian G u z)) =
      c * (∫ z in K, limitVolumeDensity G z * u z) := by
  let F z := limitVolumeDensity G z * limitTestLaplacian G u z
  let D z := limitVolumeDensity G z * (d z ^ 2 * limitTestLaplacian G u z)
  have hJ := (continuousOn_limitVolumeDensity G).mono hKr
  have hL := (continuousOn_limitTestLaplacian hA hu).mono hKr
  have hF : IntegrableOn F K := (hJ.mul hL).integrableOn_compact hK
  have hD : IntegrableOn D K := (hJ.mul ((hd.pow 2).mul hL)).integrableOn_compact hK
  have hlin (a : ℝ) : (∫ z in K, limitVolumeDensity G z *
      ((a ^ 2 - d z ^ 2) * limitTestLaplacian G u z)) =
      a ^ 2 * (∫ z in K, F z) - ∫ z in K, D z := by
    rw [← integral_const_mul, ← integral_sub (hF.const_mul (a ^ 2)) hD]
    apply setIntegral_congr_fun hK.measurableSet
    intro z _
    dsimp only [F,D]
    ring
  rw [hlin] at hR hS
  have hn : (R ^ 2 - S ^ 2) * (∫ z in K, F z) = 0 := by linear_combination hR - hS
  have hz := (mul_eq_zero.mp hn).resolve_left (sub_ne_zero.mpr hRS)
  rw [hz,mul_zero,zero_sub] at hR
  change (∫ z in K, D z) = _
  linarith

end DifferentialGeometry.HarmonicRadius
