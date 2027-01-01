import RicciFlow.CheegerNaber2015.FourManifold.RadialEikonal.Parameters
import RicciFlow.CheegerNaber2015.FourManifold.RadialRegularity.IntrinsicEquation

/-! Transporting the fourth-moment equation onto the smooth coefficient manifold. -/
noncomputable section
open Manifold Metric Set MeasureTheory Function Filter
open scoped ContDiff Manifold Topology ENNReal
namespace DifferentialGeometry.HarmonicRadius
open Integral.Measure Integral.L2 DifferentialGeometry.Geometry
  Geometry.Operator Geometry.Connection
variable {n : ℕ} {s r : ℝ}
local notation "E" => Coordinates n
variable {G : C(coordinateBall n r, MetricCoefficients n)} {hsr : s ≤ r}
    {g : SmoothRiemannianMetric (𝓡 n) (coordinateBall n s)}
private local instance : MeasurableSpace (coordinateBall n s) := borel _
private local instance : BorelSpace (coordinateBall n s) := ⟨rfl⟩

/-- Weighted coordinate tests give the corresponding signed intrinsic distributional
identity for all compact smooth tests on the actual open coefficient manifold. -/
theorem IsCoefficientMetric.intrinsic_weighted_laplacian [Nontrivial E]
    (hg : IsCoefficientMetric G hsr g) (p : coordinateBall n s)
    (hΓ : ∀ x ∈ ball 0 s, ∀ k : ModelIndex n,
      ∑ i, ∑ j, limitInverseEntry G i j x * limitConnection G i j k x = 0)
    {F W : E → ℝ} (hF : ContinuousOn F (ball 0 s)) (hW : ContinuousOn W (ball 0 s))
    (hE : ∀ u : E → ℝ, ContDiff ℝ ∞ u → support u ⊆ closedBall 0 s →
      (∫ z in closedBall 0 s, limitVolumeDensity G z * (F z * u z)) +
      (∫ z in closedBall 0 s, limitVolumeDensity G z * (W z * limitTestLaplacian G u z))/2 = 0)
    (P : compactlySupportedSmoothFunctions (𝓡 n) (coordinateBall n s)) :
    (∫ z, F z * P.val z ∂riemannianVolumeMeasure (𝓡 n) _ g) +
      (∫ z, W z * laplacian (LeviCivita g) g P.val z ∂riemannianVolumeMeasure (𝓡 n) _ g)/2 = 0 := by
  let U := coordinateBall n s
  let f : U → ℝ := P.val
  have hf : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f := P.val.contMDiff
  have hfc : HasCompactSupport f := P.property
  have hCD := parameterScalar_contDiff_of_compact hf hfc
  let L := laplacian (LeviCivita g) g f
  have hLc := (contMDiff_laplacian_leviCivita g hf).continuous
  have hLs : HasCompactSupport L := by
    apply HasCompactSupport.of_support_subset_isCompact hfc
    intro x hx
    by_contra hn
    have he := laplacian_congr_of_eventuallyEq (LeviCivita g) g (hf x) contMDiffAt_const
      (notMem_tsupport_iff_eventuallyEq.mp hn)
    exact hx (he.trans (laplacian_const ..))
  have hF' : Continuous (fun z : U => F (z : E)) := continuousOn_iff_continuous_domRestrict.mp hF
  have hW' : Continuous (fun z : U => W (z : E)) := continuousOn_iff_continuous_domRestrict.mp hW
  have hmeasure : ball (0 : E) s =ᵐ[volume] closedBall 0 s :=
    ae_eq_of_subset_of_measure_ge ball_subset_closedBall
      (Measure.addHaar_closedBall_eq_addHaar_ball volume 0 s).le
      isOpen_ball.measurableSet.nullMeasurableSet measure_closedBall_lt_top.ne
  have H := hE (parameterScalar f) hCD.1
    (((subset_tsupport _).trans hCD.2).trans ball_subset_closedBall)
  rw [← Measure.restrict_congr_set hmeasure] at H
  have h₁ : (∫ z, F (z : E) * f z ∂riemannianVolumeMeasure (𝓡 n) _ g) =
      ∫ z in ball 0 s, limitVolumeDensity G z * (F z * parameterScalar f z) := by
    rw [hg.integral_volume_eq p (F := fun z : U => F z * f z) (hF'.mul hf.continuous) hfc.mul_left]
    apply setIntegral_congr_fun isOpen_ball.measurableSet
    intro x hx
    let z : U := ⟨x,hx⟩
    change _ * parameterScalar _ (z : E) = _ * (F (z : E) * parameterScalar f (z : E))
    rw [parameterScalar_apply,parameterScalar_apply]
  have h₂ : (∫ z, W (z : E) * L z ∂riemannianVolumeMeasure (𝓡 n) _ g) =
      ∫ z in ball 0 s, limitVolumeDensity G z *
        (W z * limitTestLaplacian G (parameterScalar f) z) := by
    rw [hg.integral_volume_eq p (F := fun z : U => W z * L z) (hW'.mul hLc) hLs.mul_left]
    apply setIntegral_congr_fun isOpen_ball.measurableSet
    intro x hx
    let z : U := ⟨x,hx⟩
    change _ * parameterScalar _ (z : E) = _ * (W (z : E) * _)
    rw [parameterScalar_apply,show L z = _ from hg.laplacian_eq_limitTestLaplacian hΓ z hf]
  change (∫ z : U, F z * f z ∂_) + (∫ z : U, W z * L z ∂_)/2 = 0
  rwa [h₁,h₂]

end DifferentialGeometry.HarmonicRadius
