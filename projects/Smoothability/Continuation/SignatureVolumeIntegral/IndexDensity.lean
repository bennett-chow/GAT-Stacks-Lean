import Continuation.SignatureVolumeIntegral.Integrability
import Continuation.SignaturePontryaginCoordinates.NativeIndex
import Smoothability.Topology.TangentChiralIndexParity

/-! The native complex chiral index and the original-volume signature density integral. -/
noncomputable section
open IndexTheory IndexTheory.CurvatureCoordinates4 IndexTheory.MetricCurvature4
open DifferentialGeometry.Integral.Measure MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.Frobenius
namespace Smoothability.SpinSpinCCompatibility
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M] [CompactSpace M] [Nonempty M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual complex chiral index is minus one eighth of the integral of the
intrinsic signature curvature density for the unchanged original metric measure.
Identifying that integral with the original intersection-form signature is a
separate obligation. No basis choice is supplied by the caller. -/
theorem positiveSpinorH1Dirac_index_eq_integral_metricSignatureDensity4
    (s : TangentSpinLift 𝓘(ℝ, Euclidean4) M) :
    (s.positiveSpinorH1Dirac.toLinearMap.index : ℝ) = -(1 / 8 : ℝ) *
      ∫ x, metricSignatureDensity4 s.metric s.manifoldOrientation x
        ∂riemannianVolumeMeasure 𝓘(ℝ, Euclidean4) M s.metric := by
  classical
  choose b hON hpos using fun x : M =>
    exists_pos_metricOrthonormalBasis s.metric s.manifoldOrientation x (by norm_num)
  have hW : (fun x => ‖selfDualWeylBlock (coefficients s.metric x (b x))‖ ^ 2 -
      ‖antiSelfDualWeylBlock (coefficients s.metric x (b x))‖ ^ 2) =
      (fun x => (12 * Real.pi ^ 2) * metricSignatureDensity4 s.metric s.manifoldOrientation x) := by
    funext x
    rw [metricSignatureDensity4_eq_weyl_norm s.metric s.manifoldOrientation x
      (b x) (hON x) (hpos x)]
    field_simp
  rw [positiveSpinorH1Dirac_index_eq_integral_weyl_norm s b hON hpos, hW, integral_const_mul]
  field_simp
  ring

/-- Quaternionic parity of the actual chiral operator makes the original-volume
curvature-density integral an integer multiple of sixteen. This is an integral
statement; the comparison with the original topological signature remains separate. -/
theorem exists_integral_metricSignatureDensity4_eq_sixteen_mul
    (s : TangentSpinLift 𝓘(ℝ, Euclidean4) M) :
    ∃ k : ℤ, (∫ x, metricSignatureDensity4 s.metric s.manifoldOrientation x
      ∂riemannianVolumeMeasure 𝓘(ℝ, Euclidean4) M s.metric) = 16 * (k : ℝ) := by
  obtain ⟨j, hj⟩ := s.even_index_positiveSpinorH1Dirac
  refine ⟨-j, ?_⟩
  have hindex := positiveSpinorH1Dirac_index_eq_integral_metricSignatureDensity4 s
  have hcast : (s.positiveSpinorH1Dirac.toLinearMap.index : ℝ) = (j : ℝ) + (j : ℝ) := by
    exact_mod_cast hj
  rw [Int.cast_neg]
  linarith

end Smoothability.SpinSpinCCompatibility
