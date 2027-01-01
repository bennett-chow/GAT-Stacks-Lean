import Continuation.SignaturePontryaginCoordinates.VolumeCoefficient
import Continuation.SignatureVolumeIntegral.Integrability
import Continuation.DiracOriginalIntegral.NativeIndex

/-! The original first Pontryagin form integrates to three times the signature curvature density. -/
noncomputable section
open DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Matrix.Norms.Frobenius

namespace IndexTheory
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The coefficient of the original curvature-trace Pontryagin form in oriented volume. -/
theorem pontryaginFormAt_eq_smul_metricVolumeFormAt
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (x : M) :
    pontryaginFormAt g x = (3 * metricSignatureDensity4 g o x) • metricVolumeFormAt g o x := by
  obtain ⟨b, hb, hp⟩ := exists_pos_metricOrthonormalBasis g o x (by norm_num)
  rw [pontryaginFormAt_eq_weyl_norm_smul_volume g o x b hb hp,
    metricSignatureDensity4_eq_weyl_norm g o x b hb hp]
  congr 1
  field_simp
  ring

/-- The smooth top form with pointwise value the original Pontryagin form of the metric. -/
def pontryaginForm (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) : DifferentialForm 𝓘(ℝ, Euclidean4) M 4 :=
  ⟨pontryaginFormAt g, by
    have he : pontryaginFormAt g = fun x => (3 * metricSignatureDensity4 g o x) •
        (metricVolumeForm g o x) := by
      funext x
      exact pontryaginFormAt_eq_smul_metricVolumeFormAt g o x
    rw [he]
    exact (contMDiff_const.mul (metricSignatureDensity4_contMDiff g o)).smul_section
      (metricVolumeForm g o).contMDiff⟩

@[simp] theorem pontryaginForm_apply (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (x : M) :
    pontryaginForm g o x = pontryaginFormAt g x := rfl

/-- The general metric construction is exactly the native spin lift's Pontryagin form. -/
theorem pontryaginForm_spinLift (s : Smoothability.TangentSpinLift 𝓘(ℝ, Euclidean4) M) :
    pontryaginForm s.metric s.manifoldOrientation = s.pontryaginDifferentialForm :=
  ContMDiffSection.ext fun _ => rfl

theorem integralTopForm_pontryaginForm [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) :
    integralTopForm g o (pontryaginForm g o) =
      3 * ∫ x, metricSignatureDensity4 g o x ∂riemannianVolumeMeasure 𝓘(ℝ, Euclidean4) M g := by
  have he := topFormDensity_unique g o (pontryaginForm g o)
    (fun x => 3 * metricSignatureDensity4 g o x) (pontryaginFormAt_eq_smul_metricVolumeFormAt g o)
  unfold integralTopForm
  rw [he, integral_const_mul]

end IndexTheory
