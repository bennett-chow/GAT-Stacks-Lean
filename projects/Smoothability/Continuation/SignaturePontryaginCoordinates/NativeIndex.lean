import Continuation.SignaturePontryaginCoordinates.NativeDensity

/-! The original complex chiral index as the integral of the original Weyl-block coefficient. -/

noncomputable section
open IndexTheory IndexTheory.CurvatureCoordinates4 IndexTheory.MetricCurvature4
open DifferentialGeometry.Integral.Measure MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.Frobenius
namespace Smoothability.SpinSpinCCompatibility
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M] [CompactSpace M]
  (s : TangentSpinLift 𝓘(ℝ, Euclidean4) M)

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The Weyl-block difference is integrable for every choice of positive orthonormal bases.
No regularity of that basis choice is assumed. -/
theorem integrable_weyl_norm_difference
    (b : (x : M) → Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hON : ∀ x i j, s.metric.inner x (b x i) (b x j) = if i = j then 1 else 0)
    (hpos : ∀ x, (b x).orientation = s.manifoldOrientation.orientation x) :
    Integrable (fun x => ‖selfDualWeylBlock (coefficients s.metric x (b x))‖ ^ 2 -
      ‖antiSelfDualWeylBlock (coefficients s.metric x (b x))‖ ^ 2)
      (riemannianVolumeMeasure 𝓘(ℝ, Euclidean4) M s.metric) := by
  have hi := (integrable_topFormDensity_of_compactSpace s.metric s.manifoldOrientation
    s.pontryaginDifferentialForm).const_mul (4 * Real.pi ^ 2)
  refine hi.congr ?_
  filter_upwards [] with x
  rw [s.topFormDensity_pontryaginDifferentialForm_eq_weyl_norm x (b x) (hON x) (hpos x)]
  field_simp

/-- The actual native complex chiral index is minus the Weyl-block difference integral
divided by `96π²`, with the original metric measure and the native orientation. -/
theorem positiveSpinorH1Dirac_index_eq_integral_weyl_norm [Nonempty M]
    (b : (x : M) → Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hON : ∀ x i j, s.metric.inner x (b x i) (b x j) = if i = j then 1 else 0)
    (hpos : ∀ x, (b x).orientation = s.manifoldOrientation.orientation x) :
    (s.positiveSpinorH1Dirac.toLinearMap.index : ℝ) =
      -(1 / (96 * Real.pi ^ 2)) *
        ∫ x, (‖selfDualWeylBlock (coefficients s.metric x (b x))‖ ^ 2 -
          ‖antiSelfDualWeylBlock (coefficients s.metric x (b x))‖ ^ 2)
          ∂riemannianVolumeMeasure 𝓘(ℝ, Euclidean4) M s.metric := by
  rw [positiveSpinorH1Dirac_index_eq_originalIntegral_pontryagin s, integralTopForm]
  simp_rw [s.topFormDensity_pontryaginDifferentialForm_eq_weyl_norm _ (b _) (hON _) (hpos _)]
  rw [integral_div]
  ring

end Smoothability.SpinSpinCCompatibility
