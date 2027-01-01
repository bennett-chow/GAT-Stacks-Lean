import RicciFlow.VolumeDichotomy.GaussianAdjoint
import DifferentialGeometry.Analysis.Calculus.Cutoff.Compact
import DifferentialGeometry.Geometry.Operator.CutoffSupport

/-! # Testing the calibration operator on a noncompact smooth weight -/
noncomputable section
open Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff Topology

namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The compact test suffices for Green's identity when the smooth weight has unrestricted
support: multiply the weight by a bump equal to one near the closed support of the test. -/
theorem integral_calibrationOperator_mul_eq_of_test_compact
    (g : SmoothRiemannianMetric I M) (f u w : C^∞⟮I, M; ℝ⟯)
    (hw : HasCompactSupport (w : M → ℝ)) :
    (∫ x, calibrationOperator g f u x * w x ∂riemannianVolumeMeasure I M g) =
      ∫ x, u x * calibrationAdjoint g f w x ∂riemannianVolumeMeasure I M g := by
  obtain ⟨χ, hχ, hcompact, hone, _, _⟩ := DifferentialGeometry.Analysis.exists_mfd_bump
    (I := I) hw isOpen_univ (subset_univ _)
  let v : C^∞⟮I, M; ℝ⟯ := ⟨fun x => χ x * u x, hχ.mul u.contMDiff⟩
  have hlocal (x : M) (hx : x ∈ tsupport (w : M → ℝ)) : (v : M → ℝ) =ᶠ[𝓝 x] u := by
    filter_upwards [hone.filter_mono (nhds_le_nhdsSet hx)] with y hy
    change χ y = 1 at hy
    simp [v, hy]
  have hi := integral_calibrationOperator_mul_eq g f v w hcompact.mul_right
  calc
    _ = ∫ x, calibrationOperator g f v x * w x ∂riemannianVolumeMeasure I M g := by
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ tsupport (w : M → ℝ)
      · have he := hlocal x hx
        have hl := laplacian_congr_of_eventuallyEq (LeviCivita g) g (v.contMDiff x)
          (u.contMDiff x) he
        have hg : gradientFun g v x = gradientFun g u x := by
          apply SmoothRiemannianMetric.eq_of_inner_eq_gen g
          intro z
          simp only [inner_gradientFun, mvfderiv]
          rw [he.mfderiv_eq, he.eq_of_nhds]
          rfl
        rw [calibrationOperator_eq_intrinsic, calibrationOperator_eq_intrinsic, hl, hg,
          he.eq_of_nhds]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    _ = _ := hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ tsupport (w : M → ℝ)
      · rw [(hlocal x hx).eq_of_nhds]
      · have hz : (w : M → ℝ) =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp hx
        obtain ⟨hl, hg⟩ := laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita g) g hz
        have hl' : ΔG g w x = 0 := (laplacian_levi_eq g w.contMDiff x).symm.trans hl
        rw [Connection.gradient_eq_gradFun] at hg
        have hzero : calibrationAdjoint g f w x = 0 := by
          unfold calibrationAdjoint
          rw [hl', hg, show w x = 0 from hz.eq_of_nhds]
          simp
        rw [hzero, mul_zero, mul_zero]

end RicciFlow.VolumeDichotomy
