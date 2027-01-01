import Continuation.DiracSecondCoordinate.Donor.ModelBundleTest
import Continuation.SpinCCompatibility.Donor.DiracInverseChart

/-! The original local derivative of the actual zero-extended chart test.
Fixed donor 1e3d52b, SpinorWeakChartTranspose4:76–95. Selected for receiving verification. -/
noncomputable section
namespace IndexTheory.Index.Spin4.WeakChartTranspose4
open Bundle Filter Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [T2Space M] in
theorem mvfderiv_modelTestPullback (a : M) {ψ : E → F}
    (hψ : ContDiff ℝ ∞ ψ) {x : M} (hx : x ∈ (extChartAt I a).source)
    (X : TangentSpace I x) :
    mvfderiv I (modelTestPullback (I := I) a ψ) x X =
      fderiv ℝ ψ (extChartAt I a x) (mfderiv I 𝓘(ℝ,E) (extChartAt I a) x X) := by
  have he : modelTestPullback (I := I) a ψ =ᶠ[𝓝 x] ψ ∘ extChartAt I a := by
    filter_upwards [(chartAt H a).open_source.mem_nhds
      (by simpa only [extChartAt_source] using hx)] with y hy
    exact modelTestPullback_apply a ψ (by simpa only [extChartAt_source] using hy)
  have hm : mvfderiv I (modelTestPullback (I := I) a ψ) x =
      mvfderiv I (ψ ∘ extChartAt I a) x := by
    unfold mvfderiv
    rw [he.mfderiv_eq, he.self_of_nhds]
    rfl
  have hf := ((contMDiffOn_extChartAt (I := I) (n := ∞) (x := a)).contMDiffAt
    ((chartAt H a).open_source.mem_nhds
      (by simpa only [extChartAt_source] using hx))).mdifferentiableAt (by simp)
  have hg := hψ.contMDiff.mdifferentiable (by simp) (extChartAt I a x)
  rw [hm, mvfderiv_comp_apply x hg hf X, mvfderiv_model_apply_eq_fderiv]
  rfl

end IndexTheory.Index.Spin4.WeakChartTranspose4
