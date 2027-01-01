import Continuation.SignatureScalarHessian.ScalarHessian

/-! Locality of the original scalar Hessian, including its nondifferentiable branch. -/
noncomputable section

open Bundle Manifold Set FiberBundle
open scoped Manifold Topology ContDiff


namespace DifferentialGeometry
namespace Geometry
namespace Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure

theorem abstractHessian_congr_of_eventuallyEq
    (g : SmoothRiemannianMetric I M) {f h : M → ℝ} {x : M}
    (heq : f =ᶠ[𝓝 x] h) :
    abstractHessian g f x = abstractHessian g h x := by
  have hdeq : ∀ᶠ y in 𝓝 x, mvfderiv I f y = mvfderiv I h y := by
    filter_upwards [heq.eventuallyEq_nhds] with y hy
    unfold mvfderiv
    rw [hy.mfderiv_eq, hy.eq_of_nhds]
    rfl
  have htotal : (fun y => (⟨y, mvfderiv I f y⟩ : TotalSpace (E →L[ℝ] ℝ)
      (fun y => TangentSpace I y →L[ℝ] ℝ))) =ᶠ[𝓝 x]
      (fun y => (⟨y, mvfderiv I h y⟩ : TotalSpace (E →L[ℝ] ℝ)
        (fun y => TangentSpace I y →L[ℝ] ℝ))) := by
    filter_upwards [hdeq] with y hy
    rw [hy]
  by_cases hdf : MDiffAtCotangent (mvfderiv I f) x
  · have hdh : MDiffAtCotangent (mvfderiv I h) x :=
      hdf.congr_of_eventuallyEq htotal.symm
    exact (cotangentCov (LeviCivita g)).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      hdf hdh Filter.univ_mem hdeq
  · have hdh : ¬MDiffAtCotangent (mvfderiv I h) x :=
      fun hh => hdf (hh.congr_of_eventuallyEq htotal)
    change cotangentCovAt (LeviCivita g) (mvfderiv I f) x =
      cotangentCovAt (LeviCivita g) (mvfderiv I h) x
    rw [cotangentCovAt_of_not_diff _ hdf, cotangentCovAt_of_not_diff _ hdh]

end Connection
end Geometry
end DifferentialGeometry
