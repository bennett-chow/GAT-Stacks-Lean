import Continuation.SignatureRoughLaplacian.CoordinateFrame
import Continuation.SignatureRoughLaplacian.FlatEquiv
/-! Original coordinate and metric-trace producers, retained on native bundles. -/
noncomputable section
open Bundle Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology BigOperators
namespace DifferentialGeometry.Tensor.Coordinates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

open DifferentialGeometry.Geometry.Operator

noncomputable def metricFlatContinuousEquiv
    (g : SmoothRiemannianMetric I M) (x₀ : M) :
    E ≃L[Real] (E →L[Real] Real) :=
  let e := (trivializationAt E (TangentSpace I) x₀).continuousLinearEquivAt Real x₀
    (FiberBundle.mem_baseSet_trivializationAt' x₀)
  ((e.symm.toLinearEquiv.trans (metricFlatEquiv (I := I) g x₀)).trans
      e.symm.toLinearEquiv.dualMap |>.trans
    (LinearMap.toContinuousLinearMap :
      (E →ₗ[Real] Real) ≃ₗ[Real] (E →L[Real] Real))).toContinuousLinearEquiv

theorem metricFlatContinuousEquiv_apply
    (g : SmoothRiemannianMetric I M) (x₀ : M) (v w : E) :
    ((metricFlatContinuousEquiv (I := I) g x₀) v) w =
      g.inner x₀
        ((trivializationAt E (TangentSpace I) x₀).symmL Real x₀ v)
        ((trivializationAt E (TangentSpace I) x₀).symmL Real x₀ w) := by
  have hx : x₀ ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by
    simp
  let e := (trivializationAt E (TangentSpace I) x₀).continuousLinearEquivAt Real x₀ hx
  change ((metricFlatEquiv (I := I) g x₀) (e.symm v)) (e.symm w) = _
  rw [metricFlatEquiv_apply]
  rw [Trivialization.symm_continuousLinearEquivAt_eq _ hx]

noncomputable def metricFlatModelInChart
    (g : SmoothRiemannianMetric I M) (x₀ : M) (y : E) :
    E →L[Real] E →L[Real] Real :=
  (trivializationAt (E →L[Real] E →L[Real] Real)
      (fun p : M => TangentSpace I p →L[Real] TangentSpace I p →L[Real] Real) x₀
      ⟨(extChartAt I x₀).symm y, g.inner ((extChartAt I x₀).symm y)⟩).2

theorem metricFlatModelInChart_center_eq
    (g : SmoothRiemannianMetric I M) (x₀ : M) :
    metricFlatModelInChart (I := I) g x₀ (extChartAt I x₀ x₀) =
      (metricFlatContinuousEquiv (I := I) g x₀ :
        E →L[Real] (E →L[Real] Real)) := by
  have hcenter :
      (extChartAt I x₀).symm (extChartAt I x₀ x₀) = x₀ :=
    (extChartAt I x₀).left_inv (mem_extChartAt_source (I := I) x₀)
  ext v w
  simp only [metricFlatModelInChart]
  rw [hom_trivializationAt_apply]
  rw [hcenter]
  change
    (ContinuousLinearMap.inCoordinates E (TangentSpace I) (E →L[Real] Real)
        (fun p : M => TangentSpace I p →L[Real] Real) x₀ x₀ x₀ x₀
        (g.inner x₀) v) w =
      ((metricFlatContinuousEquiv (I := I) g x₀) v) w
  have hxT :
      x₀ ∈ (trivializationAt E (TangentSpace I : M -> Type _) x₀).baseSet := by
    simp
  have hxDual :
      x₀ ∈ (trivializationAt (E →L[Real] Real)
          (fun p : M => TangentSpace I p →L[Real] Real) x₀).baseSet := by
    rw [hom_trivializationAt_baseSet]
    exact ⟨hxT, by simp⟩
  rw [ContinuousLinearMap.inCoordinates_eq hxT hxDual]
  rw [metricFlatContinuousEquiv_apply]
  simp only [hom_trivializationAt, Trivialization.continuousLinearMap_apply,
    ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe,
    Trivialization.continuousLinearEquivAt_apply,
    Trivialization.continuousLinearEquivAt_symm_apply, Function.comp_apply]
  have hxR : x₀ ∈ (trivializationAt Real (fun _ : M => Real) x₀).baseSet := by
    simp
  rw [Trivialization.continuousLinearMapAt_apply]
  rw [(trivializationAt Real (fun _ : M => Real) x₀).coe_linearMapAt_of_mem
    (R := Real) hxR]
  simp only [Trivialization.symmL_apply _ hxT,
    Trivial.fiberBundle_trivializationAt']
  rfl

theorem coordBasis_model
    (x₀ : M) {x : M} (hx : x ∈ coordinateFrameSet (I := I) x₀)
    (i : CoordinateIdx (𝕜 := Real) E) :
    coordinateFrameAtBasis (I := I) x₀ hx i =
      (trivializationAt E (TangentSpace I : M -> Type _) x₀).symmL Real x
        ((Module.finBasis Real E) i) := by
  rw [coordinateFrameAt_basis_apply]
  exact (TauCeti.Manifold.symmL_basis_eq_localFrame (Module.finBasis Real E) hx i).symm

noncomputable def inverseMetricFlatModelInChartComponent
    (g : SmoothRiemannianMetric I M) (x₀ : M)
    (k l : CoordinateIdx (𝕜 := Real) E) (y : E) : Real :=
  (Module.finBasis Real E).coord k
    ((ContinuousLinearMap.inverse
        (metricFlatModelInChart (I := I) g x₀ y))
      (LinearMap.toContinuousLinearMap ((Module.finBasis Real E).coord l)))


end DifferentialGeometry.Tensor.Coordinates
