import DifferentialGeometry.Geometry.Thurston.Models.HomogeneousCompleteness
import DifferentialGeometry.Topology.Manifold.InverseFunction
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Analytic continuation of the metric identity in five Thurston models -/
set_option autoImplicit false
noncomputable section
open DifferentialGeometry Filter GC.Geometry Set
open scoped Topology Manifold ContDiff
namespace RicciFlowStacksProject.ModelContinuation
local notation "E" => ModelCoordinates

/-- The coordinate coframes are analytic in both the base point and the
tangent vector, for each of the five global coordinate models. -/
theorem coframe_analytic (k : CoordinateModel) {p v : E → E} {a : E}
    (hp : AnalyticAt ℝ p a) (hv : AnalyticAt ℝ v a) (i : Fin 3) :
    AnalyticAt ℝ (fun x => coordinateCoframe k (p x) (v x) i) a := by
  have P (j : Fin 3) : AnalyticAt ℝ (fun x => p x j) a :=
    ((EuclideanSpace.proj j : E →L[ℝ] ℝ).analyticAt _).comp hp
  have V (j : Fin 3) : AnalyticAt ℝ (fun x => v x j) a :=
    ((EuclideanSpace.proj j : E →L[ℝ] ℝ).analyticAt _).comp hv
  cases k <;> fin_cases i <;> dsimp [coordinateCoframe] <;> first
    | exact V _
    | exact ((P _).neg.rexp.mul (V _))
    | exact ((P _).rexp.mul (V _))
    | exact (V _).add ((P _).neg.rexp.mul (V _))
    | exact (V _).sub ((P _).mul (V _))

/-- Evaluate the actual model metric on any two analytic vector fields along
an analytic map. -/
theorem coordinate_metric_analytic (k : CoordinateModel) {f v w : E → E} {a : E}
    (hf : AnalyticAt ℝ f a) (hv : AnalyticAt ℝ v a) (hw : AnalyticAt ℝ w a) :
    AnalyticAt ℝ (fun x => (coordinateModelMetric k).inner (f x) (v x) (w x)) a := by
  simp only [coordinateModelMetric_inner, coordinateInner]
  exact Finset.analyticAt_fun_sum _ (fun i _ => (coframe_analytic k hf hv i).mul
    (coframe_analytic k hf hw i))

/-- The original and pulled-back metric coefficients are real analytic. An
isometry identity on a neighborhood of a single point therefore holds on the
entire connected coordinate domain. -/
theorem metric_identity_extends (k : CoordinateModel) {f : E → E} {U : Set E}
    (analytic : AnalyticOnNhd ℝ f U) (connected : IsPreconnected U) {a : E} (ha : a ∈ U)
    (initial : ∀ᶠ x in 𝓝 a, ∀ v w : E, (coordinateModelMetric k).inner (f x)
      (fderiv ℝ f x v) (fderiv ℝ f x w) = (coordinateModelMetric k).inner x v w) :
    ∀ x ∈ U, ∀ v w : E, (coordinateModelMetric k).inner (f x)
      (fderiv ℝ f x v) (fderiv ℝ f x w) = (coordinateModelMetric k).inner x v w := by
  intro x hx v w
  have deriv (y : E) (hy : y ∈ U) (z : E) : AnalyticAt ℝ (fun t => fderiv ℝ f t z) y :=
    ((ContinuousLinearMap.apply ℝ E z).analyticAt _).comp (analytic y hy).fderiv
  have left := fun y hy => coordinate_metric_analytic k (analytic y hy) (deriv y hy v)
    (deriv y hy w)
  have right : AnalyticOnNhd ℝ (fun t : E => (coordinateModelMetric k).inner t v w) U :=
    fun _ _ => coordinate_metric_analytic k analyticAt_id analyticAt_const analyticAt_const
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq left right connected ha
    (initial.mono fun _ ht => ht v w) hx

/-- Positivity now makes the extended derivative injective, and the equal
dimensions make it invertible. Thus the analytic continuation is still a local
diffeomorphism preserving the whole model metric. -/
theorem continued_local_isometry (k : CoordinateModel) {f : E → E} {U : Set E}
    (openU : IsOpen U) (analytic : AnalyticOnNhd ℝ f U) (connected : IsPreconnected U)
    {a : E} (ha : a ∈ U) (initial : ∀ᶠ x in 𝓝 a, ∀ v w : E,
      (coordinateModelMetric k).inner (f x) (fderiv ℝ f x v) (fderiv ℝ f x w) =
        (coordinateModelMetric k).inner x v w) :
    ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x ∧
      ∀ v w : E, (coordinateModelMetric k).inner (f x) (fderiv ℝ f x v) (fderiv ℝ f x w) =
        (coordinateModelMetric k).inner x v w := by
  have metric := metric_identity_extends k analytic connected ha initial
  have invert (y : E) (hy : y ∈ U) : (fderiv ℝ f y).IsInvertible := by
    have inj : Function.Injective (fderiv ℝ f y) := by
      apply (LinearMap.ker_eq_bot.mp ?_ : Function.Injective (fderiv ℝ f y).toLinearMap)
      rw [LinearMap.ker_eq_bot']
      intro v hv
      by_contra ne
      have eq := metric y hy v v
      change fderiv ℝ f y v = 0 at hv
      rw [hv, coordinateModelMetric_inner, coordinateModelMetric_inner] at eq
      have zero : coordinateInner k (f y) 0 0 = 0 := by
        simp [coordinateInner, coordinateCoframe_zero]
      rw [zero] at eq
      exact (ne_of_gt (coordinateInner_pos k y v ne)) eq.symm
    exact ⟨ContinuousLinearEquiv.ofBijective (fderiv ℝ f y)
      (LinearMap.ker_eq_bot.mpr inj) (LinearMap.range_eq_top.mpr
        ((LinearMap.injective_iff_surjective (f := (fderiv ℝ f y).toLinearMap)).mp inj)), rfl⟩
  intro x hx
  refine ⟨?_, metric x hx⟩
  apply DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
    openU hx
  · intro y hy
    exact (analytic y hy).contDiffAt.contMDiffAt.contMDiffWithinAt
  · simpa only [mfderiv_eq_fderiv, ContinuousLinearMap.isInvertible_equiv_comp,
      ContinuousLinearMap.isInvertible_comp_equiv] using invert x hx

end RicciFlowStacksProject.ModelContinuation
end

#print axioms RicciFlowStacksProject.ModelContinuation.coframe_analytic
#print axioms RicciFlowStacksProject.ModelContinuation.coordinate_metric_analytic
#print axioms RicciFlowStacksProject.ModelContinuation.metric_identity_extends
#print axioms RicciFlowStacksProject.ModelContinuation.continued_local_isometry
#print axioms GC.Geometry.coordinateModelMetric_complete
