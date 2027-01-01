import Continuation.SpinCCompatibility.Donor.LeviCivitaCartan4
import Continuation.SpinCCompatibility.Donor.PointwiseSmoothness
import Continuation.DeterminantCurvature.Donor.LeviCivitaMetricCompatibility
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity

/-! # Local smoothness of the original Levi-Civita Cartan coefficient -/

noncomputable section
open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace IndexTheory.Index.Spin4
local notation "V4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ V4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : SmoothRiemannianMetric I M) (q : ∀ x : M, MetricTangentCoframe g x)

/-- Smoothness is transferred locally from the current Levi-Civita connection on the same metric. -/
theorem contMDiffAt_leviCivitaCartanForm_vector
    {U : Set M} (hU : IsOpen U)
    (hq : ∀ u : V4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M)) U)
    {X : ∀ y, TangentSpace I y} {x : M} (hx : x ∈ U)
    (hX : ContMDiffAt I I.tangent ∞ (fun y => (⟨y, X y⟩ : TangentBundle I M)) x) :
    ContMDiffAt I 𝓘(ℝ, V4 →L[ℝ] V4) ∞
      (fun y => leviCivitaCartanForm g q y (X y)) x := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
  let := metricTangentIsContMDiffRiemannianBundle g
  apply contMDiffAt_clm_of_pointwise
  intro u
  let σ : ∀ y, TangentSpace I y := fun y => ((q y).toContinuousLinearEquiv g).symm u
  have hσ : ContMDiffOn I I.tangent ∞ (T% σ) U := hq u
  have hD := CovariantDerivative.contMDiffOn_leviCivitaConnection
    (n := ∞) (m := ∞) (k := ∞) hU (by simp) (by simp) (by simpa using hσ)
  have hK := (hD.contMDiffAt (hU.mem_nhds hx)).clm_bundle_apply hX
  let a := EuclideanSpace.basisFun (Fin 4) ℝ
  have hs : ContMDiffAt I 𝓘(ℝ, V4) ∞ (fun y => ∑ k,
      inner ℝ ((q y).symm (a k))
        (CovariantDerivative.leviCivitaConnection I M σ y (X y)) • a k) x := by
    apply ContMDiffAt.sum
    intro k _
    exact (((hq (a k)).contMDiffAt (hU.mem_nhds hx)).inner_bundle hK).smul
      contMDiffAt_const
  apply hs.congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hx] with y hy
  have hqy (v : V4) := ((hq v).contMDiffAt (hU.mem_nhds hy)).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  rw [leviCivitaCartanForm_apply g q hqy,
    LeviCivita_eq_current_on_differentiable g σ y
      ((hσ.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp))]
  change q y (CovariantDerivative.leviCivitaConnection I M σ y (X y)) = _
  rw [← a.sum_repr (q y _)]
  apply Finset.sum_congr rfl
  intro k _
  rw [a.repr_apply_apply]
  congr 1
  simpa only [LinearIsometryEquiv.apply_symm_apply] using
    (q y).inner_map_map ((q y).symm (a k))
      (CovariantDerivative.leviCivitaConnection I M σ y (X y))

end IndexTheory.Index.Spin4
