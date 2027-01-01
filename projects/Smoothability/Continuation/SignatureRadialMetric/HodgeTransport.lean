import Continuation.SignatureRadialSection.All
import Continuation.SignatureAlongCurve.Star

/-! The original Hodge star is constant in the original spatial radial parallel frame. -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

/-- The actual Hodge star commutes with the original spatial radial inverse transport. -/
theorem metricHodgeStarTwoFormEndomorphism_radialTransport
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (p y : M)
    (hy : y ∈ radialTransportSectionDomain g p)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) :
    metricHodgeStarTwoFormEndomorphism g o y
        (a.compContinuousLinearMap (radialTransportInverseAt g p y hy)) =
      (metricHodgeStarTwoFormEndomorphism g o p a).compContinuousLinearMap
        (radialTransportInverseAt g p y hy) := by
  have hcond : y ∈ (normalChartAt g p).source ∧
      ‖normalChartAt g p y‖ < radialRadius g p := hy
  let v : TangentSpace I p := normalChartAt g p y
  have hv : @norm E _ v < radialRadius g p := hcond.2
  let γ : ℝ → M := fun t => expMap g p (t • v)
  have h₀ : (0 : ℝ) ∈ Icc (-1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have h₁ : (1 : ℝ) ∈ Icc (-1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  obtain ⟨T, hT⟩ := radialParallelTransportSection_eq_transport g p hv
  have hd (u : TangentSpace I p) : MDifferentiableOn 𝓘(ℝ) I.tangent
      (fun t => (⟨γ t, T t u⟩ : TangentBundle I M)) (Icc (-1 : ℝ) 2) := by
    apply (radialParallelTransportSection_mdifferentiableOn g p hv u).congr
    intro t ht
    congr 1
    exact (hT u t ht).symm
  have hp (u : TangentSpace I p) (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 2) :
      (LeviCivita g).derivAlongWithin γ (fun r => T r u) (Icc (-1 : ℝ) 2) t = 0 := by
    rw [← (LeviCivita g).derivAlongWithin_congr
      (fun r hr => hT u r hr) (hT u t ht)]
    exact radialParallelTransportSection_native_parallel g p hv u ht
  have hi (u : TangentSpace I p) : T 0 u = u :=
    (hT u 0 h₀).symm.trans (radialParallelTransportSection_initial g p hv u)
  have hstar := metricHodgeStarTwoFormEndomorphism_parallel_family g o
    (γ := γ) (s := 0) (t := 1) T (convex_Icc (-1) 2) h₀ h₁ hd hp hi a
  have hbase : γ 1 = y := by
    change expMap g p ((1 : ℝ) • v) = y
    rw [one_smul, ← normalChartAt_symm_apply g p ((normalChartAt g p).map_source hcond.1)]
    exact normalChartAt_left_inv g p hcond.1
  have hforward (u : TangentSpace I p) : T 1 u = radialTransportLinearMapAt g p y u := by
    rw [← hT u 1 h₁]
    change radialParallelTransportSection g p hv u 1 = radialTransportSection g p u y
    simp only [radialTransportSection, dite_eq_left hcond]
    rfl
  have hinverse : (T 1).symm.toContinuousLinearMap = radialTransportInverseAt g p y hy := by
    ext u
    apply (T 1).injective
    with_unfolding_all
      exact ((T 1).apply_symm_apply u).trans
        ((radialTransportInverseAt_right_inverse g p y hy u).symm.trans (hforward _).symm)
  have hzero : γ 0 = p := radialCurve_zero g p v
  change metricHodgeStarTwoFormEndomorphism g o (γ 1)
      (a.compContinuousLinearMap (T 1).symm.toContinuousLinearMap) =
    (metricHodgeStarTwoFormEndomorphism g o (γ 0) a).compContinuousLinearMap
      (T 1).symm.toContinuousLinearMap at hstar
  rw [hbase, hzero, hinverse] at hstar
  exact hstar

end IndexTheory
