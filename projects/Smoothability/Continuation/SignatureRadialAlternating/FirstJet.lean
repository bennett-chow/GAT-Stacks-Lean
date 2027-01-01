import Continuation.SignatureRadialAlternating.AlternatingSmooth

/-! The original induced alternating connection vanishes at the radial center. -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.Variation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x
private local instance (x : M) : FiniteDimensional ℝ (TangentSpace I x) :=
  inferInstanceAs (FiniteDimensional ℝ E)
omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless] in
private theorem scalar_deriv_congr {f h : M → ℝ} {p : M}
    (heq : f =ᶠ[𝓝 p] h) : mvfderiv I f p = mvfderiv I h p := by
  unfold mvfderiv
  rw [heq.mfderiv_eq, heq.eq_of_nhds]
  rfl

/-- The canonical radial form has vanishing first covariant derivative at its center. -/
theorem radialTransportAlternatingSection_nabla_center_zero
    (g : SmoothRiemannianMetric I M) (p : M) {k : ℕ}
    (a : TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) (X : TangentSpace I p) :
    (LeviCivita g).alternating k (radialTransportAlternatingSection g p a) p X = 0 := by
  classical
  ext v
  have hs := radialTransportAlternatingSection_contMDiffAt g p a
  have heval : (fun y => radialTransportAlternatingSection g p a y
      (fun i => radialTransportSection g p (v i) y)) =ᶠ[𝓝 p] fun _ => a v := by
    filter_upwards [(radialTransportSectionDomain_isOpen g p).mem_nhds
      (mem_radialTransportSectionDomain_self g p)] with y hy
    exact radialTransportAlternatingSection_apply_radial g p y a hy v
  have hd := (LeviCivita g).alternating_apply_of_mdifferentiableAt k
    (fun i => radialTransportSection g p (v i)) (hs.mdifferentiableAt (by simp))
    (fun i => (radialTransportSection_contMDiffAt_center g p (v i)).mdifferentiableAt (by simp)) X
  rw [scalar_deriv_congr heval, mvfderiv_const, zero_apply, zero_sub] at hd
  have hz (i : Fin k) : (LeviCivita g) (radialTransportSection g p (v i)) p X = 0 :=
    radialTransportSection_leviCivita_center g p (v i) X
  change ((LeviCivita g).alternating k (radialTransportAlternatingSection g p a) p X) v = 0
  simpa only [radialTransportSection_center, hz, ContinuousAlternatingMap.map_update_zero,
    Finset.sum_const_zero, neg_zero] using hd


end DifferentialGeometry.Geometry.Riemannian.Variation
