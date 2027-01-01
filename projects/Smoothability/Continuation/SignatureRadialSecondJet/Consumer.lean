import Continuation.SignatureRadialSecondJet.All
import Continuation.SignatureNormalDensityJets.All
import Continuation.SignatureJacobianHessian.ScalarTrace
/-! Consumers of center weights and actual normal-coordinate Hessians. -/
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Manifold ContDiff Topology BigOperators

-- The first derivative has its own shifted weight, distinct from the second derivative.
example {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (k : ℕ) {f : E → F} {U : Set E} (hU : IsOpen U) (hs : StarConvex ℝ 0 U)
    (hf : ContDiffOn ℝ 1 f U) (h0 : (0 : E) ∈ U) :
    fderiv ℝ (radialIntegral k f) 0 = ((k + 2 : ℕ) : ℝ)⁻¹ • fderiv ℝ f 0 := by
  rw [fderiv_radialIntegral k hU hs hf h0, radialIntegral_zero]

-- The weight-one transport integral gives one quarter of the original second jet.
example {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E → F} {r : ℝ} (hr : 0 < r) (hf : ContDiffOn ℝ 2 f (Metric.ball 0 r)) :
    fderiv ℝ (fderiv ℝ (radialIntegral 1 f)) 0 =
      (1 / 4 : ℝ) • fderiv ℝ (fderiv ℝ f) 0 := by
  simpa using
    fderiv_fderiv_radialIntegral_zero 1 Metric.isOpen_ball
      ((convex_ball (0 : E) r).starConvex (Metric.mem_ball_self hr)) hf
      (Metric.mem_ball_self hr)

section Geometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x

-- The actual inverse square-root Jacobian needs no zero second-jet premise.
example (g : SmoothRiemannianMetric I M) (p : M)
    {f : E → ℝ} {U : Set E} (hU : IsOpen U) (hs : StarConvex ℝ 0 U)
    (hf : ContDiffOn ℝ 2 f U) (h0 : (0 : E) ∈ U) (hf0 : f 0 = 0) :
    fderiv ℝ (fderiv ℝ (fun y => (Real.sqrt (normalJacobian g p y))⁻¹ *
      radialIntegral 0 f y)) 0 = (1 / 3 : ℝ) • fderiv ℝ (fderiv ℝ f) 0 := by
  have hj : ContDiffAt ℝ 2 (fun y => (Real.sqrt (normalJacobian g p y))⁻¹) 0 :=
    ((contDiffOn_normalJacobian_inv_sqrt g p).contDiffAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (expMapC2Radius_pos g p)))).of_le
        (by simp)
  simpa only [Nat.zero_add, Nat.cast_ofNat, one_div] using
    fderiv_fderiv_mul_radialIntegral_zero 0 hU hs hf h0 hj
      (by rw [normalJacobian_zero, Real.sqrt_one, inv_one])
      (fderiv_normalJacobian_inv_sqrt_zero g p) hf0

-- A vanishing coordinate second derivative kills every mixed intrinsic Hessian entry;
-- no vanishing first derivative is assumed.
example (g : SmoothRiemannianMetric I M) {p : M} {f : M → ℝ}
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f p)
    (h2 : fderiv ℝ (fderiv ℝ (fun z : E => f (expMap g p z))) 0 = 0)
    (X Y : TangentSpace I p) : abstractHessian g f p X Y = 0 := by
  rw [abstractHessian_eq_fderiv_fderiv_expMap g hf, h2]
  rfl

-- The original positive scalar Laplacian is the ordinary normal-coordinate second-derivative trace.
example (g : SmoothRiemannianMetric I M) {p : M} {f : M → ℝ}
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f p) :
    laplacian (LeviCivita g) g f p = ∑ i : Fin (Module.finrank ℝ E),
      fderiv ℝ (fderiv ℝ (fun z : E => f (expMap g p z))) 0
        (smoothOrthoFrame g p i p) (smoothOrthoFrame g p i p) := by
  rw [laplacian_eq_sum_abstractHessian g hf]
  exact Finset.sum_congr rfl fun i _ => abstractHessian_eq_fderiv_fderiv_expMap g hf _ _

-- The coordinate formula includes the zero-dimensional case with every mixed entry zero.
example [Subsingleton E] (g : SmoothRiemannianMetric I M) {p : M} {f : M → ℝ}
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f p) (X Y : TangentSpace I p) :
    abstractHessian g f p X Y = 0 := by
  rw [abstractHessian_eq_fderiv_fderiv_expMap g hf]
  have hX : X = (0 : E) := Subsingleton.elim (α := E) _ _
  rw [hX, map_zero]
  rfl

end Geometry
