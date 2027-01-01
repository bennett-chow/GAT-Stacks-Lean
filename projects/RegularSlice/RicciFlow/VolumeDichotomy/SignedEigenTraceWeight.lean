/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedTopScalarTrace
import RicciFlow.VolumeDichotomy.SignedQuotient

/-! # Calibration of the true top eigenvalue and the trace of its complementary plane -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology Matrix Matrix.Norms.Frobenius BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Drift Laplacian evaluated on the germ of a scalar function. -/
def signedScalarDriftAt (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (u : M → ℝ) (x : M) : ℝ :=
  laplacian (LeviCivita g) g u x - mvfderiv I u x (gradFun g f x)

/-- A globally smooth scalar representative gives the manuscript operator on
the original germ at the point of comparison. -/
theorem calibrationOperator_eq_of_smooth_germ (g : SmoothRiemannianMetric I M)
    (f U : C^∞⟮I, M; ℝ⟯) {u : M → ℝ} {x : M} (hu : ContMDiffAt I 𝓘(ℝ) ∞ u x)
    (he : (U : M → ℝ) =ᶠ[𝓝 x] u) :
    calibrationOperator g f U x = (1-metricScalarAt g x)*u x - signedScalarDriftAt g f u x := by
  rw [calibrationOperator_eq_intrinsic, g.symm x, inner_gradientFun,
    laplacian_congr_of_eventuallyEq (LeviCivita g) g U.contMDiff.contMDiffAt hu he,
    mvfderiv_eventuallyEq_congr _ he, he.eq_of_nhds]
  unfold signedScalarDriftAt
  change -laplacian (LeviCivita g) g u x + mvfderiv I u x (gradFun g f x) + _ = _
  ring

omit [T2Space M] in
private theorem trace_calibration_add (g : SmoothRiemannianMetric I M) (f u v : C^∞⟮I, M; ℝ⟯)
    (x : M) : calibrationOperator g f (u+v) x =
      calibrationOperator g f u x + calibrationOperator g f v x := by
  simp only [calibrationOperator, weightedLaplacian_add, ContMDiffMap.coe_add, Pi.add_apply]
  ring

private theorem trace_calibration_neg (g : SmoothRiemannianMetric I M) (f u : C^∞⟮I, M; ℝ⟯)
    (x : M) : calibrationOperator g f ((-1:ℝ) • u) x = -calibrationOperator g f u x := by
  simp only [calibrationOperator, weightedLaplacian_const_smul]
  change _*(-1*u x)-_ = _
  ring

/-- One positive smooth representative of w and a smooth representative of b=tr E−w work in both
operator equations. The lower slots may be tied. The traces use the same four
ambient directions; their rotation contributions have opposite signs. -/
theorem exists_signed_eigen_trace_weights
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (hdim : Module.finrank ℝ E = 4) (x : M) (b : Fin 3 → TangentSpace I x)
    (G : PotentialSynchronousFrameAt g f x b) (μ : Fin 3 → ℝ)
    (hdiag : horizontalHodgeSectionalMatrix g G.horizontal x = Matrix.diagonal μ)
    (hgap : ∀ j : Fin 3, j ≠ 0 → μ j < μ 0) (hpos : 0 < μ 0)
    (hdom : horizontalHodgeSectionalMatrix g G.horizontal x ∈ simpleTopProjectionDomain) :
    let A := horizontalHodgeSectionalMatrix g G.horizontal
    let w := fun y => Matrix.trace (A y * topLineProjection (A y))
    let L := fun k => signedScalarDriftAt g f (fun y => A y k k) x
    let e := signedDifferentiationFrame g hdim x
    let K := ∑ i, ∑ j ∈ Finset.univ.erase (0:Fin 3),
      (mvfderiv I (fun y => A y j 0) x (e i x))^2 / (μ 0 - μ j)
    ∃ W B : C^∞⟮I, M; ℝ⟯, (∀ y, 0 < W y) ∧ (W : M → ℝ) =ᶠ[𝓝 x] w ∧
      (B : M → ℝ) =ᶠ[𝓝 x] (fun y => (A y).trace-w y) ∧
      calibrationOperator g f W x = (1-metricScalarAt g x)*μ 0-L 0-2*K ∧
      calibrationOperator g f B x = (1-metricScalarAt g x)*(μ 1+μ 2)-L 1-L 2+2*K ∧ 0 ≤ K := by
  intro A w L e K
  let _ : ChartedSpace (Matrix (Fin 3) (Fin 3) ℝ) (Matrix (Fin 3) (Fin 3) ℝ) := chartedSpaceSelf _
  have hA : Continuous A := continuous_iff_continuousAt.mpr fun y =>
    (horizontalHodgeSectionalMatrix_contMDiffAt g G.horizontal y).continuousAt
  have hU : IsOpen (A ⁻¹' simpleTopProjectionDomain) := isOpen_interior.preimage hA
  have hs : ContMDiffOn I 𝓘(ℝ) ∞ w (A ⁻¹' simpleTopProjectionDomain) := fun _ hy =>
    (horizontal_top_value_contMDiffAt g G.horizontal hy).contMDiffWithinAt
  have hwx : w x = μ 0 := by
    dsimp only [w,A]
    rw [hdiag, topLineProjection_diagonal_simple_top μ 0 hgap, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal, Fin.sum_univ_three]
    simp
  obtain ⟨W, hW, hw⟩ := exists_positive_smooth_germ hU hdom hs (hwx ▸ hpos)
  let d (k : Fin 3) : C^∞⟮I, M; ℝ⟯ := ⟨fun y => A y k k, fun y =>
    tensor0SField_eval_smooth_slots_contMDiffAt (metricRm04 g)
      ![G.horizontal (horizontalHodgePair k).1, G.horizontal (horizontalHodgePair k).2,
        G.horizontal (horizontalHodgePair k).2, G.horizontal (horizontalHodgePair k).1] y⟩
  let B := d 0 + d 1 + d 2 + (-1:ℝ) • W
  have hB : (B : M → ℝ) =ᶠ[𝓝 x] (fun y => (A y).trace-w y) := by
    filter_upwards [hw] with y hy
    change A y 0 0 + A y 1 1 + A y 2 2 + (-1)*W y = (A y).trace-w y
    rw [Matrix.trace, Fin.sum_univ_three, hy]
    change _ = A y 0 0 + A y 1 1 + A y 2 2 - w y
    ring
  have hd (k : Fin 3) : calibrationOperator g f (d k) x = (1-metricScalarAt g x)*μ k-L k := by
    have h := calibrationOperator_eq_of_smooth_germ g f (d k) (x := x) (d k).contMDiff.contMDiffAt
      (Filter.EventuallyEq.rfl (f := (d k : M → ℝ)))
    have hk : d k x = μ k := by
      change horizontalHodgeSectionalMatrix g G.horizontal x k k = μ k
      rw [hdiag, Matrix.diagonal_apply_eq]
    rw [hk] at h
    exact h
  obtain ⟨htr,hK⟩ := horizontal_top_eigenvalue_scalar_drift_trace g f hdim x b G μ 0 hdiag hgap hdom
  change signedScalarDriftAt g f w x = L 0 + 2*K at htr
  have hQ : calibrationOperator g f W x = (1-metricScalarAt g x)*μ 0-L 0-2*K := by
    rw [calibrationOperator_eq_of_smooth_germ g f W (hs.contMDiffAt (hU.mem_nhds hdom)) hw,
      hwx, htr]
    ring
  refine ⟨W, B, hW, hw, hB, hQ, ?_, hK⟩
  simp only [B, trace_calibration_add, trace_calibration_neg, hd, hQ]
  ring

end RicciFlow.VolumeDichotomy
