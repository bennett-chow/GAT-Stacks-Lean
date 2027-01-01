import Continuation.SignatureNormalGramJets.RayJets

/-! Full first and diagonal second Frechet derivatives of the original normal Gram matrix. -/
noncomputable section

open scoped Manifold ContDiff Topology Matrix.Norms.Elementwise

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

open NormalCoordinates
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

theorem fderiv_normalGram_zero
    (g : SmoothRiemannianMetric I M) (p : M) :
    fderiv ℝ (normalGramMatrix g p) 0 = 0 := by
  ext x i j
  have hG := (contDiffAt_normalGramMatrix_zero g p).differentiableAt (by simp)
  have hline := hG.hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_id (0 : ℝ)).smul_const x) (by simp)
  have hentry := hasDerivAt_pi.mp (hasDerivAt_pi.mp hline i) j
  change (fderiv ℝ (normalGramMatrix g p) 0) x i j = (0 : ℝ)
  exact (congrArg (fun v : E => (fderiv ℝ (normalGramMatrix g p) 0) v i j)
    (one_smul ℝ x)).symm.trans
      (hentry.deriv.symm.trans (deriv_normalGram_radial_zero g p x i j))

private theorem iteratedFDeriv_two_normalGram_entry_zero
    (g : SmoothRiemannianMetric I M) (p : M) (x : E)
    (i j : Fin (Module.finrank ℝ E)) :
    iteratedFDeriv ℝ 2 (fun y => normalGramMatrix g p y i j) 0 (fun _ => x) =
      -(2 / 3 : ℝ) * g.inner p
        (Curvature.riemannOp (Connection.LeviCivita g) p (chartModelBasis E i) x x)
        (chartModelBasis E j) := by
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight x
  let U := Metric.ball (0 : E) (expMapC2Radius g p)
  have hU : IsOpen U := Metric.isOpen_ball
  have hzero : L 0 ∈ U := by simpa [L, U] using expMapC2Radius_pos g p
  have hG := contDiffOn_pi.mp (contDiffOn_pi.mp (contDiffOn_normalGramMatrix g p) i) j
  have hcomp := L.iteratedFDerivWithin_comp_right hG hU.uniqueDiffOn
    (hU.preimage L.continuous).uniqueDiffOn hzero (i := 2)
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  rw [iteratedFDerivWithin_of_isOpen 2 (hU.preimage L.continuous) hzero,
    iteratedFDerivWithin_of_isOpen 2 hU hzero] at hcomp
  have h := congrArg (fun B => B (fun _ : Fin 2 => (1 : ℝ))) hcomp
  have heq : iteratedDeriv 2 (fun t : ℝ => normalGramMatrix g p (t • x) i j) 0 =
      iteratedFDeriv ℝ 2 (fun y => normalGramMatrix g p y i j) 0 (fun _ => x) := by
    simpa only [iteratedDeriv_eq_iteratedFDeriv,
      ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, zero_smul, one_smul,
      Function.comp_def, L] using h
  exact heq.symm.trans (second_derivative_normalGram_radial_zero g p x i j)

theorem iteratedFDeriv_two_normalGram_zero
    (g : SmoothRiemannianMetric I M) (p : M) (x : E)
    (i j : Fin (Module.finrank ℝ E)) :
    iteratedFDeriv ℝ 2 (normalGramMatrix g p) 0 (fun _ => x) i j =
      -(2 / 3 : ℝ) * g.inner p
        (Curvature.riemannOp (Connection.LeviCivita g) p (chartModelBasis E i) x x)
        (chartModelBasis E j) := by
  let P : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ →L[ℝ]
      (Fin (Module.finrank ℝ E) → ℝ) := ContinuousLinearMap.proj i
  let Q : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  let A := Q.comp P
  have hA := A.iteratedFDeriv_comp_left (contDiffAt_normalGramMatrix_zero g p) (i := 2)
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have h := congrArg (fun B => B (fun _ : Fin 2 => x)) hA
  have heq : iteratedFDeriv ℝ 2 (fun y => normalGramMatrix g p y i j) 0 (fun _ => x) =
      iteratedFDeriv ℝ 2 (normalGramMatrix g p) 0 (fun _ => x) i j := by
    exact h
  exact heq.symm.trans (iteratedFDeriv_two_normalGram_entry_zero g p x i j)

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
