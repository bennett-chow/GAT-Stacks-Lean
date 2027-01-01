import Continuation.SignatureNormalDensityJets.All
/-! Singular and empty matrices, arbitrary bases, actual density normalization and Ricci signs. -/
noncomputable section
open Bundle Filter Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open VolumeComparison DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology Matrix.Norms.Elementwise

example (B : Matrix (Fin 2) (Fin 2) ℝ) :
    fderiv ℝ Matrix.det (0 : Matrix (Fin 2) (Fin 2) ℝ) B = 0 := by
  rw [Matrix.fderiv_det_apply, Matrix.adjugate_zero, Matrix.zero_mul, Matrix.trace_zero]

example {G : ℝ → Matrix (Fin 0) (Fin 0) ℝ} {t : ℝ} (hG : ContDiffAt ℝ 2 G t) :
    iteratedDeriv 2 (fun s => Real.sqrt (G s).det) t = 0 := by
  have h := Matrix.iteratedDeriv_two_sqrt_det_of_deriv_eq_zero hG
    (Subsingleton.elim _ _) (by simp)
  simpa using h

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

example {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (p : M)
    (b : Module.Basis ι ℝ (TangentSpace I p)) (gInv : ι → ι → ℝ)
    (hi : MetricInverseInBasis g p b gInv) :
    (∑ i, ∑ j, gInv i j * g.inner p (b i) (b j)) =
      (Module.finrank ℝ (TangentSpace I p) : ℝ) := by
  simpa only [LinearMap.id_apply, LinearMap.trace_id] using
    (linearMap_trace_eq_sum_inv_inner_apply g p b gInv hi LinearMap.id).symm

variable [I.Boundaryless] [T2Space M]

example (g : SmoothRiemannianMetric I M) (p : M) (x : E) :
    iteratedDeriv 2 (fun t : ℝ => normalChartDensity g p (t • x)) 0 +
      normalChartDensity g p 0 / 3 * ricciTensor g p x x = 0 := by
  rw [second_derivative_normalChartDensity_radial_zero]
  ring

example (g : SmoothRiemannianMetric I M) (p : M) (x : E) :
    fderiv ℝ (fun v => (Real.sqrt (normalJacobian g p v))⁻¹) 0 = 0 ∧
      iteratedFDeriv ℝ 2 (fun v => (Real.sqrt (normalJacobian g p v))⁻¹) 0 (fun _ => x) =
        (1 / 6 : ℝ) * metricRicciAt g p (vec2 x x) := by
  refine ⟨fderiv_normalJacobian_inv_sqrt_zero g p, ?_⟩
  exact (iteratedFDeriv_two_normalJacobian_inv_sqrt_zero g p x).trans
    (congrArg (fun a : ℝ => (1 / 6) * a) (ricciTensor_eq_metricRicciAt g p x x))

example (g : SmoothRiemannianMetric I M) (p : M) (x : E)
    (hRic : 0 < ricciTensor g p x x) :
    0 < iteratedDeriv 2 (fun t : ℝ => (Real.sqrt (normalJacobian g p (t • x)))⁻¹) 0 := by
  rw [second_derivative_normalJacobian_inv_sqrt_radial_zero]
  exact mul_pos (by norm_num) hRic

example (g : SmoothRiemannianMetric I M) (p : M) (v w : TangentSpace I p) :
    metricRicciAt g p (vec2 v w) =
      LinearMap.trace ℝ (TangentSpace I p) (ricciEndo g p w v) :=
  (ricciTensor_eq_metricRicciAt g p v w).symm.trans
    ((ricciTensor_symm g p v w).trans (ricciTensor_apply g p w v))
end

example (g : SmoothRiemannianMetric 𝓘(ℝ, Fin 0 → ℝ) (Fin 0 → ℝ)) (p : Fin 0 → ℝ) :
    iteratedFDeriv ℝ 2 (fun v => (Real.sqrt (normalJacobian g p v))⁻¹) 0 (fun _ => 0) = 0 := by
  have h := iteratedFDeriv_two_normalJacobian_inv_sqrt_zero g p (0 : Fin 0 → ℝ)
  have hr : (ricciTensor g p : (Fin 0 → ℝ) →L[ℝ] (Fin 0 → ℝ) →L[ℝ] ℝ) 0 0 = 0 := by
    simp
  exact h.trans ((congrArg (fun a : ℝ => (1 / 6) * a) hr).trans (mul_zero _))
