import RicciFlow.VolumeDichotomy.SignedProjectedEvolutionOperator

import RicciFlow.VolumeDichotomy.CenteredAmbientRicciLimit

/-! # Evaluating the ambient weighted rough tensor Laplacian in moving slots -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Evaluating the true weighted rough Laplacian in arbitrary smooth test fields.
The leading covariant slot uses the ambient Levi-Civita derivative, as do all test slots. -/
theorem ambientTensorDrift_eval_derivative_sub_slots {s : ℕ}
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (A : Tensor0SField (I := I) (M := M) ∞ s)
    (e : Fin 4 → SmoothTangentField (I := I) (M := M))
    (U : Fin s → SmoothTangentField (I := I) (M := M)) (x : M)
    (hdim : Module.finrank ℝ E = 4)
    (he : ∀ i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0) :
    let N := fun (y : M) (V : TangentSpace I y) (W : Fin s → TangentSpace I y) =>
      totalNabla0SFun s (metricCov g) A y (Fin.cons V W)
    (∑ a, (mvfderiv I (fun y => N y (e a y) (fun i => U i y)) x (e a x) -
      N x (metricCov g (fun y => e a y) x (e a x)) (fun i => U i x) -
      ∑ i, N x (e a x) (Function.update (fun j => U j x) i
        (metricCov g (fun y => U i y) x (e a x))))) -
      N x (gradFun g f x) (fun i => U i x) = weightedRoughLaplacian0S g f A x (fun i => U i x) := by
  classical
  let B := totalNabla0S s (metricCov g) A (totalNabla0S_regularity s _ (metricCov_smooth g) A)
  let C := totalNabla0SFun (s+1) (metricCov g) B x
  let W := fun i => U i x
  have hess (a : Fin 4) :
      C (Fin.cons (e a x) (Fin.cons (e a x) W)) =
        mvfderiv I (fun y => B y (Fin.cons (e a y) (fun i => U i y))) x (e a x) -
        B x (Fin.cons (metricCov g (fun y => e a y) x (e a x)) W) -
        ∑ i, B x (Fin.cons (e a x)
          (Function.update W i (metricCov g (fun y => U i y) x (e a x)))) := by
    let T : Fin (s+1) → SmoothTangentField (I := I) (M := M) := Fin.cons (e a) U
    have ht (y : M) : (fun i => T i y) = Fin.cons (e a y) (fun i => U i y) := by
      funext i; exact Fin.cases rfl (fun _ => rfl) i
    have h := nabla0SFun_eval_smooth_slots (metricCov g) (e a) T B x
    rw [← totalNabla0SFun_apply_section] at h
    simp only [ht,Fin.sum_univ_succ,T,Fin.cons_zero,Fin.cons_succ,Fin.update_cons_zero,
      ← Fin.cons_update] at h
    change C _ = _ - _ - _
    rw [show C (Fin.cons (e a x) (Fin.cons (e a x) W)) = _ from h]; ring
  obtain ⟨b,hb⟩ := basis_of_orthonormal_four_frame g x hdim (fun i => e i x) he
  have hon (i j : Fin 4) : g.inner x (b i) (b j) = if i = j then 1 else 0 := by rw [hb,hb,he]
  change _ - _ = (roughLap0STensor g C - tensor0SCurry (I := I) s x (B x) (gradFun g f x)) W
  rw [Tensor0SSpace.sub_apply,roughLap0STensor_apply,tensor0S_curry_apply_cons]
  congr 1
  rw [metricTraceFirstTwo0SAt_eq_sum_basis g b identityInvMetric
    (metricInverseInBasis_identity_of_orthonormal g b hon)]
  simp only [metricTrace0S2InBasis,identityInvMetric,diagonalInvMetric,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,hb]
  change _ = ∑ a : Fin 4, C (Fin.cons (e a x) (Fin.cons (e a x) W))
  exact Finset.sum_congr rfl fun a _ => (hess a).symm

end RicciFlow.VolumeDichotomy
