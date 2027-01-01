import RicciFlow.CheegerNaber2015.CodimensionTwo.HarmonicJets.FlatMetric
import RicciFlow.CheegerNaber2015.HarmonicRadius.EuclideanLifting.InvariantJets

/-! Model values of the gradient Gram matrix and Hessians in the limiting parameters. -/
noncomputable section
open Set Manifold Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Connection Tensor.Coordinates
  Tensor0SBundle
local notation:max "Euc" d:arg => EuclideanSpace ℝ (Fin d)
variable {n : ℕ} {a r : ℝ} {G : C(coordinateBall n r, MetricCoefficients n)}

theorem flat_model_jets (har : a ≤ r) (e : Euc n → Euc n) (hsm : ContDiffOn ℝ ∞ e (ball 0 a))
    (hD : ∀ z (hz : z ∈ ball 0 a) (v w : Euc n),
      ⟪fderiv ℝ e z v, fderiv ℝ e z w⟫ = G ⟨z, ball_subset_ball har hz⟩ v w)
    (hpos : ∀ z v, v ≠ 0 → 0 < G z v v) {x : Euc n} (hx : x ∈ ball 0 a) :
    (∀ i j, parameterGradientPair (limitInverseEntry G) (fun y => e y i) (fun y => e y j) x =
      (if i = j then 1 else 0)) ∧ ∀ j i k,
        parameterHessian (limitConnection G) (fun y => e y j) i k x = 0 := by
  obtain ⟨q,hq,hG,hH⟩ := exists_flat_projection_metric har e hsm hD hpos
  let z : coordinateBall n a := ⟨x,hx⟩
  let F (j : Fin n) (y : coordinateBall n a) := e y.val j
  have hf (j : Fin n) : EqOn (scalarOnE (I := 𝓡 n) z (F j)) (fun y => e y j) (ball 0 a) :=
    (scalarOnE_eq_parameterScalar z (F j)).trans fun y hy => parameterScalar_apply (f := F j) ⟨y,hy⟩
  constructor
  · intro i j
    have h := hG i j z
    rw [inner_gradFun_eq_chartInvGram_sum q z _ _ (FiberBundle.mem_baseSet_trivializationAt' z)
      (Integral.DivergenceTheorem.extChartAt_target_subset_interior_of_boundaryless z
        (mem_extChartAt_target z))] at h
    refine Eq.trans ?_ h
    apply Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    have hi := hq.inverseOnE_eq z b c hx
    change chartInvGramMatrix q z ((extChartAt (𝓡 n) z).symm (z : Euc n)) b c = _ at hi
    rw [extChartAt_opens_symm_apply] at hi
    rw [show extChartAt (𝓡 n) z z = x from rfl]
    exact congrArg₂ (· * ·)
      (congrArg₂ (· * ·) hi.symm (partialDeriv_eqOn (hf i) b hx).symm)
      (partialDeriv_eqOn (hf j) c hx).symm
  · intro j i k
    let b := centeredChartTangentBasis (I := 𝓡 n) z
    have h := hH j z (b i) (b k)
    rw [hessFun_basis_apply, chartHessianTensor_def, chartIteratedPartialDeriv_def] at h
    change partialDeriv i (partialDeriv k (scalarOnE (I := 𝓡 n) z (F j))) x -
      ∑ l, chartChristoffel q z i k l x * partialDeriv l (scalarOnE (I := 𝓡 n) z (F j)) x = 0 at h
    rw [partialDeriv_eqOn (partialDeriv_eqOn (hf j) k) i hx] at h
    simpa only [parameterHessian, fun l => hq.christoffel_eq z i k l hx,
      fun l => partialDeriv_eqOn (hf j) l hx] using h

end DifferentialGeometry.HarmonicRadius
