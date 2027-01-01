import RicciFlow.CheegerNaber2015.CodimensionTwo.HarmonicJets.Scalar
import RicciFlow.CheegerNaber2015.HarmonicRadius.EuclideanLifting.InvariantModulus
import RicciFlow.CheegerNaber2015.HarmonicRadius.LimitEquation.FirstJets

/-! Limits of native scalar gradient and Hessian contractions under convergence of two jets. -/
noncomputable section
open Set Metric Manifold Filter
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Connection Geometry.Curvature
  Tensor0SBundle Tensor.Coordinates
variable {n : ℕ} {r m L : ℝ} {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Coordinates n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
  {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)} {o : ∀ i, M i}
  {φ : ∀ i, OpenPartialHomeomorph (Coordinates n) (M i)}
local notation "E" => Coordinates n

theorem tendsto_invariant_jets_at_origin (h : ∀ i, IsEllipticChart (g i) m L (o i) r (φ i))
    (u : ∀ i, Fin n → M i → ℝ)
    (hs : ∀ i j, ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ (u i j) (φ i '' ball 0 r))
    (f : Fin n → E → ℝ) (hf : ∀ j, ContDiffAt ℝ 2 (f j) 0)
    (h₁ : ∀ j, Tendsto (fun i => fderiv ℝ (u i j ∘ φ i) 0) atTop (𝓝 (fderiv ℝ (f j) 0)))
    (h₂ : ∀ j, Tendsto (fun i => fderiv ℝ (fderiv ℝ (u i j ∘ φ i)) 0) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ (f j)) 0))) (A : MatrixField n) (Γ : ConnectionField n)
    (hA : ∀ j k, Tendsto (fun i => (h i).chart.principal j k 0) atTop (𝓝 (A j k 0)))
    (hΓ : ∀ j k l, Tendsto (fun i => (h i).chart.parameterConnection j k l 0) atTop
      (𝓝 (Γ j k l 0)))
    (hflat : ∀ j a b, parameterHessian Γ (f j) a b 0 = 0) :
    (∀ j k, Tendsto (fun i => (g i).inner (o i) (gradFun (g i) (u i j) (o i))
      (gradFun (g i) (u i k) (o i))) atTop (𝓝 (parameterGradientPair A (f j) (f k) 0))) ∧
      ∀ j, Tendsto (fun i => normSq0S (g i) (o i) 2 (hessTensorAt (g i) (u i j) (o i)))
        atTop (𝓝 0) := by
  let v i j := u i j ∘ φ i
  let b := modelBasis n
  have d (j : Fin n) (k : ModelIndex n) : Tendsto (fun i => partialDeriv k (v i j) 0)
      atTop (𝓝 (partialDeriv k (f j) 0)) :=
    (ContinuousLinearMap.apply ℝ ℝ (b k)).continuous.continuousAt.tendsto.comp (h₁ j)
  have dd (j : Fin n) (a c : ModelIndex n) : Tendsto
      (fun i => partialDeriv a (partialDeriv c (v i j)) 0) atTop
      (𝓝 (partialDeriv a (partialDeriv c (f j)) 0)) := by
    have hd := (ContinuousLinearMap.apply ℝ ℝ (b c)).continuous.continuousAt.tendsto.comp
      ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (b a)).continuous.continuousAt.tendsto.comp (h₂ j))
    have eq (w : E → ℝ) (hw : ContDiffAt ℝ 2 w 0) : partialDeriv a (partialDeriv c w) 0 =
        fderiv ℝ (fderiv ℝ w) 0 (b a) (b c) := jetDir_jetDir_eq_hessian hw
    rw [eq _ (hf j)]
    exact hd.congr fun i => (eq _ (((h i).chart.contDiffOn_scalar_comp (hs i j)).contDiffAt
      (isOpen_ball.mem_nhds (mem_ball_self (h i).chart.radius_pos)) |>.of_le (by simp))).symm
  have hess (j a c) : Tendsto (fun i => parameterHessian (h i).chart.parameterConnection
      (v i j) a c 0) atTop (𝓝 0) := by
    rw [← hflat j a c]
    exact (dd j a c).sub (tendsto_finsetSum _ fun l _ => (hΓ a c l).mul (d j l))
  let z : coordinateBall n r := ⟨0,mem_ball_self (h 0).chart.radius_pos⟩
  constructor
  · intro j k
    have hh := tendsto_finsetSum Finset.univ fun a _ => tendsto_finsetSum Finset.univ fun c _ =>
      ((hA a c).mul (d j a)).mul (d k c)
    apply hh.congr
    intro i
    exact ((h i).chart.parameterGradientPair_eq (hs i j) (hs i k) z).trans
      (congrArg (fun y => (g i).inner y (gradFun (g i) (u i j) y) (gradFun (g i) (u i k) y))
        (h i).chart.center)
  · intro j
    have he := tendsto_finsetSum Finset.univ fun a _ => tendsto_finsetSum Finset.univ fun b _ =>
      tendsto_finsetSum Finset.univ fun c _ => tendsto_finsetSum Finset.univ fun d' _ =>
        (((hA a c).mul (hA b d')).mul (hess j a b)).mul (hess j c d')
    simp only [mul_zero, Finset.sum_const_zero] at he
    apply he.congr
    intro i
    exact ((h i).chart.parameterHessianEnergy_eq (hs i j) z).trans (congrArg
      (fun y => normSq0S (g i) y 2 (hessTensorAt (g i) (u i j) y)) (h i).chart.center)

end DifferentialGeometry.HarmonicRadius
