import RicciFlow.VolumeDichotomy.RankOneCurvatureJets
import Mathlib.Analysis.Matrix.Normed
import DifferentialGeometry.Geometry.Connection.TensorNabla.Regularity.Tensor0S
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison

/-! Covariant product estimates for genuine horizontal curvature components.
All norms and derivatives use the same ambient metric. These statements apply
after scalar normalization; they do not assume derivatives of a sectional
operator. A synchronous horizontal frame is an explicit geometric gauge.
-/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology BigOperators Matrix Matrix.Norms.Frobenius
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private local instance : ChartedSpace (Matrix (Fin 3) (Fin 3) ℝ)
    (Matrix (Fin 3) (Fin 3) ℝ) := chartedSpaceSelf _

private local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
private local instance : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)

abbrev SmoothTangentField := ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _)

def tangentMetricNorm (g : SmoothRiemannianMetric I M) (x : M) (v : TangentSpace I x) : ℝ :=
  Real.sqrt (g.inner x v v)

/-- The actual covariant product rule, before imposing a horizontal frame. -/
theorem curvatureEvaluation_directional_derivative
    (g : SmoothRiemannianMetric I M) (X : SmoothTangentField (I := I) (M := M))
    (Y : Fin 4 → SmoothTangentField (I := I) (M := M)) (x : M) :
    mvfderiv (I := I) (fun y => metricRm04 g y (fun i => Y i y)) x (X x) =
      curvCovDeriv g 1 x (Fin.cons (X x) (fun i => Y i x)) +
        ∑ i : Fin 4, metricRm04 g x (Function.update (fun j => Y j x) i
          (metricCov g (fun y => Y i y) x (X x))) := by
  have h := nabla0SFun_eval_smooth_slots (metricCov g) X Y (metricRm04 g) x
  have ht := totalNabla0SFun_apply_section (𝕜 := ℝ) 4 (metricCov g) X (metricRm04 g) x
    (fun i => Y i x)
  change curvCovDeriv g 1 x (Fin.cons (X x) (fun i => Y i x)) = _ at ht
  rw [← ht] at h
  linarith

omit [T2Space M] in
private theorem tensorEvaluation_le_of_unit_slots {s : ℕ}
    (g : SmoothRiemannianMetric I M) (x : M) (A : Tensor0SSpace s I x)
    (V : Fin s → TangentSpace I x) (hV : ∀ i, tangentMetricNorm g x (V i) ≤ 1) :
    |A V| ≤ Real.sqrt (normSq0S g x s A) := by
  have hh := abs_apply_le_norm0S g x s A V
  have hp : (∏ i, tangentMetricNorm g x (V i)) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => Real.sqrt_nonneg _) (fun i _ => hV i)
  exact hh.trans ((mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg _)).trans_eq (mul_one _))

omit [T2Space M] in
private theorem tensorEvaluation_update_le {s : ℕ}
    (g : SmoothRiemannianMetric I M) (x : M) (A : Tensor0SSpace s I x)
    (V : Fin s → TangentSpace I x) (hV : ∀ i, tangentMetricNorm g x (V i) ≤ 1)
    (i : Fin s) (Z : TangentSpace I x) {ε : ℝ} (_hε : 0 ≤ ε)
    (hZ : tangentMetricNorm g x Z ≤ ε) :
    |A (Function.update V i Z)| ≤ Real.sqrt (normSq0S g x s A) * ε := by
  classical
  have hh := abs_apply_le_norm0S g x s A (Function.update V i Z)
  have hp : (∏ j, tangentMetricNorm g x (Function.update V i Z j)) ≤ ε := by
    calc
      _ ≤ ∏ j : Fin s, if j = i then ε else 1 := by
        apply Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _)
        intro j _
        change tangentMetricNorm g x (Function.update V i Z j) ≤ _
        by_cases hji : j = i
        · subst j; simpa only [Function.update_self, ite_true] using hZ
        · simpa only [Function.update_of_ne hji, ite_eq_right hji] using hV j
      _ = ε := by simp
  exact hh.trans (mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg _))

/-- Ambient curvature and its first derivative control every directional
derivative of a four-frame curvature component. -/
theorem curvatureEvaluation_derivative_bound
    (g : SmoothRiemannianMetric I M) (X : SmoothTangentField (I := I) (M := M))
    (Y : Fin 4 → SmoothTangentField (I := I) (M := M)) (x : M) {ε : ℝ} (hε : 0 ≤ ε)
    (hX : tangentMetricNorm g x (X x) ≤ 1)
    (hY : ∀ i, tangentMetricNorm g x (Y i x) ≤ 1)
    (hDY : ∀ i, tangentMetricNorm g x (metricCov g (fun y => Y i y) x (X x)) ≤ ε) :
    |mvfderiv (I := I) (fun y => metricRm04 g y (fun i => Y i y)) x (X x)| ≤
      curvDerivNorm 1 g x + 4 * curvDerivNorm 0 g x * ε := by
  rw [curvatureEvaluation_directional_derivative]
  have hfirst : |curvCovDeriv g 1 x (Fin.cons (X x) (fun i => Y i x))| ≤
      curvDerivNorm 1 g x := by
    apply tensorEvaluation_le_of_unit_slots
    intro i
    exact Fin.cases hX hY i
  have hterm (i : Fin 4) : |metricRm04 g x (Function.update (fun j => Y j x) i
      (metricCov g (fun y => Y i y) x (X x)))| ≤ curvDerivNorm 0 g x * ε :=
    tensorEvaluation_update_le g x (metricRm04 g x) _ hY i _ hε (hDY i)
  calc
    _ ≤ |curvCovDeriv g 1 x (Fin.cons (X x) (fun i => Y i x))| +
        ∑ i : Fin 4, |metricRm04 g x (Function.update (fun j => Y j x) i
          (metricCov g (fun y => Y i y) x (X x)))| :=
      (abs_add_le _ _).trans (add_le_add (le_refl _) (Finset.abs_sum_le_sum_abs _ _))
    _ ≤ _ := by
      have hh := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) => hterm i)
      norm_num only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
      linarith

/-- Cyclic Hodge pairs `(e₁,e₂)`, `(e₂,e₀)`, `(e₀,e₁)` in a horizontal
orthonormal three-frame. Each pair has the orientation of its Hodge-dual axis. -/
def horizontalHodgePair (i : Fin 3) : Fin 3 × Fin 3 :=
  ![(1,2), (2,0), (0,1)] i

/-- Sectionally normalized matrix: diagonal entries are genuine sectional
curvatures, with no factor of two from the trace-normalized matrix convention. -/
def horizontalHodgeSectionalMatrix (g : SmoothRiemannianMetric I M)
    (Y : Fin 3 → SmoothTangentField (I := I) (M := M)) (x : M) :
    Matrix (Fin 3) (Fin 3) ℝ := fun i j =>
  metricRm04 g x ![Y (horizontalHodgePair i).1 x, Y (horizontalHodgePair i).2 x,
    Y (horizontalHodgePair j).2 x, Y (horizontalHodgePair j).1 x]

def HorizontalOrthonormalFrameAt (g : SmoothRiemannianMetric I M)
    (v : SmoothTangentField (I := I) (M := M))
    (Y : Fin 3 → SmoothTangentField (I := I) (M := M)) (x : M) : Prop :=
  g.inner x (v x) (v x) = 1 ∧
    (∀ i, g.inner x (Y i x) (v x) = 0) ∧
    ∀ i j, g.inner x (Y i x) (Y j x) = if i = j then 1 else 0

/-- The synchronous horizontal gauge: the horizontal part of each frame
derivative vanishes, leaving exactly the normal second-fundamental term. -/
def SynchronousHorizontalAlongAt (g : SmoothRiemannianMetric I M)
    (X v : SmoothTangentField (I := I) (M := M))
    (Y : Fin 3 → SmoothTangentField (I := I) (M := M)) (x : M) : Prop :=
  ∀ i, metricCov g (fun y => Y i y) x (X x) =
    (-g.inner x (Y i x) (metricCov g (fun y => v y) x (X x))) • v x

theorem horizontalHodgeSectionalMatrix_derivative_bound
    (g : SmoothRiemannianMetric I M) (X v : SmoothTangentField (I := I) (M := M))
    (Y : Fin 3 → SmoothTangentField (I := I) (M := M)) (x : M)
    (hframe : HorizontalOrthonormalFrameAt g v Y x)
    (hsync : SynchronousHorizontalAlongAt g X v Y x)
    (hX : tangentMetricNorm g x (X x) ≤ 1) (i j : Fin 3) :
    |mvfderiv (I := I) (fun y => horizontalHodgeSectionalMatrix g Y y i j) x (X x)| ≤
      curvDerivNorm 1 g x + 4 * curvDerivNorm 0 g x *
        tangentMetricNorm g x (metricCov g (fun y => v y) x (X x)) := by
  let Y4 : Fin 4 → SmoothTangentField (I := I) (M := M) :=
    ![Y (horizontalHodgePair i).1, Y (horizontalHodgePair i).2,
      Y (horizontalHodgePair j).2, Y (horizontalHodgePair j).1]
  have hunit (k : Fin 3) : tangentMetricNorm g x (Y k x) = 1 := by
    dsimp only [tangentMetricNorm]
    rw [hframe.2.2 k k, ite_eq_left rfl, Real.sqrt_one]
  have hder (k : Fin 3) : tangentMetricNorm g x
      (metricCov g (fun y => Y k y) x (X x)) ≤
      tangentMetricNorm g x (metricCov g (fun y => v y) x (X x)) := by
    rw [hsync k]
    dsimp only [tangentMetricNorm]
    rw [Riemannian.sqrt_inner_smul, hframe.1, Real.sqrt_one, mul_one, abs_neg]
    have hh := Riemannian.abs_inner_le_sqrt_mul_sqrt g x (Y k x)
      (metricCov g (fun y => v y) x (X x))
    change |g.inner x (Y k x) _| ≤ tangentMetricNorm g x (Y k x) * _ at hh
    rwa [hunit k, one_mul] at hh
  apply curvatureEvaluation_derivative_bound g X Y4 x (Real.sqrt_nonneg _) hX
  · intro k; fin_cases k <;> exact (hunit _).le
  · intro k; fin_cases k <;> exact hder _

/-- Entrywise directional convergence of the actual Hodge sectional matrix.
The radial field derivative and ambient curvature jets, rather than a
derivative of the matrix itself, are the convergence hypotheses. -/
theorem horizontalHodgeSectionalMatrix_derivative_tendsto_zero
    (g : ℕ → SmoothRiemannianMetric I M)
    (X v : ℕ → SmoothTangentField (I := I) (M := M))
    (Y : ℕ → Fin 3 → SmoothTangentField (I := I) (M := M)) (x : ℕ → M)
    (hframe : ∀ n, HorizontalOrthonormalFrameAt (g n) (v n) (Y n) (x n))
    (hsync : ∀ n, SynchronousHorizontalAlongAt (g n) (X n) (v n) (Y n) (x n))
    (hX : ∀ n, tangentMetricNorm (g n) (x n) (X n (x n)) ≤ 1)
    {B : ℝ} (hB : ∀ n, curvDerivNorm 0 (g n) (x n) ≤ B)
    (hjet : Tendsto (fun n => curvDerivNorm 1 (g n) (x n)) atTop (𝓝 0))
    (hradial : Tendsto (fun n => tangentMetricNorm (g n) (x n)
      (metricCov (g n) (fun y => v n y) (x n) (X n (x n)))) atTop (𝓝 0))
    (i j : Fin 3) :
    Tendsto (fun n => mvfderiv (I := I)
      (fun y => horizontalHodgeSectionalMatrix (g n) (Y n) y i j) (x n) (X n (x n)))
      atTop (𝓝 0) := by
  have hbound (n : ℕ) := horizontalHodgeSectionalMatrix_derivative_bound
    (g n) (X n) (v n) (Y n) (x n) (hframe n) (hsync n) (hX n) i j
  have hle (n : ℕ) : |mvfderiv (I := I)
      (fun y => horizontalHodgeSectionalMatrix (g n) (Y n) y i j) (x n) (X n (x n))| ≤
      curvDerivNorm 1 (g n) (x n) + 4 * B * tangentMetricNorm (g n) (x n)
        (metricCov (g n) (fun y => v n y) (x n) (X n (x n))) := by
    apply (hbound n).trans
    apply add_le_add (le_refl _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB n) (by norm_num))
      (Real.sqrt_nonneg _)
  have hh := hjet.add (hradial.const_mul (4*B))
  simp only [mul_zero, add_zero] at hh
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact squeeze_zero (fun _ => abs_nonneg _) hle hh

/-- Smoothness follows from evaluating the genuine smooth curvature tensor
on the supplied smooth frame. -/
theorem horizontalHodgeSectionalMatrix_contMDiffAt
    (g : SmoothRiemannianMetric I M)
    (Y : Fin 3 → SmoothTangentField (I := I) (M := M)) (x : M) :
    ContMDiffAt I 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ) ∞
      (horizontalHodgeSectionalMatrix g Y) x := by
  let ofCoefficients : (Fin 3 → Fin 3 → ℝ) →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.of
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  apply ofCoefficients.contDiff.contMDiff.contMDiffAt.comp x
  apply contMDiffAt_pi_space.mpr
  intro i
  apply contMDiffAt_pi_space.mpr
  intro j
  exact tensor0SField_eval_smooth_slots_contMDiffAt (metricRm04 g)
    ![Y (horizontalHodgePair i).1, Y (horizontalHodgePair i).2,
      Y (horizontalHodgePair j).2, Y (horizontalHodgePair j).1] x

/-- The derivative matrix consists of the directional derivatives of its
entries. This identity uses the manifold derivative, with a moving basepoint. -/
theorem horizontalHodgeSectionalMatrix_derivative_apply
    (g : SmoothRiemannianMetric I M)
    (Y : Fin 3 → SmoothTangentField (I := I) (M := M)) (x : M)
    (w : TangentSpace I x) (i j : Fin 3) :
    mvfderiv (I := I) (horizontalHodgeSectionalMatrix g Y) x w i j =
      mvfderiv (I := I) (fun y => horizontalHodgeSectionalMatrix g Y y i j) x w := by
  let e : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A => A i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have h := mvfderiv_comp_apply (f := horizontalHodgeSectionalMatrix g Y)
    (g := e) x e.mdifferentiableAt
    ((horizontalHodgeSectionalMatrix_contMDiffAt g Y x).mdifferentiableAt (by simp)) w
  rw [mvfderiv_eq_fderiv, e.fderiv] at h
  exact h.symm

/-- Matrix-valued version of the entrywise geometric estimate. -/
theorem horizontalHodgeSectionalMatrix_derivative_matrix_tendsto_zero
    (g : ℕ → SmoothRiemannianMetric I M)
    (X v : ℕ → SmoothTangentField (I := I) (M := M))
    (Y : ℕ → Fin 3 → SmoothTangentField (I := I) (M := M)) (x : ℕ → M)
    (hframe : ∀ n, HorizontalOrthonormalFrameAt (g n) (v n) (Y n) (x n))
    (hsync : ∀ n, SynchronousHorizontalAlongAt (g n) (X n) (v n) (Y n) (x n))
    (hX : ∀ n, tangentMetricNorm (g n) (x n) (X n (x n)) ≤ 1)
    {B : ℝ} (hB : ∀ n, curvDerivNorm 0 (g n) (x n) ≤ B)
    (hjet : Tendsto (fun n => curvDerivNorm 1 (g n) (x n)) atTop (𝓝 0))
    (hradial : Tendsto (fun n => tangentMetricNorm (g n) (x n)
      (metricCov (g n) (fun y => v n y) (x n) (X n (x n)))) atTop (𝓝 0)) :
    Tendsto (fun n => mvfderiv (I := I)
      (horizontalHodgeSectionalMatrix (g n) (Y n)) (x n) (X n (x n))) atTop (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  simp_rw [horizontalHodgeSectionalMatrix_derivative_apply]
  exact horizontalHodgeSectionalMatrix_derivative_tendsto_zero
    g X v Y x hframe hsync hX hB hjet hradial i j

end RicciFlow.VolumeDichotomy
