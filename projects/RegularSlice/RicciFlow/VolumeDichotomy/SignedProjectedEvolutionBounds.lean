import RicciFlow.VolumeDichotomy.SignedProjectedEvolutionOperator

/-! Norm estimates for the genuine induced tensor drift commutator. -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [T2Space M] in
private theorem eval_norm_le {s : ℕ} (g : SmoothRiemannianMetric I M)
    (x : M) (A : Tensor0SSpace s I x) (U : Fin s → TangentSpace I x)
    (hU : ∀ i, tangentMetricNorm g x (U i) ≤ 1) :
    |A U| ≤ Real.sqrt (normSq0S g x s A) := by
  apply (abs_apply_le_norm0S g x s A U).trans
  apply (mul_le_mul_of_nonneg_left
    (Finset.prod_le_one₀ (fun _ _ => Real.sqrt_nonneg _) (fun i _ => hU i))
    (Real.sqrt_nonneg _)).trans_eq
  exact mul_one _

omit [T2Space M] in
private theorem eval_update_norm_le {s : ℕ} (g : SmoothRiemannianMetric I M)
    (x : M) (A : Tensor0SSpace s I x) (U : Fin s → TangentSpace I x)
    (hU : ∀ i, tangentMetricNorm g x (U i) ≤ 1)
    (i : Fin s) (Z : TangentSpace I x) {D : ℝ}
    (hZ : tangentMetricNorm g x Z ≤ D) :
    |A (Function.update U i Z)| ≤ Real.sqrt (normSq0S g x s A)*D := by
  classical
  apply (abs_apply_le_norm0S g x s A _).trans
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  calc
    _ ≤ ∏ j : Fin s, if j = i then D else 1 := by
      apply Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _)
      intro j _
      change tangentMetricNorm g x (Function.update U i Z j) ≤ _
      by_cases hji : j = i
      · subst j; simpa only [Function.update_self, ite_true] using hZ
      · simpa only [Function.update_of_ne hji, ite_eq_right hji] using hU j
    _ = D := by simp

omit [T2Space M] in
/-- Pointwise normal-commutator estimate using genuine ambient tensor norms.
The derivative directions comprise the full original orthonormal four-frame. -/
theorem inducedTensorDriftError_abs_le_norms
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (ν : ∀ x : M, TangentSpace I x)
    (A : Tensor0SField (I := I) (M := M) ∞ 4)
    (e : Fin 4 → SmoothTangentField (I := I) (M := M))
    (x : M) (U : Fin 4 → TangentSpace I x)
    (hν : g.inner x (ν x) (ν x) = 1)
    (hU : ∀ i, g.inner x (U i) (U i) = 1)
    (he : ∀ a, g.inner x (e a x) (e a x) = 1)
    {L D K J : ℝ} (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hLap : tangentMetricNorm g x (normalDriftInFrame g f ν e x) ≤ L)
    (hNormal : ∀ a, tangentMetricNorm g x (metricCov g ν x (e a x)) ≤ D)
    (hA : Real.sqrt (normSq0S g x 4 (A x)) ≤ K)
    (hDA : Real.sqrt (normSq0S g x 5 (totalNabla0SFun 4 (metricCov g) A x)) ≤ J) :
    |inducedTensorDriftError g f ν A e x U| ≤ 4*L*K+32*D*J+64*D^2*K := by
  classical
  have hu (i) : tangentMetricNorm g x (U i) ≤ 1 := by simp [tangentMetricNorm,hU]
  have hn : tangentMetricNorm g x (ν x) ≤ 1 := by simp [tangentMetricNorm,hν]
  have hv (a) : tangentMetricNorm g x (e a x) ≤ 1 := by simp [tangentMetricNorm,he]
  have hc (Z : TangentSpace I x) {B : ℝ} (hZ : tangentMetricNorm g x Z ≤ B) (i) :
      |g.inner x (U i) Z| ≤ B := by
    have hh := SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic g x (U i) Z
    simpa [hU i] using hh.trans (by simpa [tangentMetricNorm,hU i] using hZ)
  apply inducedTensorDriftError_abs_le g f ν A e x U hL hD
  · exact hc _ hLap
  · exact fun a => hc _ (hNormal a)
  · intro i
    exact (eval_norm_le g x (A x) _ (fun j => by
      by_cases hji : j=i
      · subst j; simpa using hn
      · simpa [Function.update_of_ne hji] using hu j)).trans hA
  · intro a i
    apply (eval_norm_le g x (totalNabla0SFun 4 (metricCov g) A x) _ _).trans hDA
    intro j
    refine Fin.cases (hv a) (fun k => ?_) j
    by_cases hki : k=i
    · subst k; simpa using hn
    · simpa [Function.update_of_ne hki] using hu k
  · intro a i
    apply (eval_update_norm_le g x (A x) U hu i _ (hNormal a)).trans
    calc
      _ ≤ K*D := mul_le_mul_of_nonneg_right hA hD
      _ = D*K := mul_comm _ _
  · intro i j _
    apply (eval_norm_le g x (A x) _ _).trans hA
    intro k
    by_cases hkj : k=j
    · subst k; simpa using hn
    · by_cases hki : k=i
      · subst k; simpa [Function.update_of_ne hkj] using hn
      · simpa [Function.update_of_ne hkj, Function.update_of_ne hki] using hu k

end RicciFlow.VolumeDichotomy
