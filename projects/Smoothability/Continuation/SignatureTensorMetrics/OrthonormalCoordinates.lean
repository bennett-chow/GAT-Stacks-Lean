import Continuation.SignatureTensorMetrics.TensorMetric
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-! Orthonormal coordinate contractions for the original tensor metric in every degree. -/

noncomputable section
open Bundle
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The original tensor metric is the full ordered coordinate contraction in an orthonormal basis.
This includes degree zero and a zero-dimensional tangent fiber. -/
theorem inner0S_eq_sum_orthonormalBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (x : M) (s : ℕ)
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (A B : Tensor0SSpace s I x) :
    inner0S g x s A B = ∑ v : Fin s → ι, A (fun a => b (v a)) * B (fun a => b (v a)) := by
  classical
  have hinv : MetricInverseInBasis g x b (fun i j => if i = j then 1 else 0) := by
    intro i j
    constructor <;> simp [hb]
  rw [inner0S_eq_coord g x s b _ hinv]
  simp [coordInner0S, Fintype.prod_boole, ← funext_iff, ite_mul, tensor0SComponent]

/-- Squared norm in the original tensor metric is the ordered sum of squared components. -/
theorem normSq0S_eq_sum_sq_orthonormalBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (x : M) (s : ℕ)
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (A : Tensor0SSpace s I x) :
    normSq0S g x s A = ∑ v : Fin s → ι, A (fun a => b (v a)) ^ 2 := by
  simpa only [normSq0S, pow_two] using inner0S_eq_sum_orthonormalBasis g x s b hb A A

/-- Permuting all tensor slots preserves the original tensor inner product. -/
theorem inner0S_domDomCongr (g : SmoothRiemannianMetric I M) (x : M) {s s' : ℕ}
    (e : Fin s ≃ Fin s') (A B : Tensor0SSpace s I x) :
    inner0S g x s' (A.domDomCongr e) (B.domDomCongr e) = inner0S g x s A B := by
  classical
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp b.orthonormal
  rw [inner0S_eq_sum_orthonormalBasis g x s' b.toBasis hb,
    inner0S_eq_sum_orthonormalBasis g x s b.toBasis hb]
  refine Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl _)) _ _ ?_
  intro v
  simp only [Tensor0SSpace.domDomCongr_apply, Equiv.arrowCongr_apply, Equiv.symm_symm,
    Equiv.coe_refl, Function.comp, id_eq]

end DifferentialGeometry.Tensor0SBundle
