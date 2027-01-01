import Continuation.SignatureCurvatureOperator.OrthonormalContraction
import Continuation.SignatureCurvaturePotential.Freeze

/-! Intrinsic inner-product formula for the original two-form curvature operator. -/

noncomputable section
open Bundle DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem sum_fin_two_fun {Idx : Type*} [Fintype Idx]
    {α : Type*} [AddCommMonoid α]
    (F : (Fin 2 -> Idx) -> α) :
    (∑ I0 : Fin 2 -> Idx, F I0) =
      ∑ i : Idx, ∑ j : Idx, F (fun a : Fin 2 => if a = 0 then i else j) := by
  classical
  rw [Fintype.sum_equiv (finTwoArrowEquiv Idx) F
    (fun p : Idx × Idx => F (fun a : Fin 2 => if a = 0 then p.1 else p.2))]
  · rw [Fintype.sum_prod_type]
  · intro I0
    congr
    funext a
    fin_cases a <;> simp [finTwoArrowEquiv]

/-- The original curvature endomorphism evaluated on two vectors is the original
ordered tensor inner product with the frozen curvature tail, with factor `-1/2`. -/
theorem curvatureOperatorEndomorphismAt_apply_inner0S
    (g : SmoothRiemannianMetric I M) (x : M)
    (A : algebraicCurvatureTensorSubmodule (I := I) x)
    (a : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (v w : TangentSpace I x) :
    curvatureOperatorEndomorphismAt g x A a ![v,w] =
      (-1 / 2 : ℝ) * inner0S g x 2
        (freezeFirstTwo0S (A : Tensor0SSpace 4 I x) ![v,w]) (twoFormTensorAt a) := by
  classical
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp b.orthonormal
  rw [curvatureOperatorEndomorphismAt_apply_orthonormal g x b.toBasis hb,
    inner0S_eq_sum_orthonormalBasis g x 2 b.toBasis hb, sum_fin_two_fun]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hvec : (fun q : Fin 2 => b (if q = 0 then i else j)) = vec2 (b i) (b j) := by
    funext q
    fin_cases q <;> rfl
  change _ = freezeFirstTwo0S (A : Tensor0SSpace 4 I x) ![v,w]
    (fun q => b (if q = 0 then i else j)) * a (fun q => b (if q = 0 then i else j))
  rw [hvec, freezeFirstTwo0S_apply]
  have hslots : metricTraceInput (b i) (b j) ![v,w] = ![b i,b j,v,w] := by
    funext q
    fin_cases q <;> rfl
  have hpair : vec2 (b i) (b j) = ![b i,b j] := by
    funext q
    fin_cases q <;> rfl
  rw [hslots, hpair]
  rfl

end DifferentialGeometry.Geometry.Curvature
