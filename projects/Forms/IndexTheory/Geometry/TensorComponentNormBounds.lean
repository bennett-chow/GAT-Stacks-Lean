import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetric
import Mathlib.Tactic

/-! # Tensor norm bounds in a fixed coordinate frame

The finite contraction estimate generalizes the pinned DifferentialGeometry
`MetricJet.CurvatureFromJet` private four-slot estimate to every tensor order,
using the original actual inverse-metric coordinate norm identity.
-/
set_option autoImplicit false
noncomputable section
open Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A finite coordinate bound and an actual inverse-metric bound control the
intrinsic squared norm of a covariant tensor of any prescribed order. -/
theorem normSq0S_le_of_component_bounds
    (g : SmoothRiemannianMetric I M) (x : M) (s : ℕ)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x)) (gInv : ι → ι → ℝ)
    (hinv : MetricInverseInBasis g x b gInv) (T : Tensor0SSpace s I x)
    {K A : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hInv : ∀ i j, |gInv i j| ≤ K)
    (hT : ∀ v : Fin s → ι, |T (fun a => b (v a))| ≤ A) :
    normSq0S g x s T ≤ (Fintype.card ι : ℝ) ^ s *
      ((Fintype.card ι : ℝ) ^ s * (K ^ s * A ^ 2)) := by
  classical
  rw [normSq0S_eq_coord g x s b gInv hinv]
  have hp (v w : Fin s → ι) : |∏ a, gInv (v a) (w a)| ≤ K ^ s := by
    rw [Finset.abs_prod]
    calc
      (∏ a, |gInv (v a) (w a)|) ≤ ∏ _a : Fin s, K :=
        Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun a _ => hInv _ _)
      _ = K ^ s := by simp
  have ht (v w : Fin s → ι) :
      (∏ a, gInv (v a) (w a)) * T (fun a => b (v a)) *
        T (fun a => b (w a)) ≤ K ^ s * A ^ 2 := by
    calc
      _ ≤ |(∏ a, gInv (v a) (w a)) * T (fun a => b (v a)) *
        T (fun a => b (w a))| := le_abs_self _
      _ = |∏ a, gInv (v a) (w a)| * |T (fun a => b (v a))| *
        |T (fun a => b (w a))| := by rw [abs_mul,abs_mul]
      _ ≤ (K ^ s * A) * A := mul_le_mul
        (mul_le_mul (hp v w) (hT v) (abs_nonneg _) (pow_nonneg hK _))
        (hT w) (abs_nonneg _) (mul_nonneg (pow_nonneg hK _) hA)
      _ = K ^ s * A ^ 2 := by ring
  calc
    _ = ∑ v : Fin s → ι, ∑ w : Fin s → ι,
        (∏ a, gInv (v a) (w a)) * T (fun a => b (v a)) *
          T (fun a => b (w a)) := by
      simp only [coordInner0S,tensor0SComponent_apply]
    _ ≤ ∑ _v : Fin s → ι, ∑ _w : Fin s → ι, K ^ s * A ^ 2 :=
      Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun w _ => ht v w
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]

end IndexTheory
