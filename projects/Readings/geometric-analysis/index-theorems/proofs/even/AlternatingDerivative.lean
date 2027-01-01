import Jet
import Mathlib.GroupTheory.Perm.Fin

/-! From the directional product rule to a single signed sum. -/
noncomputable section
open Bundle Manifold Module DifferentialGeometry
open DifferentialGeometry.MetricUnitTangent
open scoped Manifold ContDiff BigOperators
namespace IndexTheory.EvenRank
open Equiv.Perm

theorem sum_omissions {n : ℕ} [NeZero n] {V : Type*} (c : ℝ)
    (X : Fin (n+1) → V) (R : V → (Fin n → V) → ℝ) :
    (∑ i : Fin (n+1), (-1 : ℤ)^i.val • (c *
      ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • R (X i) ((i.removeNth X) ∘ σ))) =
    c * ∑ τ : Equiv.Perm (Fin (n+1)), Equiv.Perm.sign τ •
      R (X (τ 0)) (fun j => X (τ j.succ)) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    rw [← Equiv.sum_comp (decomposeFin' (n := n)).symm, Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_smul_comm, Finset.smul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro σ _
    rw [decomposeFin'_symm, sign_decomposeFin'Symm, decomposeFin'Symm_zero]
    simp only [decomposeFin'Symm_succ, Units.smul_def, mul_smul]
    rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
local notation "SFiber" => (Fin (finrank ℝ (E × E) - finrank ℝ ℝ) → ℝ)
theorem numerator_alt {n : ℕ} [NeZero n] (k : ℕ) (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M (n+1)) (p : MetricUnitTangent g)
    (X : Fin (n+1) → SFiber) :
    DifferentialForm.exteriorDerivative (numerator k g o) p X =
    (1 / (2^k : ℝ)) * ∑ τ : Equiv.Perm (Fin (n+1)), Equiv.Perm.sign τ •
      productRule k g o p (X (τ 0)) (fun j => X (τ j.succ)) :=
  (numerator_derivative k g o p X).trans (sum_omissions _ X (productRule k g o p))

end IndexTheory.EvenRank
