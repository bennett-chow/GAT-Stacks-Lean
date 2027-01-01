/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/

import DifferentialGeometry.Geometry.Operator.WeightedLaplacianTensorNorm
import DifferentialGeometry.Geometry.Operator.OrthonormalTrace
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Algebra

/-! # The squared-norm form of Kato's inequality

The proof sums the differentiated squared norm in a metric-orthonormal basis.
It applies also at the zeros of the tensor.
-/

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
namespace BryantBlueprint

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
local notation "CovField" => Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (n := ∞)

/-- Squared Hilbert–Schmidt norm of a smooth covariant tensor as a smooth scalar. -/
def tensorSquare (g : SmoothRiemannianMetric I M) {s : ℕ} (A : CovField s) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x => normSq0S g x s (A x), normSq0S_smooth g A⟩

/-- The square of the differential of `|A|²` is bounded by `4 |A|² |∇A|²`. -/
theorem grad_tensorSquare_sq_le (g : SmoothRiemannianMetric I M) {s : ℕ} (A : CovField s)
    (x : M) :
    g.inner x (gradFun g (tensorSquare g A) x) (gradFun g (tensorSquare g A) x) ≤
      4 * normSq0S g x (s+1) (covStep g s A x) * tensorSquare g A x := by
  classical
  obtain ⟨e, he⟩ := Tensor0SBundle.exists_orthonormal_basis g x
  let q := tensorSquare g A
  let dA := covStep g s A
  let Z i := tensor0SCurry (I := I) s x (dA x) (e i)
  have hm : IsMetricCompatible (I := I) (LeviCivita g) g :=
    leviCivitaConnectionOfMetric_isMetricCompatible g
  have hn : TotalNabla0SRealizes (I := I) s (LeviCivita g) A dA :=
    totalNabla0S_realizes (I := I) s (LeviCivita g) A _
  have hd i : mvfderiv I q x (e i) = 2 * inner0S g x s (Z i) (A x) := by
    have h := du_norm0S (LeviCivita g) g hm A dA hn (duSec q q.contMDiff)
      (duSec_realizes (q : M → ℝ) q.contMDiff) (e i)
    rwa [duSec_apply, differential1FormFun_apply_eq_mvfderiv] at h
  rw [inner_gradFun_self_eq_sum_sq g (tensorSquare g A) x e he]
  calc
    _ ≤ ∑ i, 4 * normSq0S g x s (Z i) * q x := by
      apply Finset.sum_le_sum
      intro i _
      change (mvfderiv I q x (e i)) ^ 2 ≤ _
      rw [hd]
      change (2 * _) ^ 2 ≤ 4 * _ * normSq0S g x s (A x)
      nlinarith only [inner0S_sq_le_mul g x s (Z i) (A x)]
    _ = _ := by
      rw [← Finset.sum_mul, ← Finset.mul_sum,
        normSq0S_curry_sum g x s e (metricInverseInBasis_of_orthonormal g e he)]

end BryantBlueprint
