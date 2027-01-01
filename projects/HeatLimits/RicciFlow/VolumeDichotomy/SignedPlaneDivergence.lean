import RicciFlow.VolumeDichotomy.SignedBandRadialBounds
import RicciFlow.VolumeDichotomy.SignedDivergence
import DifferentialGeometry.Geometry.Connection.LeviCivita.Curvature.Sections

/-! # Differential Bianchi cancellation for the horizontal Hodge operator

Source: `VolumeDichotomy02.tex`, §4, equation `eq:signed-projection`.
Differential Bianchi: *Lectures on Differential Geometry* (GSM245),
`tex/chow-lecture07.tex`, proposition containing `eq: Second Bianchi identity`
and its connection/Jacobi-identity proof.
The cancellation below uses the ambient differential Bianchi identity with all
three cyclic indices in the horizontal three-plane. Thus the principal part of
the divergence of the horizontal Hodge curvature vanishes exactly. Derivatives
of the normal and the zero-extension projector must still be included when
passing from this principal jet to the divergence of the actual field.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- The actual ambient curvature first jet, with its four curvature slots
converted by the cyclic three-dimensional Hodge pairs. This is the principal
part only: differentiating the plane contributes additional normal terms. -/
def horizontalHodgePrincipalJet (g : SmoothRiemannianMetric I M) (x : M)
    (b : Fin 3 → TangentSpace I x) (X : TangentSpace I x) (i j : Fin 3) : ℝ :=
  metricNabla0S g (metricRm04 g) x
    ![X, b (horizontalHodgePair i).1, b (horizontalHodgePair i).2,
      b (horizontalHodgePair j).2, b (horizontalHodgePair j).1]

/-- The principal horizontal divergence is identically zero, directly from
ambient differential Bianchi. No curvature bounds, soliton equation, frame
orthonormality, orientation choice, or radial curvature decay are required. -/
theorem horizontalHodgePrincipalJet_divergence_zero
    (g : SmoothRiemannianMetric I M) (x : M)
    (b : Fin 3 → TangentSpace I x) (j : Fin 3) :
    (∑ i : Fin 3, horizontalHodgePrincipalJet g x b (b i) i j) = 0 := by
  have hb := levi_civita_second_bianchi g (x := x)
    (b 0) (b 1) (b 2)
    (b (horizontalHodgePair j).2) (b (horizontalHodgePair j).1)
  change metricNabla0S g (metricRm04 g) x
      (vec5 (b 0) (b 1) (b 2) (b (horizontalHodgePair j).2)
        (b (horizontalHodgePair j).1)) +
    metricNabla0S g (metricRm04 g) x
      (vec5 (b 1) (b 2) (b 0) (b (horizontalHodgePair j).2)
        (b (horizontalHodgePair j).1)) +
    metricNabla0S g (metricRm04 g) x
      (vec5 (b 2) (b 0) (b 1) (b (horizontalHodgePair j).2)
        (b (horizontalHodgePair j).1)) = 0 at hb
  have hvec (A B C D F : TangentSpace I x) :
      vec5 A B C D F = ![A,B,C,D,F] := by
    funext k; fin_cases k <;> rfl
  simp_rw [hvec] at hb
  simpa [Fin.sum_univ_three, horizontalHodgePrincipalJet, horizontalHodgePair] using hb

end RicciFlow.VolumeDichotomy

namespace RicciFlow.VolumeDichotomy

/-- Scalar contraction estimate for the finite normal-slot errors. The
geometric application has four slots and uses Cauchy--Schwarz for `a`. -/
theorem finite_normal_slot_error_bound {n : ℕ} (a r : Fin n → ℝ)
    {A K : ℝ} (hA : 0 ≤ A) (_hK : 0 ≤ K)
    (ha : ∀ i, |a i| ≤ A) (hr : ∀ i, |r i| ≤ K) :
    |∑ i, a i * r i| ≤ n * A * K := by
  calc
    _ ≤ ∑ i, |a i * r i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, A * K := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (ha i) (hr i) (abs_nonneg _) hA
    _ = _ := by simp; ring

end RicciFlow.VolumeDichotomy
