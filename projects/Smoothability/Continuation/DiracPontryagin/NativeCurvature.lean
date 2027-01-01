import Continuation.DiracPontryagin.LeviCivitaCurvature
import Continuation.DiracCurvatureWedge.NativeForm

/-! Exact original tangent-curvature and permutation-sum comparisons. -/
noncomputable section
open Bundle DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
namespace Smoothability.TangentSpinLift
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] (s : TangentSpinLift I M)

private local instance smoothTangentConnection :
    CovariantDerivative.ContMDiffCovariantDerivative s.tangentMetricConnection ∞ :=
  s.tangentMetricConnection_contMDiff

/-- The original finite-basis Levi-Civita curvature agrees with the original
tangent Spin metric connection, on every ordered triple of tangent vectors. -/
theorem riemannOp_LeviCivita_metric_eq [BoundarylessManifold I M]
    (x : M) (u v w : TangentSpace I x) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    riemannOp (LeviCivita s.metric) x u v w =
      s.tangentMetricConnection.curvatureTensor x u v w := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  exact riemannOp_LeviCivita_eq_curvatureTensor s.metric x u v w

/-- Evaluation by the raw alternating sum, including the two input factorials. -/
theorem tangentCurvatureTraceFourForm_apply_perm (x : M)
    (v : Fin 4 → TangentSpace I x) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    s.tangentCurvatureTraceFourForm x v = (1 / 4 : ℝ) *
      ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) *
        LinearMap.trace ℝ (TangentSpace I x)
          ((s.tangentMetricConnection.curvatureTensor x (v (σ 0)) (v (σ 1))).comp
            (s.tangentMetricConnection.curvatureTensor x (v (σ 2)) (v (σ 3)))) := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  rw [tangentCurvatureTraceFourForm, ContinuousAlternatingMap.pairedWedge_apply]
  norm_num only [show ((2 : ℕ).factorial : ℝ) = 2 from by norm_num,
    show (2 : ℝ) * 2 = 4 from by norm_num, one_div, smul_eq_mul]
  apply congrArg ((1 / 4 : ℝ) * ·)
  apply Finset.sum_congr rfl
  intro σ _
  rw [Units.smul_def, zsmul_eq_mul]
  rfl

end Smoothability.TangentSpinLift
