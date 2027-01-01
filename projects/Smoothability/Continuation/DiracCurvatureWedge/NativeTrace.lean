import Continuation.DiracCurvatureWedge.NativeForm

/-! Matrix-coordinate evaluation of the original tangent curvature trace four-form. -/
noncomputable section
open Bundle
open scoped Manifold ContDiff Matrix
namespace Smoothability.TangentSpinLift

private theorem trace_in_frame {V n : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype n] [DecidableEq n] (e : (n → ℝ) ≃ₗ[ℝ] V) (T U : V →ₗ[ℝ] V) :
    LinearMap.trace ℝ V (T.comp U) =
      Matrix.trace (LinearMap.toMatrix' (e.symm.toLinearMap.comp (T.comp e.toLinearMap)) *
        LinearMap.toMatrix' (e.symm.toLinearMap.comp (U.comp e.toLinearMap))) := by
  have h (L : (n → ℝ) →ₗ[ℝ] (n → ℝ)) :
      LinearMap.trace ℝ (n → ℝ) L = Matrix.trace (LinearMap.toMatrix' L) := by
    rw [← Matrix.trace_toLin'_eq, Matrix.toLin'_toMatrix']
  calc
    _ = LinearMap.trace ℝ (n → ℝ) (e.symm.conj (T.comp U)) :=
      (LinearMap.trace_conj' (T.comp U) e.symm).symm
    _ = _ := by
      rw [LinearEquiv.conj_comp, h, LinearMap.toMatrix'_comp]
      rfl

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] (s : TangentSpinLift I M)
private local instance smoothTangentConnection :
    CovariantDerivative.ContMDiffCovariantDerivative s.tangentMetricConnection ∞ :=
  s.tangentMetricConnection_contMDiff

/-- In every actual quadratic metric frame the genuine tangent curvature trace
four-form equals one quarter of the original determinant-weighted matrix-product trace. -/
theorem tangentCurvatureTraceFourForm_apply_frame (x : M)
    (e : (TauCeti.realCliffordForm 4 0).IsometryEquiv
      ((s.metric.inner x).toBilinForm.toQuadraticMap)) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    let A := fun r t : Fin 4 => LinearMap.toMatrix' (e.symm.toLinearMap.comp
      ((s.tangentMetricConnection.curvatureTensor x
        (e (Pi.single r 1)) (e (Pi.single t 1))).comp e.toLinearMap))
    s.tangentCurvatureTraceFourForm x (fun i => e (Pi.single i 1)) =
      (1 / 4 : ℝ) * ∑ k : Fin 4, ∑ l : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
        Matrix.trace (A i j * A k l) *
          Matrix.det ![Pi.single i 1, Pi.single j 1, Pi.single k 1, Pi.single l 1] := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  dsimp only
  rw [s.tangentCurvatureTraceFourForm_apply]
  apply congrArg ((1 / 4 : ℝ) * ·)
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [trace_in_frame e.toLinearEquiv]
  rfl

end Smoothability.TangentSpinLift
