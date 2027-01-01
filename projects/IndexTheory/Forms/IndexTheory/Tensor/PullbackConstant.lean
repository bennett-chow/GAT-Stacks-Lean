import DifferentialGeometry.Tensor.Exterior.Pullback

/-! # Constant maps pull positive-degree forms back to zero -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
namespace DifferentialGeometry.DifferentialForm
variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {k : ℕ}

/-- Positive-degree forms vanish after pullback by a constant map. -/
theorem pullback_const (c : N) (α : DifferentialForm J N (k+1)) :
    pullback (IM := I) (fun _ : M => c) contMDiff_const α = 0 := by
  ext x v
  rw [pullback_apply,mfderiv_const]
  change α c (fun _ => 0) = 0
  exact (α c).toAlternatingMap.map_coord_zero (i := (0 : Fin (k+1))) rfl

end DifferentialGeometry.DifferentialForm
