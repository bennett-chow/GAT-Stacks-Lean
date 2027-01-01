/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.RankOneNativeMaximum
import RicciFlow.VolumeDichotomy.ScalarWorldlineControl
import DifferentialGeometry.Geometry.Curvature.DimensionThree.ScalarPositivity
import DifferentialGeometry.Geometry.Curvature.Bounds.RicciUpper
import DifferentialGeometry.Geometry.Curvature.Coordinates.RiemannTensorBridge

/-! # Rank-one backwards propagation in a genuine native local flow

Hamilton rank spreading gives rank at most one. Positivity at the terminal
slice and the actual scalar ODE exclude scalar zeros and hence rank zero earlier.
No completeness, scalar upper bound or ordinary global flow is assumed.
-/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [ConnectedSpace M]

/-- Terminal rank one propagates to every point of an earlier slice of an actual
native local Ricci flow, and the actual scalar there is strictly positive. -/
theorem nativeWorldline_rank_one_earlier_slice
    {g : ℝ → SmoothRiemannianMetric I M} {T : Set ℝ}
    (hg : RicciFlow.Geometry.IsRicciFlowOn g T) (hdim : Module.finrank ℝ E = 3)
    {a b s t C : ℝ} (hab : a < b) (houter : Icc a b ⊆ T)
    (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) (hst : s < t) (hC : 0 ≤ C)
    (hcone : ∀ r ∈ Icc s t, ∀ x,
      metricAlgebraicCurvatureTensorAt (g r) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (hc : ∀ x, ContinuousOn (fun r => metricScalarAt (g r) x) (Icc s t))
    (hd : ∀ x r, r ∈ Ioo s t →
      DifferentiableAt ℝ (fun v => metricScalarAt (g v) x) r ∧
      |deriv (fun v => metricScalarAt (g v) x) r| ≤ C * metricScalarAt (g r) x ^ 2)
    (y₀ : M) (hrank : nativeMetricCurvatureRank (g t) y₀ = 1) :
    ∀ x, nativeMetricCurvatureRank (g s) x = 1 ∧ 0 < metricScalarAt (g s) x := by
  intro x
  have hle := nativeWorldline_curvature_rank_le hg hdim hab houter hs ht hst hcone x y₀
  rw [hrank] at hle
  have htx :=
    (nativeWorldline_curvature_rank_eq hg hdim hab houter hs ht hst hcone x y₀).trans hrank
  have htpos := metricScalarAt_pos_of_mem_nonnegativeCone_of_curvatureOperator_rank_one
    hdim (g t) x (hcone t (right_mem_Icc.mpr hst.le) x) htx
  have hnonneg : ∀ r ∈ Icc s t, 0 ≤ metricScalarAt (g r) x :=
    fun r hr => metricScalarAt_nonnegative_of_curvatureOperator_nonnegative (g r) x (hcone r hr x)
  have hzero := scalar_worldline_zero_iff hst.le hC (hc x) hnonneg (hd x)
  have hsne : metricScalarAt (g s) x ≠ 0 := fun hz => htpos.ne' (hzero.mp hz)
  have hspos : 0 < metricScalarAt (g s) x :=
    lt_of_le_of_ne (hnonneg s (left_mem_Icc.mpr hst.le)) hsne.symm
  refine ⟨?_,hspos⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with hz | ho
  · have hmrank : metricCurvatureOperatorRankAt (g s) x hdim = 0 := by
      exact (metricCurvatureOperatorRankAt_eq_curvatureOperatorImageAt_finrank
        (g s) x hdim).trans hz
    have hrm := (metricCurvatureOperatorRankAt_eq_zero_iff (g s) x hdim).mp hmrank
    exact False.elim (hsne (metricScalarAt_eq_zero_of_metricRm04At_eq_zero (g s) x hrm))
  · exact ho

end RicciFlow.VolumeDichotomy
