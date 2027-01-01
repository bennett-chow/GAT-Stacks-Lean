import IndexTheory.Analysis.OneFormHeatKernelSmoothness
import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Tactic.Linter

/-! # Joint continuity of positive-time smoothing and its chart derivatives -/
noncomputable section
open Bundle Manifold Set Filter Topology DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorMetric
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff
namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)

private theorem heat_chart_sub (t : ℝ) (ht : 0 < t) (α : M)
    (J : Fin 1 → Fin (Module.finrank ℝ E))
    (f h : (tensorL2AlternatingProjection g 1).range) :
    tensorComponentEuclideanChart g 0 1
      (smoothFormToTensor g (smoothOneFormHeatSemigroup g o t ht (f - h))) α Fin.elim0 J =
    tensorComponentEuclideanChart g 0 1
      (smoothFormToTensor g (smoothOneFormHeatSemigroup g o t ht f)) α Fin.elim0 J -
    tensorComponentEuclideanChart g 0 1
      (smoothFormToTensor g (smoothOneFormHeatSemigroup g o t ht h)) α Fin.elim0 J := by
  rw [map_sub, map_sub]
  funext x
  dsimp only [tensorComponentEuclideanChart, Function.comp_apply, Pi.sub_apply]
  rw [sub_eq_add_neg, ← neg_one_smul ℝ
    (smoothFormToTensor g (smoothOneFormHeatSemigroup g o t ht h)),
    tensorChartComponentRaw_add, tensorChartComponentRaw_smul, neg_one_smul]
  rfl

/-- At a fixed positive time, every local spatial jet of the heat smoothing
operator is jointly continuous in the alternating L² input and the chart point.
The bound used for this assertion is uniform on each compact chart subset. -/
theorem continuousOn_oneFormHeat_chartDerivative_input
    (α : M) (J : Fin 1 → Fin (Module.finrank ℝ E)) (m : ℕ)
    (t : ℝ) (ht : 0 < t)
    {K : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} (hK : IsCompact K)
    (hKsub : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ContinuousOn (fun q : (tensorL2AlternatingProjection g 1).range ×
        EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
      iteratedFDeriv ℝ m (tensorComponentEuclideanChart g 0 1
        (smoothFormToTensor g (smoothOneFormHeatSemigroup g o t ht q.1))
        α Fin.elim0 J) q.2) (univ ×ˢ K) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  obtain ⟨C, hC, hbound⟩ := exists_oneFormHeat_chartDerivative_bound g o α J m t ht hK hKsub
  let F := fun f : (tensorL2AlternatingProjection g 1).range =>
    tensorComponentEuclideanChart g 0 1
      (smoothFormToTensor g (smoothOneFormHeatSemigroup g o t ht f)) α Fin.elim0 J
  have hs (f : (tensorL2AlternatingProjection g 1).range) :
      ContDiffOn ℝ ∞ (F f) (chartTargetEuclid (I := I) (M := M) α) :=
    rawPullR_contDiffOn g 0 1 _ α Fin.elim0 J
  refine continuousOn_prod_of_continuousOn_lipschitzOnWith _ ⟨C, hC⟩ ?_ ?_
  · intro f _
    exact (ContinuousOn.continuousOn_iteratedFDeriv (hs f)
      (chartTargetEuclid_isOpen α) (by exact_mod_cast le_top)).mono hKsub
  · intro x hx
    apply LipschitzOnWith.of_dist_le_mul
    intro f _ h _
    rw [dist_eq_norm, dist_eq_norm]
    change ‖iteratedFDeriv ℝ m (F f) x - iteratedFDeriv ℝ m (F h) x‖ ≤ C * ‖f - h‖
    have he : iteratedFDeriv ℝ m (F (f - h)) x =
        iteratedFDeriv ℝ m (F f) x - iteratedFDeriv ℝ m (F h) x := by
      rw [show F (f - h) = F f - F h from heat_chart_sub g o t ht α J f h]
      exact iteratedFDeriv_sub_apply
        (((hs f).contDiffAt ((chartTargetEuclid_isOpen α).mem_nhds (hKsub hx))).of_le
          (by exact_mod_cast le_top))
        (((hs h).contDiffAt ((chartTargetEuclid_isOpen α).mem_nhds (hKsub hx))).of_le
          (by exact_mod_cast le_top))
    rw [← he]
    exact hbound (f - h) x hx

end IndexTheory.Analysis
