/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.InitialCovariantClosure
import RicciFlow.VolumeDichotomy.InitialNullityLine
import RicciFlow.VolumeDichotomy.ParallelLineCovariant
import RicciFlow.VolumeDichotomy.NullLineKernelParallel
import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.CurvatureKernel

/-! The actual initial curvature kernel is parallel in a fixed rank-one
three-dimensional smooth flow, with no completeness hypothesis at later times. -/
noncomputable section
open Bundle Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Hamilton's positive-time parallelism closes at the initial slice because
rank stays one there. All bundles and connections are on this same manifold;
no identification of kernels in different spacetime charts is assumed. -/
theorem nativeWorldline_curvature_kernel_parallel_at_initial
    {g : ℝ → SmoothRiemannianMetric I M} {T : Set ℝ}
    (hg : RicciFlow.Geometry.IsRicciFlowOn g T) (hdim : Module.finrank ℝ E = 3)
    {a b : ℝ} (hab : a < b) (houter : Icc a b ⊆ T)
    (hcone : ∀ t ∈ Icc a b, ∀ x,
      metricAlgebraicCurvatureTensorAt (g t) x ∈ algebraicCurvatureOperatorNonnegativeCone)
    (hrank : ∀ t ∈ Icc a b, ∀ x, Module.finrank ℝ
      (curvatureOperatorImageAt (g t) x (metricAlgebraicCurvatureTensorAt (g t) x)) = 1) :
    IsParallelContinuousAlternatingSubmoduleFamily (g a)
      (fun x => curvatureOperatorKernelAt (g a) x (metricAlgebraicCurvatureTensorAt (g a) x)) := by
  let S := nativeWorldlineClosedSolution g a b hab.le
  have hS := nativeWorldlineClosedSolution_isSolutionOn hg hab houter
  have hkernel (t : ℝ) (ht : t ∈ Ioo a b) :
      IsParallelContinuousAlternatingSubmoduleFamily (g t)
        (fun x => curvatureOperatorKernelAt (g t) x
          (metricAlgebraicCurvatureTensorAt (g t) x)) :=
    curvatureOperatorKernelAt_parallel_of_constant_rank S hS hdim ht (Subset.refl _)
      (fun r hr => hcone r (Ioo_subset_Icc_self hr)) 1
      (fun r hr => hrank r (Ioo_subset_Icc_self hr))
  let τ := (a+b)/2
  have hτ : τ ∈ Ioo a b := ⟨by dsimp [τ]; linarith,by dsimp [τ]; linarith⟩
  obtain ⟨L,hLrank,hLfiber,_⟩ := exists_smooth_parallel_curvatureOperatorImageLine
    hdim (g τ) (metricRm04 (g τ))
    (fun x => metricRm04At_mem_algebraicCurvatureTensorSubmodule (g τ) x)
    (hrank τ (Ioo_subset_Icc_self hτ)) (hkernel τ hτ)
  have hLinitial (x : M) : L.fiber x =
      curvatureOperatorImageAnnihilatorAt (g a) x (metricAlgebraicCurvatureTensorAt (g a) x) :=
    (hLfiber x).trans
      (nativeWorldline_curvature_nullLine_eq_initial hg hdim hab houter hcone hrank hτ x).symm
  have hLtime (t : ℝ) (ht : t ∈ Ioo a b) : L.fiber =
      fun x => curvatureOperatorImageAnnihilatorAt (g t) x
        (metricAlgebraicCurvatureTensorAt (g t) x) := by
    funext x
    exact (hLinitial x).trans
      (nativeWorldline_curvature_nullLine_eq_initial hg hdim hab houter hcone hrank ht x)
  have hCov (t : ℝ) (ht : t ∈ Ioo a b) :
      IsCovariantlyInvariantSubmoduleFamily (LeviCivita (g t)) L.fiber := by
    apply parallel_rankOne_covariantlyInvariant (g t) L hLrank
    rw [hLtime t ht]
    exact (curvatureOperatorImage_isParallel_of_kernel_isParallel (g t) (metricRm04 (g t))
      (fun x => metricRm04At_mem_algebraicCurvatureTensorSubmodule (g t) x)
      (hkernel t ht)).contractionAnnihilator
  have hLa := nativeWorldline_parallel_line_at_initial_of_fixed_subbundle hg hab houter
    L hLrank hCov
  have hNull : IsParallelSubmoduleFamily (g a)
      (fun x => curvatureOperatorImageAnnihilatorAt (g a) x
        (metricAlgebraicCurvatureTensorAt (g a) x)) := by
    rw [← funext hLinitial]
    exact hLa
  exact curvatureOperatorKernel_parallel_of_nullLine_parallel hdim (g a) (metricRm04 (g a))
    (fun x => metricRm04At_mem_algebraicCurvatureTensorSubmodule (g a) x)
    (hrank a (left_mem_Icc.mpr hab.le)) hNull

end RicciFlow.VolumeDichotomy
