import DifferentialGeometry.Geometry.Connection.Laplacian.VectorBundleTrace
import DifferentialGeometry.Geometry.Connection.LeviCivita.Defs

/-! Smoothness of the rough Laplacian of a smooth section of a vector bundle. -/

noncomputable section
open Bundle Manifold CovariantDerivative Filter
open scoped Manifold ContDiff BigOperators Topology

namespace DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- Taking the metric trace of the second covariant derivative preserves smoothness. -/
theorem rawBundleConnLap_contMDiff [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [hcov : ContMDiffCovariantDerivative cov ∞] (W : Cₛ^∞⟮I; F, V⟯) :
    ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (T% (rawBundleConnLap g cov (fun y => W y))) := by
  classical
  intro x
  let e := smoothOrthoFrame g x
  have he (i : Fin (Module.finrank ℝ E)) : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (e i)) := by
    let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    exact smoothOrthoFrame_smooth g x i
  let L := fun i y => cov (fun z => cov (fun w => W w) z (e i z)) y (e i y) -
    cov (fun z => W z) y (LeviCivita g (e i) y (e i y))
  have hL (i : Fin (Module.finrank ℝ E)) : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (T% (L i)) := by
    have hD := contMDiffOn_univ.mp (covApply_contMDiffOn (cov := cov) (he i) W.contMDiff)
    have hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (covApply (LeviCivita g) (e i) (e i))) :=
      fun y => ((LeviCivita_section_contMDiffOn_univ g (he i).contMDiffOn).contMDiffAt
        univ_mem).clm_bundle_apply ((he i) y)
    exact (contMDiffOn_univ.mp (covApply_contMDiffOn (cov := cov) (he i) hD)).sub_section
      (contMDiffOn_univ.mp (covApply_contMDiffOn (cov := cov) hX W.contMDiff))
  have hsum := ContMDiff.sum_section (s := Finset.univ) (fun i _ => hL i)
  apply hsum.contMDiffAt.congr_of_eventuallyEq
  filter_upwards [smoothOrthoFrameNeighborhood_mem_nhds (I := I) (M := M) x] with y hy
  apply congrArg (TotalSpace.mk' F y)
  apply rawBundleConnLap_eq_sum_covariantDerivative_of_orthonormal_of_contMDiffAt g cov hcov
    (W.contMDiff.contMDiffAt.of_le (by norm_num)) e
  · intro i j
    let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    exact smoothOrthoFrame_orthonormal g x hy i j
  · exact fun i => (he i).mdifferentiableAt (by simp)

end DifferentialGeometry.Geometry.Connection
