/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.WorldlineNativeSolution
import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.CurvatureNullity

/-! The actual rank-one curvature null line extends to the initial slice.
This is a one-sided continuity argument and requires no later completeness.
Positive-time time invariance is the native Hamilton/Uhlenbeck conclusion;
compare Chow et al., MSM144, chapter12.tex, theorem
`notes_and_commentary:lbl445` (ii)--(iii), which itself only states positive times. -/
noncomputable section
open Bundle Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private theorem nativeWorldline_Rm_eval_continuousOn
    {g : ℝ → SmoothRiemannianMetric I M} {T : Set ℝ}
    (hg : RicciFlow.Geometry.IsRicciFlowOn g T) {a b : ℝ} (hab : a < b)
    (hsub : Icc a b ⊆ T) (x : M) (w : Fin 4 → TangentSpace I x) :
    ContinuousOn (fun t => metricRm04At (g t) x w) (Icc a b) := by
  have hSol := nativeWorldlineClosedSolution_isSolutionOn hg hab hsub
  have he := hSol.rm04Cont.eval_continuous (P := Icc a b)
    (τ := fun t => (t : ℝ)) (b := fun _ => x)
    continuous_subtype_val (fun t => t.2) continuous_const
    (v := fun i _ => w i) (fun _ => continuous_const)
  change Continuous (fun t : Icc a b => metricRm04At (g t) x w) at he
  rw [continuousOn_iff_continuous_domRestrict]
  exact he

/-- In a rank-one nonnegative three-dimensional native Ricci flow, the
positive-time null line is exactly the initial null line. The initial rank
assumption is essential; positive-time parallelism alone would not imply it. -/
theorem nativeWorldline_curvature_nullLine_eq_initial
    {g : ℝ → SmoothRiemannianMetric I M} {T : Set ℝ}
    (hg : RicciFlow.Geometry.IsRicciFlowOn g T) (hdim : Module.finrank ℝ E = 3)
    {a b : ℝ} (hab : a < b) (hsub : Icc a b ⊆ T)
    (hcone : ∀ t ∈ Icc a b, ∀ x,
      metricAlgebraicCurvatureTensorAt (g t) x ∈ algebraicCurvatureOperatorNonnegativeCone)
    (hrank : ∀ t ∈ Icc a b, ∀ x, Module.finrank ℝ
      (curvatureOperatorImageAt (g t) x (metricAlgebraicCurvatureTensorAt (g t) x)) = 1)
    {τ : ℝ} (hτ : τ ∈ Ioo a b) (x : M) :
    curvatureOperatorImageAnnihilatorAt (g a) x (metricAlgebraicCurvatureTensorAt (g a) x) =
      curvatureOperatorImageAnnihilatorAt (g τ) x (metricAlgebraicCurvatureTensorAt (g τ) x) := by
  let S := nativeWorldlineClosedSolution g a b hab.le
  have hS := nativeWorldlineClosedSolution_isSolutionOn hg hab hsub
  have htime (t : ℝ) (ht : t ∈ Ioo a b) :
      curvatureOperatorImageAnnihilatorAt (g t) x (metricAlgebraicCurvatureTensorAt (g t) x) =
        curvatureOperatorImageAnnihilatorAt (g τ) x (metricAlgebraicCurvatureTensorAt (g τ) x) :=
    (curvatureOperatorImageAnnihilatorAt_eq_and_inner_eq_of_rank_one_on_interval S hS hdim
      ordConnected_Ioo (Subset.refl _)
      (fun r hr => hcone r (Ioo_subset_Icc_self hr))
      (fun r hr => hrank r (Ioo_subset_Icc_self hr)) ht hτ x).1
  let L := curvatureOperatorImageAnnihilatorAt (g τ) x (metricAlgebraicCurvatureTensorAt (g τ) x)
  have hinc : L ≤ curvatureOperatorImageAnnihilatorAt (g a) x
      (metricAlgebraicCurvatureTensorAt (g a) x) := by
    intro v hv
    apply (mem_curvatureOperatorImageAnnihilatorAt_iff_tensor04StandardAt_eq_zero
      (g a) x (metricAlgebraicCurvatureTensorAt (g a) x) v).mpr
    intro u w z
    let f := fun t => tensor04StandardAt
      (metricAlgebraicCurvatureTensorAt (g t) x : Tensor04At (I := I) (M := M) x) u w v z
    have hc : ContinuousOn f (Icc a b) := by
      simpa only [f,tensor04StandardAt,metricAlgebraicCurvatureTensorAt] using
        nativeWorldline_Rm_eval_continuousOn hg hab hsub x (vec4 u w v z)
    let : NeBot (𝓝[Ioo a b] a) := left_nhdsWithin_Ioo_neBot hab
    have ht := (hc a (left_mem_Icc.mpr hab.le)).mono Ioo_subset_Icc_self
    have hz : ∀ᶠ t in 𝓝[Ioo a b] a, f t = 0 := by
      filter_upwards [self_mem_nhdsWithin (s := Ioo a b)] with t ht
      have hvt : v ∈ curvatureOperatorImageAnnihilatorAt (g t) x
          (metricAlgebraicCurvatureTensorAt (g t) x) := by
        rw [htime t ht]
        exact hv
      exact tensor04StdAt_eq_zero_of_mem_curvatureOperatorImageAnnihilatorAt
        (g t) x (metricAlgebraicCurvatureTensorAt (g t) x) hvt u w z
    have hz' : f =ᶠ[𝓝[Ioo a b] a] (fun _ => 0) := hz
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' hz'.symm)
  have ha := curvatureOperatorImageAnnihilatorAt_finrank hdim (g a) x
    (metricAlgebraicCurvatureTensorAt (g a) x) (hrank a (left_mem_Icc.mpr hab.le) x)
  have hτrank := curvatureOperatorImageAnnihilatorAt_finrank hdim (g τ) x
    (metricAlgebraicCurvatureTensorAt (g τ) x) (hrank τ (Ioo_subset_Icc_self hτ) x)
  exact (Submodule.eq_of_le_of_finrank_le hinc
    (by simpa only [L,ha,hτrank] using (le_rfl : (1 : ℕ) ≤ 1))).symm

end RicciFlow.VolumeDichotomy
