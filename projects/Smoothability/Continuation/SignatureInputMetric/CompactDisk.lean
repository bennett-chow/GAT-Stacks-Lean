import Continuation.SignatureInputMetric.FrameComparison
import Continuation.DiracCompactSpinor.CompactCharts

/-! Compact metric sublevels in the original total space of the two-form bundle. -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x
private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

/-- The original ordered tensor metric is continuous on the original two-form total space. -/
theorem continuous_twoFormMetric_self_totalSpace (g : SmoothRiemannianMetric I M) :
    Continuous (fun z : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
      (fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) =>
        (twoFormMetricData g z.proj).inner z.2 z.2) := by
  have hi : ContMDiffOn (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
      (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) => z) univ := contMDiffOn_id
  exact continuousOn_univ.mp
    (contMDiffOn_inner0S_bundle g hi.alternating_bundle_toMultilinear
      hi.alternating_bundle_toMultilinear).continuousOn

/-- Every real sublevel of the original two-form metric is compact in its original total-space
topology over a compact Hausdorff base. The proof uses genuine local bundle charts. -/
theorem isCompact_twoFormMetric_sublevel [CompactSpace M] [T2Space M]
    (g : SmoothRiemannianMetric I M) (r : ℝ) :
    IsCompact {z : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
      (fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) |
        (twoFormMetricData g z.proj).inner z.2 z.2 ≤ r} := by
  classical
  let A := E [⋀^Fin 2]→L[ℝ] ℝ
  let V := fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ
  let e := fun x : M => trivializationAt A V x
  have hlocal (x : M) : ∃ C ∈ 𝓝 x, IsClosed C ∧ C ⊆ (e x).baseSet :=
    exists_mem_nhds_isClosed_subset
      ((e x).open_baseSet.mem_nhds (mem_baseSet_trivializationAt A V x))
  choose C hCn hCc hCe using hlocal
  have hb (x : M) : ∃ R ≥ 0, ∀ y ∈ C x, ∀ v : V y,
      (twoFormMetricData g y).inner v v ≤ r → ‖(e x).continuousLinearMapAt ℝ y v‖ ≤ R :=
    exists_compact_twoForm_sublevel_chart_bound g (e x) (hCc x).isCompact (hCe x) r
  choose R _ hR using hb
  let f := fun x : M => (e x).restrOpen (interior (C x)) isOpen_interior
  have hf (x : M) : x ∈ (f x).baseSet :=
    ⟨mem_baseSet_trivializationAt A V x, mem_interior_iff_mem_nhds.mpr (hCn x)⟩
  apply IsClosed.isCompact_of_trivialization_compact_bounds
    (isClosed_le (continuous_twoFormMetric_self_totalSpace g) continuous_const) f hf
    (fun x => Metric.closedBall (0 : A) (R x)) (fun _ => isCompact_closedBall _ _)
  intro x z hz hzx
  rw [Metric.mem_closedBall, dist_zero_right]
  change ‖((e x) z).2‖ ≤ R x
  rw [← (e x).continuousLinearMapAt_apply_of_mem ℝ hzx.1 z.2]
  exact hR x z.proj (interior_subset hzx.2) z.2 hz

end IndexTheory
