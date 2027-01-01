import Continuation.SignatureInputMetric.QuadraticBound
import Continuation.SignatureJointBounds.MetricRegularity
import Continuation.DiracCompactSpinor.CompactCharts
import Mathlib.Analysis.Real.Sqrt

/-! Compact sublevels of the original ordered metric on the total space of
covariant tensors of any degree. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) := tangentSpaceNormedSpace x
private local instance (k : ℕ) : FiniteDimensional ℝ (Tensor0SModel k ℝ E) :=
  Tensor.Multilinear.continuousMultilinearMap_finiteDimensional k

/-- The original ordered squared norm is continuous across the entire bundle. -/
theorem continuous_normSq0S_totalSpace (g : SmoothRiemannianMetric I M) (k : ℕ) :
    Continuous (fun z : TotalSpace (Tensor0SModel k ℝ E) (fun x : M => Tensor0SSpace k I x) =>
      normSq0S g z.proj k z.2) := by
  let F := Tensor0SModel k ℝ E
  let V := fun x : M => Tensor0SSpace k I x
  have hi : ContMDiffOn (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
      (fun z : TotalSpace F V => z) univ := contMDiffOn_id
  exact continuousOn_univ.mp (contMDiffOn_inner0S_bundle g (k := k) hi hi).continuousOn

private theorem exists_chart_sublevel_bound (g : SmoothRiemannianMetric I M) (k : ℕ)
    (e : Trivialization (Tensor0SModel k ℝ E)
      (π (Tensor0SModel k ℝ E) (fun x : M => Tensor0SSpace k I x))) [MemTrivializationAtlas e]
    {C : Set M} (hC : IsCompact C) (hCe : C ⊆ e.baseSet) (r : ℝ) :
    ∃ R ≥ 0, ∀ x ∈ C, ∀ v : Tensor0SSpace k I x,
      normSq0S g x k v ≤ r → ‖e.continuousLinearMapAt ℝ x v‖ ≤ R := by
  let F := Tensor0SModel k ℝ E
  let V := fun x : M => Tensor0SSpace k I x
  let q := fun x (a : F) => normSq0S g x k (e.symmL ℝ x a)
  have hcoords : ContinuousOn (fun z : M × F =>
      TotalSpace.mk' F (E := V) z.1 (e.symmL ℝ z.1 z.2)) e.target := by
    apply e.toOpenPartialHomeomorph.continuousOn_symm.congr
    intro z hz
    rw [← e.mk_symm (e.mem_target.mp hz), ← e.symmL_apply (R := ℝ) (e.mem_target.mp hz)]
  have hq : ContinuousOn (fun z : M × F => q z.1 z.2) (C ×ˢ Metric.sphere 0 1) :=
    ((continuous_normSq0S_totalSpace g k).comp_continuousOn hcoords).mono
      (fun z hz => e.mem_target.mpr (hCe hz.1))
  have hpos (x : M) (hx : x ∈ C) (a : F) (ha : a ≠ 0) : 0 < q x a := by
    apply (tensor0SMetricData g x k).inner_pos_of_ne_zero
    intro h
    have he := e.continuousLinearMapAt_symmL (R := ℝ) (hCe hx) a
    rw [h, map_zero] at he
    exact ha he.symm
  have hscale (x : M) (_ : x ∈ C) (c : ℝ) (a : F) : q x (c • a) = c ^ 2 * q x a := by
    simp only [q, normSq0S, inner0S, MetricFiberData.inner, map_smul, LinearMap.smul_apply,
      smul_eq_mul]
    ring
  obtain ⟨b, hb, h⟩ := exists_uniform_quadratic_norm_lower_bound hC q hq hpos hscale
  refine ⟨Real.sqrt (max r 0 / b), Real.sqrt_nonneg _, fun x hx v hv => ?_⟩
  apply Real.le_sqrt_of_sq_le
  apply (le_div_iff₀ hb).mpr
  have he := h x hx (e.continuousLinearMapAt ℝ x v)
  change b * ‖e.continuousLinearMapAt ℝ x v‖ ^ 2 ≤
    normSq0S g x k (e.symmL ℝ x (e.continuousLinearMapAt ℝ x v)) at he
  rw [e.symmL_continuousLinearMapAt (hCe hx)] at he
  exact (by simpa only [mul_comm] using he : ‖e.continuousLinearMapAt ℝ x v‖ ^ 2 * b ≤
    normSq0S g x k v).trans (hv.trans (le_max_left _ _))

/-- Every ordered metric-energy sublevel is compact over a compact Hausdorff base,
including degree zero and all real sublevel heights. -/
theorem isCompact_tensor0SMetric_sublevel [CompactSpace M] [T2Space M]
    (g : SmoothRiemannianMetric I M) (k : ℕ) (r : ℝ) :
    IsCompact {z : TotalSpace (Tensor0SModel k ℝ E) (fun x : M => Tensor0SSpace k I x) |
      normSq0S g z.proj k z.2 ≤ r} := by
  classical
  let F := Tensor0SModel k ℝ E
  let V := fun x : M => Tensor0SSpace k I x
  let e := fun x : M => trivializationAt F V x
  have hlocal (x : M) : ∃ C ∈ 𝓝 x, IsClosed C ∧ C ⊆ (e x).baseSet :=
    exists_mem_nhds_isClosed_subset
      ((e x).open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V x))
  choose C hCn hCc hCe using hlocal
  have hb (x : M) : ∃ R ≥ 0, ∀ y ∈ C x, ∀ v : V y,
      normSq0S g y k v ≤ r → ‖(e x).continuousLinearMapAt ℝ y v‖ ≤ R :=
    exists_chart_sublevel_bound g k (e x) (hCc x).isCompact (hCe x) r
  choose R _ hR using hb
  let f := fun x : M => (e x).restrOpen (interior (C x)) isOpen_interior
  have hf (x : M) : x ∈ (f x).baseSet :=
    ⟨mem_baseSet_trivializationAt F V x, mem_interior_iff_mem_nhds.mpr (hCn x)⟩
  apply IsClosed.isCompact_of_trivialization_compact_bounds
    (isClosed_le (continuous_normSq0S_totalSpace g k) continuous_const) f hf
    (fun x => Metric.closedBall (0 : F) (R x)) (fun _ => isCompact_closedBall _ _)
  intro x z hz hzx
  rw [Metric.mem_closedBall, dist_zero_right]
  change ‖((e x) z).2‖ ≤ R x
  rw [← (e x).continuousLinearMapAt_apply_of_mem ℝ hzx.1 z.2]
  exact hR x z.proj (interior_subset hzx.2) z.2 hz

end DifferentialGeometry.Tensor0SBundle
