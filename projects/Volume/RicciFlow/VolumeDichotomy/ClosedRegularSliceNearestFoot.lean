/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularSliceNormalProjection
import RicciFlow.VolumeDichotomy.ClosedRegularSliceImplicitNeighborhood
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Smoothness of a single nearest-point selection near the comparison manifold

A compact embedded target admits a nearest point for each ambient input.
Such selections are continuous at each point of the embedded target. At an
interior point of an immersed coordinate patch, local minimality makes the
foot normal, which identifies it with the smooth implicit projection germ.
-/

noncomputable section
open Set Filter Function ContinuousLinearMap Topology
open scoped Topology ContDiff
namespace RicciFlow.VolumeDichotomy

/-- Nearest points in an embedded compact part of the common target approach
the specified point whenever the ambient argument approaches its image. -/
theorem closedRegularSlice_exists_nearest_selection {M F : Type*}
    [TopologicalSpace M] [MetricSpace F]
    (e : M → F) (he : IsEmbedding e) (L : Set M) (hc : IsCompact L) (hne : L.Nonempty) :
    ∃ q : F → M, (∀ z, q z ∈ L ∧ ∀ p ∈ L, dist (e (q z)) z ≤ dist (e p) z) ∧
      ∀ p ∈ L, q (e p) = p ∧ ContinuousAt q (e p) := by
  classical
  have chooseFoot (z : F) :=
    hc.exists_isMinOn (f := fun x => dist (e x) z) hne
      (he.continuous.dist continuous_const).continuousOn
  choose q hq low using chooseFoot
  refine ⟨q, fun z => ⟨hq z, fun p hp => low z hp⟩, ?_⟩
  intro p hp
  have fix : q (e p) = p := by
    apply he.injective
    apply dist_le_zero.mp
    exact (show dist (e (q (e p))) (e p) ≤ dist (e p) (e p) from low _ hp).trans_eq (dist_self _)
  refine ⟨fix, ?_⟩
  change Tendsto q (𝓝 (e p)) (𝓝 (q (e p)))
  rw [fix, he.isInducing.tendsto_nhds_iff]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds (e p) (half_pos hε)] with z hz
  have close : dist z (e p) < ε / 2 := hz
  calc
    dist (e (q z)) (e p) ≤ dist (e (q z)) z + dist z (e p) := dist_triangle _ _ _
    _ < ε := by
      have hlow : dist (e (q z)) z ≤ dist (e p) z := low z hp
      linarith [dist_comm (e p) z]

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [CompleteSpace F]

omit [FiniteDimensional ℝ E] in
/-- At a local nearest point, the ambient displacement is perpendicular
to the entire image of the coordinate differential. -/
theorem closedRegularSlice_normal_at_local_nearest_point (e : E → F) (p : E) (z : F)
    (he : DifferentiableAt ℝ e p) (localMin : IsLocalMin (fun y => ‖e y - z‖ ^ 2) p) :
    (fderiv ℝ e p).adjoint (e p - z) = 0 := by
  let A := fderiv ℝ e p
  let v := e p - z
  have zero := localMin.hasFDerivAt_eq_zero ((he.hasFDerivAt.sub_const z).norm_sq)
  have val := congrArg (fun l : E →L[ℝ] ℝ => l (A.adjoint v)) zero
  simp only [zero_apply, two_smul] at val
  change inner ℝ v (A (A.adjoint v)) + inner ℝ v (A (A.adjoint v)) = 0 at val
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [A.adjoint_inner_left]
  linarith only [val]

/-- Any choice of local nearest foot that approaches the correct coordinate
equals the implicit normal projection on a neighborhood, hence is smooth. -/
theorem closedRegularSlice_nearest_selection_contDiffAt (e : E → F) (p : E)
    (he : ContDiffAt ℝ ∞ e p) (inject : Injective (fderiv ℝ e p))
    (q : F → E) (hq : Tendsto q (𝓝 (e p)) (𝓝 p))
    (minimizes : ∀ᶠ z in 𝓝 (e p), IsLocalMin (fun y => ‖e y - z‖ ^ 2) (q z)) :
    ContDiffAt ℝ ∞ q (e p) := by
  obtain ⟨π, _, smooth, _, unique, _⟩ :=
    closedRegularSlice_exists_normal_projection_germ e p he inject
  have deriv : ∀ᶠ y in 𝓝 p, DifferentiableAt ℝ e y :=
    ((he.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono
      fun _ hy => hy.differentiableAt (by decide)
  have both := (tendsto_id.prodMk_nhds hq).eventually unique
  apply smooth.congr_of_eventuallyEq
  filter_upwards [both, hq.eventually deriv, minimizes] with z hz dz mz
  exact (hz.mp (closedRegularSlice_normal_at_local_nearest_point e (q z) z dz mz)).symm

/-- The same nearest selection is smooth throughout one ambient neighborhood
when the coordinate parametrization is smooth around the target. -/
theorem closedRegularSlice_nearest_selection_smooth_on_neighborhood
    (e : E → F) (p : E) (he : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ e y)
    (inject : Injective (fderiv ℝ e p)) (q : F → E) (fixed : q (e p) = p)
    (hq : ContinuousAt q (e p))
    (minimizes : ∀ᶠ z in 𝓝 (e p), IsLocalMin (fun y => ‖e y - z‖ ^ 2) (q z)) :
    ∃ U : Set F, IsOpen U ∧ e p ∈ U ∧ ContDiffOn ℝ ∞ q U := by
  refine closedRegularSlice_implicit_selection_smooth_on_neighborhood
    (closedRegularSliceNormalEquation e) q (e p) ?_ ?_ hq ?_
  · rw [fixed]
    exact ((continuous_snd.tendsto (e p, p)).eventually he).mono
      fun w hw => closedRegularSliceNormalEquation.contDiffAt e w hw
  · rw [fixed]
    exact closedRegularSliceNormalEquation.invertible_at_image e p he.self_of_nhds inject
  · rw [fixed]
    have tends := hq.tendsto
    rw [fixed] at tends
    filter_upwards [tends.eventually he, minimizes] with z hdz hz
    change (fderiv ℝ e (q z)).adjoint (e (q z) - z) = (fderiv ℝ e p).adjoint (e p - e p)
    rw [sub_self, map_zero]
    exact closedRegularSlice_normal_at_local_nearest_point _ _ _
      (hdz.differentiableAt (by decide)) hz

end RicciFlow.VolumeDichotomy
