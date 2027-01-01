import IndexTheory.Index.SpinCDeterminantConnection4
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.Linarith

/-! Actual smooth squared norm and radial cutoff on the ORIGINAL determinant
total space. The projection/zero section use its existing smooth bundle.
No global angular form, Thom form or characteristic image is asserted. -/

noncomputable section
open Bundle Set Filter Topology
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.DeterminantTotalSpaceGeometry4
open IndexTheory.Index.Spin4
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} (C : SpinCCocycle4 I M ι)

theorem projection_contMDiff : ContMDiff (I.prod 𝓘(ℝ, ℂ)) I ∞
    (fun p : C.determinantCore.TotalSpace => p.proj) :=
  Bundle.contMDiff_proj C.determinantCore.Fiber

theorem zeroSection_contMDiff : ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞
    (Bundle.zeroSection ℂ C.determinantCore.Fiber) :=
  Bundle.contMDiff_zeroSection ℝ C.determinantCore.Fiber

/-- Squared norm in the original Hermitian determinant fiber. -/
def fiberNormSq (p : C.determinantCore.TotalSpace) : ℝ := ‖p.snd‖ ^ 2

theorem localTriv_norm_sq (i : ι) (p : C.determinantCore.TotalSpace) :
    ‖(C.determinantCore.localTriv i p).2‖ ^ 2 = fiberNormSq C p := by
  have h := congrArg Complex.re
    (DeterminantConnection4.determinantLocalTriv_inner C i p.proj p.snd p.snd)
  calc
    _ = (inner ℂ (C.determinantCore.localTriv i p).2
      (C.determinantCore.localTriv i p).2).re := (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
    _ = (inner ℂ p.snd p.snd).re := h
    _ = _ := inner_self_eq_norm_sq (𝕜 := ℂ) (show ℂ from p.snd)

theorem fiberNormSq_contMDiff :
    ContMDiff (I.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞ (fiberNormSq C) := by
  intro p
  let i := C.indexAt p.proj
  let e := C.determinantCore.localTriv i
  let : MemTrivializationAtlas e := by
    change MemTrivializationAtlas (trivializationAt ℂ C.determinantCore.Fiber p.proj)
    infer_instance
  have hp : p ∈ e.source := C.mem_baseSet_at p.proj
  have htr : ContMDiffAt (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) ∞ e p :=
    e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hp)
  have heq : fiberNormSq C = fun q => ‖(e q).2‖ ^ 2 :=
    funext fun q => (localTriv_norm_sq C i q).symm
  rw [heq]
  exact (contDiff_norm_sq ℂ).contMDiff.contMDiffAt.comp p htr.snd

/-- A fixed smooth scalar cutoff, one on the squared-norm interval [0,1]
and zero for squared norm at least four. -/
def normSquareCutoff : ContDiffBump (0 : ℝ) where
  rIn := 1
  rOut := 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- The actual smooth cutoff on the original determinant total space. -/
def fiberCutoff (p : C.determinantCore.TotalSpace) : ℝ :=
  normSquareCutoff (fiberNormSq C p)

theorem fiberCutoff_contMDiff :
    ContMDiff (I.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞ (fiberCutoff C) :=
  normSquareCutoff.contDiff.contMDiff.comp (fiberNormSq_contMDiff C)

theorem fiberCutoff_eq_one (p : C.determinantCore.TotalSpace) (hp : ‖p.snd‖ ≤ 1) :
    fiberCutoff C p = 1 := by
  apply normSquareCutoff.one_of_mem_closedBall
  change dist (‖p.snd‖ ^ 2) (0 : ℝ) ≤ 1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
  nlinarith [norm_nonneg p.snd]

theorem fiberCutoff_eq_zero (p : C.determinantCore.TotalSpace) (hp : 2 ≤ ‖p.snd‖) :
    fiberCutoff C p = 0 := by
  apply normSquareCutoff.zero_of_le_dist
  change 4 ≤ dist (‖p.snd‖ ^ 2) (0 : ℝ)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
  nlinarith

theorem fiberCutoff_zeroSection (x : M) :
    fiberCutoff C (Bundle.zeroSection ℂ C.determinantCore.Fiber x) = 1 := by
  apply fiberCutoff_eq_one
  change ‖(0 : ℂ)‖ ≤ 1
  simp

/-- The cutoff is literally one on a neighborhood of each zero-section point. -/
theorem fiberCutoff_eventually_one_zeroSection (x : M) :
    fiberCutoff C =ᶠ[𝓝 (Bundle.zeroSection ℂ C.determinantCore.Fiber x)] (fun _ => 1) := by
  have hzero : fiberNormSq C (Bundle.zeroSection ℂ C.determinantCore.Fiber x) = 0 := by
    change ‖(0 : ℂ)‖ ^ 2 = 0
    simp
  have hlim := (fiberNormSq_contMDiff C).continuous.continuousAt.tendsto
    (x := Bundle.zeroSection ℂ C.determinantCore.Fiber x)
  have hnear := (tendsto_order.1 hlim).2 1 (by rw [hzero]; norm_num)
  filter_upwards [hnear] with p hp
  apply fiberCutoff_eq_one
  change ‖p.snd‖ ^ 2 < 1 at hp
  nlinarith [norm_nonneg p.snd]

/-- Compact support on every ACTUAL determinant fiber, not compactness of the total space. -/
theorem fiberCutoff_fiber_hasCompactSupport (x : M) :
    HasCompactSupport (fun z : ℂ => fiberCutoff C (⟨x,z⟩ : C.determinantCore.TotalSpace)) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 2) ?_
  intro z hz
  apply fiberCutoff_eq_zero
  change 2 ≤ ‖z‖
  have h : ¬ ‖z‖ ≤ 2 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
  exact le_of_lt (lt_of_not_ge h)

end IndexTheory.SpinCIndex.DeterminantTotalSpaceGeometry4
