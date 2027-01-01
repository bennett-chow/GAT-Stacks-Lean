/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitEngine
import RicciFlow.Bamler.Structure.RegularPartSliceEngineSetting

/-! # Split static rows as limit rows

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Subsection `subsec_setup_limit`.
The rows of the cone engine (`SplitStaticRows`, closed unit Ricci sources with a regular
kernel slab `[kernelStart, time]`) are limit rows in the sense of `LimitRow`:

* `SplitStaticRows.limitRow`: the row on the closed time interval `[kernelStart, time]`,
  with pole time `time` and tolerance `(time - kernelStart)⁻¹` (not the splitting
  tolerance `δ`), so that its translated slab starts at `kernelStart - time`;
* `SplitStaticRows.limitRow_slab_eq` and `SplitStaticRows.limitRow_slabPair_heq`: for pole
  time `0` the translated slab is the kernel slab and the slab pair of the limit row is
  heterogeneously equal to the kernel-slab pair `ClosedUnitRicciSource.kernelSlabPair`.

The comparison is proved by `slabPair_heq_of_eq`, a congruence over free variables.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Congruence of slab pairs over free variables.** The support pair of the pole kernel of
the original metric flow of a Ricci flow on `[a, b]` depends only on `a`, `b`, the metrics and
the kernel. -/
theorem slabPair_heq_of_eq [NeZero (Module.finrank ℝ E)] {M : Type u} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {a b a' b' : ℝ} {g g' : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {K K' : KernelFunction M}
    (hf : RicciFlow.Geometry.Flow.IsRicciFlowOn g (Icc a b))
    (hk : IsEvolvingHeatKernelOn g (Icc a b) K) (hT : IsGreatest (Icc a b) b)
    (hf' : RicciFlow.Geometry.Flow.IsRicciFlowOn g' (Icc a' b'))
    (hk' : IsEvolvingHeatKernelOn g' (Icc a' b') K') (hT' : IsGreatest (Icc a' b') b')
    (p : M) (ha : a = a') (hb : b = b') (hg : g = g') (hK : K = K') :
    HEq (MetricFlowPair.ofConjugateHeatFlowSupport
        ((metricFlowOfRicciFlowOn ordConnected_Icc hf hk).conjugateHeatKernelOfGreatest hT
          (show M from p)))
      (MetricFlowPair.ofConjugateHeatFlowSupport
        ((metricFlowOfRicciFlowOn ordConnected_Icc hf' hk').conjugateHeatKernelOfGreatest hT'
          (show M from p))) := by
  subst ha hb hg hK
  rfl

namespace SplitStaticRows

variable {k : ℕ} {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ}

/-- The kernel slab of a split static row has length at least `4`. -/
theorem four_le_slab_length (hrows : SplitStaticRows k A X δ y) (i : ℕ) :
    4 ≤ (X i).time - (X i).kernelStart := by
  have h1 := hrows.kernel_start i
  have hδ := hrows.tolerance_pos i
  have h4 : 4 ≤ (δ i)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hδ]
    linarith [hrows.tolerance_le i]
  simp only [splittingStart, one_pow, mul_one] at h1
  linarith

/-- The tolerance of the limit row of a split static row: the inverse slab length. -/
def slabTolerance (_hrows : SplitStaticRows k A X δ y) (i : ℕ) : ℝ :=
  ((X i).time - (X i).kernelStart)⁻¹

theorem slabTolerance_mem (hrows : SplitStaticRows k A X δ y) (i : ℕ) :
    hrows.slabTolerance i ∈ Ioo (0 : ℝ) 1 := by
  have h := hrows.four_le_slab_length i
  exact ⟨inv_pos.2 (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩

theorem splittingStart_slabTolerance (hrows : SplitStaticRows k A X δ y) (i : ℕ) :
    splittingStart (X i).time (hrows.slabTolerance i) 1 = (X i).kernelStart := by
  simp only [splittingStart, slabTolerance, inv_inv, one_pow, mul_one]
  ring

/-- **G1. A split static row as a limit row**, on the closed interval `[kernelStart, time]`,
with pole time `time` and tolerance `(time - kernelStart)⁻¹`. It is reducible, so that the
instances of the row manifold are reducibly those of the source. -/
@[reducible] def limitRow (hrows : SplitStaticRows k A X δ y) (i : ℕ) : LimitRow.{u} E A where
  M := (X i).data.M
  D := RealTimeInterval.closed (X i).kernelStart (X i).time (hrows.hasRegularKernelSlab i).1.le
  S := (X i).data.S.timeRestrict _
  interval := ordConnected_Icc
  regular := interior_Icc.subset
  flow := (X i).isRicciFlowOn_kernelSlab (hrows.hasRegularKernelSlab i)
  K := (X i).kernel
  kernel := (X i).isEvolvingHeatKernelOn_kernelSlab (hrows.hasRegularKernelSlab i)
  p := (X i).data.basepoint
  T := (X i).time
  tolerance := hrows.slabTolerance i
  tolerance_mem := hrows.slabTolerance_mem i
  window := by
    rw [hrows.splittingStart_slabTolerance i]
    exact subset_rfl
  entropy := hrows.entropy i

/-- For pole time `0` the translated slab of the limit row starts at the kernel start. -/
theorem limitRow_shiftStart (hrows : SplitStaticRows k A X δ y) {i : ℕ}
    (htime : (X i).time = 0) : (hrows.limitRow i).shiftStart = (X i).kernelStart := by
  change splittingStart 0 (hrows.slabTolerance i) 1 = _
  simp only [splittingStart, slabTolerance, inv_inv, one_pow, mul_one, htime]
  ring

/-- **G2. For pole time `0` the translated slab of the limit row is the kernel slab.** -/
theorem limitRow_slab_eq (hrows : SplitStaticRows k A X δ y) {i : ℕ}
    (htime : (X i).time = 0) :
    Icc (hrows.limitRow i).shiftStart 0 = Icc (X i).kernelStart (X i).time := by
  rw [hrows.limitRow_shiftStart htime, htime]

/-- For pole time `0` the translated metrics of the limit row are the row metrics. -/
theorem limitRow_shiftMetric (hrows : SplitStaticRows k A X δ y) {i : ℕ}
    (htime : (X i).time = 0) :
    (hrows.limitRow i).shiftMetric = (X i).data.S.base.metric := by
  funext r
  refine SmoothRiemannianMetric.ext_inner fun (x : (X i).data.M) v w => ?_
  change (scaleMetric 1 one_pos ((X i).data.S.base.metric ((X i).time + r / 1))).inner x v w = _
  rw [scaleMetric_inner, one_mul, htime, zero_add, div_one]

/-- For pole time `0` the translated kernel of the limit row is the row kernel. -/
theorem limitRow_shiftKernel (hrows : SplitStaticRows k A X δ y) {i : ℕ}
    (htime : (X i).time = 0) : (hrows.limitRow i).shiftKernel = (X i).kernel := by
  funext x t z s
  change (1 : ℝ) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
    (X i).kernel x ((X i).time + t / 1) z ((X i).time + s / 1) = _
  rw [Real.one_rpow, one_mul, htime, zero_add, zero_add, div_one, div_one]

/-- **G2. For pole time `0` the slab pair of the limit row is the kernel-slab pair.** -/
theorem limitRow_slabPair_heq [NeZero (Module.finrank ℝ E)] (hrows : SplitStaticRows k A X δ y)
    {i : ℕ} (htime : (X i).time = 0) :
    HEq (hrows.limitRow i).slabPair ((X i).kernelSlabPair (hrows.hasRegularKernelSlab i)) :=
  slabPair_heq_of_eq (M := (X i).data.M) (hrows.limitRow i).shift_isRicciFlowOn
    (hrows.limitRow i).shift_isEvolvingHeatKernelOn (hrows.limitRow i).isGreatest_slab
    ((X i).isRicciFlowOn_kernelSlab (hrows.hasRegularKernelSlab i))
    ((X i).isEvolvingHeatKernelOn_kernelSlab (hrows.hasRegularKernelSlab i))
    ((X i).isGreatest_kernelSlab (hrows.hasRegularKernelSlab i)) (X i).data.basepoint
    (hrows.limitRow_shiftStart htime) htime.symm (hrows.limitRow_shiftMetric htime)
    (hrows.limitRow_shiftKernel htime)

end SplitStaticRows

end RicciFlow.Bamler.Structure
