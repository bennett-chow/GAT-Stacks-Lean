/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitEngineChildren
import RicciFlow.Bamler.Structure.ClosedUnitSourceRegularPole
import RicciFlow.Bamler.Structure.SelfsimilarScaling

/-! # Time normalization of the cone-limit engine

Child 1 of T3.ConeEngine (`SplitConeLimitTimeShiftStatement`, see
`ConeLimitEngineChildren`). Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`,
`Thm_limit_from_almost_cone` (line 5742) is invariant under time translation.

Each closed source with a regular kernel slab is translated in time by its
pole time. The translation is the canonical parabolic normalization
`ClosedUnitRicciSource.parabolicAtPole` at scale one: the manifold, pole and
carrier are retained, the metric is `s ↦ g (T + s)`, and the kernel is the
literal shifted density. Split static rows, almost selfsimilarity and the
slice ages are preserved; the engine for pole time zero applies to the shifted
rows at the shifted slices `t i - T i`, and its cone limit is transported back
with the same limit, charts, link and cone map.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Bamler.Entropy
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace ClosedUnitRicciSource

variable [NeZero (Module.finrank ℝ E)]

/-- The translation of a source with a regular kernel slab to pole time zero:
the canonical parabolic normalization at scale one. -/
def timeShift (X : ClosedUnitRicciSource.{u} E) (h : X.HasRegularKernelSlab) :
    ClosedUnitRicciSource.{u} E :=
  X.parabolicAtPole 1 one_pos (X.domain.regular_subset (h.2 ⟨h.1.le, le_rfl⟩)) h.1
    (X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular h.2)

theorem timeShift_time (X : ClosedUnitRicciSource.{u} E) (h : X.HasRegularKernelSlab) :
    (X.timeShift h).time = 0 := rfl

theorem timeShift_kernelStart (X : ClosedUnitRicciSource.{u} E)
    (h : X.HasRegularKernelSlab) :
    (X.timeShift h).kernelStart = X.kernelStart - X.time := by
  change 1 * (X.kernelStart - X.time) = _
  rw [one_mul]

theorem timeShift_metric (X : ClosedUnitRicciSource.{u} E) (h : X.HasRegularKernelSlab)
    (s : ℝ) : (X.timeShift h).data.S.base.metric s = X.data.S.base.metric (X.time + s) := by
  change scaleMetric 1 one_pos (X.data.S.base.metric (X.time + s / 1)) = _
  rw [div_one]
  exact SmoothRiemannianMetric.ext_inner fun x v w => by
    rw [scaleMetric_inner, one_mul]

theorem timeShift_kernel (X : ClosedUnitRicciSource.{u} E) (h : X.HasRegularKernelSlab)
    (x : X.data.M) (t : ℝ) (y : X.data.M) (s : ℝ) :
    (X.timeShift h).kernel x t y s = X.kernel x (X.time + t) y (X.time + s) := by
  change (1 : ℝ) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
    X.kernel x (X.time + t / 1) y (X.time + s / 1) = _
  rw [Real.one_rpow, one_mul, div_one, div_one]

theorem timeShift_entropy (X : ClosedUnitRicciSource.{u} E) (h : X.HasRegularKernelSlab)
    (has : X.kernelStart ≤ X.time - 1) : (X.timeShift h).entropy = X.entropy :=
  X.parabolicAtPole_entropy_eq 1 one_pos _ _ _ has (sub_lt_self _ one_pos) (by ring)

theorem timeShift_split {k : ℕ} (X : ClosedUnitRicciSource.{u} E)
    (h : X.HasRegularKernelSlab) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1)
    {y : Fin k → ℝ → X.data.M → ℝ}
    (hy : IsStrongSplittingMap X.data.S.base.metric X.kernel X.time ε 1 X.data.basepoint y) :
    IsStrongSplittingMap (X.timeShift h).data.S.base.metric (X.timeShift h).kernel
      (X.timeShift h).time ε 1 (X.timeShift h).data.basepoint
      (rescaledSplittingCoordinates 1 X.time y) := by
  change IsStrongSplittingMap (rescaledMetricFamily X.data.S.base.metric 1 one_pos X.time)
    (rescaledKernel (Module.finrank ℝ E) X.kernel 1 X.time) 0 ε 1 X.data.basepoint _
  convert! hy.rescaled one_pos X.time hε one_pos using 1
  simp only [sub_self, mul_zero, Real.sqrt_one, one_mul]
  rfl

theorem timeShift_almostStatic (X : ClosedUnitRicciSource.{u} E)
    (h : X.HasRegularKernelSlab) {ε : ℝ} (hst : X.almostStatic ε) :
    (X.timeShift h).almostStatic ε :=
  X.parabolicAtPole_almostStatic 1 one_pos _ _ _ (r := 1) le_rfl (by norm_num) hst

theorem timeShift_selfsimilar (X : ClosedUnitRicciSource.{u} E)
    (h : X.HasRegularKernelSlab) {ε : ℝ} (ha : X.kernelStart ≤ splittingStart X.time ε 1)
    (hss : IsAlmostSelfsimilar X.data.S X.kernel X.time ε 1 X.data.basepoint) :
    IsAlmostSelfsimilar (X.timeShift h).data.S (X.timeShift h).kernel (X.timeShift h).time
      ε 1 (X.timeShift h).data.basepoint := by
  have hT : X.time ∈ X.domain.carrier := X.domain.regular_subset (h.2 ⟨h.1.le, le_rfl⟩)
  change IsAlmostSelfsimilar (parabolicSolution X.data.S X.time 1 one_pos hT)
    (rescaledKernel (Module.finrank ℝ E) X.kernel 1 X.time) 0 ε 1 X.data.basepoint
  simpa only [sub_self, mul_zero, Real.sqrt_one, one_mul] using
    hss.rescaled X.isKernel ha le_rfl one_pos X.time hT

theorem timeShift_regular (X : ClosedUnitRicciSource.{u} E) (h : X.HasRegularKernelSlab) :
    Icc (X.timeShift h).kernelStart (X.timeShift h).time ⊆ (X.timeShift h).domain.regular :=
  X.parabolicAtPole_regular_slab 1 one_pos _ _ _ h.2

theorem timeShift_rowMetricCoord (X : ClosedUnitRicciSource.{u} E)
    (h : X.HasRegularKernelSlab) {m : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) N] (t : ℝ) (φ : N → X.data.M)
    (c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin m))) :
    rowMetricCoord (X.timeShift h).data.S.base.metric (t - X.time) φ c =
      rowMetricCoord X.data.S.base.metric t φ c := by
  funext q
  simp only [rowMetricCoord, timeShift_metric]
  rw [show X.time + (t - X.time + q.1) = t + q.1 by ring]
  rfl

theorem timeShift_kernelPotential (X : ClosedUnitRicciSource.{u} E)
    (h : X.HasRegularKernelSlab) (t : ℝ) (x z : X.data.M) :
    kernelPotential (X.timeShift h).data.S.base.metric (X.timeShift h).kernel (t - X.time)
        (X.timeShift h).time x z =
      kernelPotential X.data.S.base.metric X.kernel t X.time x z := by
  unfold kernelPotential
  rw [timeShift_kernel, timeShift_time, add_zero, add_sub_cancel, zero_sub, neg_sub]

theorem timeShift_conjugateKernelMeasure (X : ClosedUnitRicciSource.{u} E)
    (h : X.HasRegularKernelSlab) (t : ℝ) (x : X.data.M) :
    conjugateKernelMeasure (X.timeShift h).data.S.base.metric (X.timeShift h).kernel
        (X.timeShift h).time x (t - X.time) =
      conjugateKernelMeasure X.data.S.base.metric X.kernel X.time x t := by
  have hk : ∀ y : (X.timeShift h).data.M,
      (X.timeShift h).kernel x 0 y (t - X.time) = X.kernel x X.time y t := fun y =>
    (X.timeShift_kernel h x 0 y (t - X.time)).trans (by rw [add_zero, add_sub_cancel])
  unfold conjugateKernelMeasure sliceVolume
  simp only [timeShift_metric, timeShift_time, add_sub_cancel, sub_eq_zero, hk]
  rfl

end ClosedUnitRicciSource

/-- Rescaled splitting coordinates at scale one read the original coordinates at
the shifted time. -/
theorem rescaledSplittingCoordinates_one_sub {ι M : Type*} (T : ℝ) (y : ι → ℝ → M → ℝ)
    (a : ι) (t : ℝ) (x : M) : rescaledSplittingCoordinates 1 T y a (t - T) x = y a t x := by
  simp only [rescaledSplittingCoordinates, Real.sqrt_one, one_mul, div_one, add_sub_cancel]

/-- **Child 1 of T3.ConeEngine (time normalization).** The engine for rows with
pole time zero gives the engine for all rows. -/
theorem splitConeLimitTimeShift {k m Δ : ℕ} : SplitConeLimitTimeShiftStatement.{u} E k m Δ := by
  intro hzero hdim hmk hWA A X δ y hrows hself t hage
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hslab := hrows.hasRegularKernelSlab
  have hstart : ∀ i, (X i).kernelStart ≤ (X i).time - 1 := fun i => by
    have h1 := hrows.kernel_start i
    have h2 : 4 ≤ (δ i)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) (hrows.tolerance_pos i)]
      simpa only [one_div] using hrows.tolerance_le i
    simp only [splittingStart, one_pow, mul_one] at h1
    linarith only [h1, h2]
  have hε : ∀ i, δ i ∈ Ioo (0 : ℝ) 1 := fun i =>
    ⟨hrows.tolerance_pos i, (hrows.tolerance_le i).trans_lt (by norm_num)⟩
  let Z : ℕ → ClosedUnitRicciSource.{u} E := fun i => (X i).timeShift (hslab i)
  let y' : ∀ i, Fin k → ℝ → (Z i).data.M → ℝ := fun i =>
    rescaledSplittingCoordinates 1 (X i).time (y i)
  let t' : ℕ → ℝ := fun i => t i - (X i).time
  have hrowsZ : SplitStaticRows k A Z δ y' :=
    { tolerance_pos := hrows.tolerance_pos
      tolerance_tendsto := hrows.tolerance_tendsto
      tolerance_le := hrows.tolerance_le
      kernel_start := fun i => by
        change ((X i).timeShift (hslab i)).kernelStart ≤
          splittingStart ((X i).timeShift (hslab i)).time (δ i) 1
        rw [ClosedUnitRicciSource.timeShift_kernelStart, ClosedUnitRicciSource.timeShift_time]
        have h1 := hrows.kernel_start i
        simp only [splittingStart] at h1 ⊢
        linarith only [h1]
      regular := fun i => (X i).timeShift_regular (hslab i)
      entropy := fun i => by
        change -A ≤ ((X i).timeShift (hslab i)).entropy
        rw [(X i).timeShift_entropy (hslab i) (hstart i)]
        exact hrows.entropy i
      split := fun i => (X i).timeShift_split (hslab i) (hε i) (hrows.split i)
      static := fun i => (X i).timeShift_almostStatic (hslab i) (hrows.static i) }
  have hselfZ : ∀ i, IsAlmostSelfsimilar (Z i).data.S (Z i).kernel (Z i).time (δ i) 1
      (Z i).data.basepoint := fun i =>
    (X i).timeShift_selfsimilar (hslab i) (hrows.kernel_start i) (hself i)
  have hageZ : ∀ i, (Z i).time - t' i ∈ Icc (1 : ℝ) 2 := fun i => by
    change (0 : ℝ) - (t i - (X i).time) ∈ Icc (1 : ℝ) 2
    rw [zero_sub, neg_sub]
    exact hage i
  obtain ⟨L⟩ := hzero hdim hmk hWA A Z δ y' hrowsZ (fun i => rfl) hselfZ t' hageZ
  have hmeas : ∀ i, conjugateKernelMeasure (Z i).data.S.base.metric (Z i).kernel (Z i).time
      (Z i).data.basepoint (t' i) =
      conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (X i).time
        (X i).data.basepoint (t i) := fun i =>
    (X i).timeShift_conjugateKernelMeasure (hslab i) (t i) (X i).data.basepoint
  exact ⟨{ L with
    entropy_converges := L.entropy_converges.congr fun i =>
      (X (L.subsequence i)).timeShift_entropy (hslab _) (hstart _)
    age_converges := L.age_converges.congr fun i => by
      change (0 : ℝ) - (t (L.subsequence i) - (X (L.subsequence i)).time) = _
      ring
    metric_converges := fun c hc K hK hKc => by
      obtain ⟨η, hη, hconv⟩ := L.metric_converges c hc K hK hKc
      refine ⟨η, hη, fun p => ?_⟩
      convert hconv p using 1
      funext i
      exact ((X (L.subsequence i)).timeShift_rowMetricCoord (hslab _) (t _)
        (L.chart i) c).symm
    potential_converges := fun c hc => by
      convert L.potential_converges c hc using 1
      funext i z
      exact ((X (L.subsequence i)).timeShift_kernelPotential (hslab _) (t _) _ _).symm
    coordinate_converges := fun a c hc => by
      convert L.coordinate_converges a c hc using 1
      funext i z
      exact (rescaledSplittingCoordinates_one_sub _ (y _) a (t _) _).symm
    tests := fun h h0 h1 => by
      have hL := L.tests h h0 h1
      simp only [hmeas] at hL
      exact hL }⟩

end RicciFlow.Bamler.Structure
