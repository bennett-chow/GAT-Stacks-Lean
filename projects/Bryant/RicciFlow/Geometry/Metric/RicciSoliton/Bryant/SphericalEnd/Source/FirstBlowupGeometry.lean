/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupSlab
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalRegularSlabs
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NestedPhysicalIsometry

/-! # Original Ricci flow tensors and curvature-regularity data on a first-blowup slab -/

noncomputable section
open Set Filter Function MeasureTheory Bamler Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Topology NNReal ENNReal ContDiff Manifold
universe u
namespace BryantBlueprint.FirstBlowupSlab
open MetricFlow MetricFlowPair SmoothFlow
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
private local instance : NeZero (Module.finrank ℝ (Euc 4)) := ⟨by simp [Euc]⟩
variable {S : ClosedFlowSource.{u}} {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)}
  {l : ℕ → ℝ≥0} [∀ n, NeZero (l n)] {a b : ℝ} (B : FirstBlowupSlab S t p l a b)

abbrev originalPair (n : ℕ) := S.flow.rescaledPointedPair (t (B.index n)) (p (B.index n))
  (l (B.index n))

abbrev originalTime (n : ℕ) (r : Icc a b) : Ico 0 S.endTime :=
  S.flow.pointedPhysicalTime (t (B.index n)) (p (B.index n)) (l (B.index n)) ⟨r,B.actual n r.2⟩

abbrev initial (n : ℕ) := B.originalTime n ⟨a,left_mem_Icc.mpr B.lower_lt.le⟩
abbrev terminal (n : ℕ) := B.originalTime n ⟨b,right_mem_Icc.mpr B.lower_lt.le⟩
abbrev dilation (n : ℕ) := (l (B.index n) : ℝ)^2
theorem dilation_pos (n : ℕ) : 0 < B.dilation n := sq_scale_pos

theorem originalTime_val (n : ℕ) (r : Icc a b) : (B.originalTime n r : ℝ) =
    (t (B.index n) : ℝ) + (r : ℝ) / B.dilation n := by
  change ((r : ℝ) - -((l (B.index n) : ℝ)^2 * (t (B.index n) : ℝ))) / (l (B.index n) : ℝ)^2 = _
  have hn : (l (B.index n) : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (NeZero.ne _)
  dsimp only [dilation]
  field_simp
  ring

theorem physicalTime_mem (n : ℕ) (r : Icc a b) :
    (B.originalTime n r : ℝ) ∈ Ioo 0 S.endTime := B.originalTime_val n r ▸ B.regular n r r.2

theorem initial_lt_terminal (n : ℕ) : B.initial n < B.terminal n := by
  change (B.originalTime n _ : ℝ) < (B.originalTime n _ : ℝ)
  rw [B.originalTime_val,B.originalTime_val]
  exact add_lt_add_right (div_lt_div_of_pos_right B.lower_lt (B.dilation_pos n)) _

/-- The raw slice isometry in the metric dilation of the original closed Ricci flow. -/
abbrev metric (n : ℕ) := rescaledMetricFamily S.solution.family.metric (B.dilation n)
  (B.dilation_pos n) (t (B.index n))

abbrev interval := RealTimeInterval.openClosed a b b B.greatest.1

def solution (n : ℕ) : SolutionOn (I := 𝓘(ℝ, Euc 4)) (M := S.Space) B.interval :=
  ⟨⟨B.metric n⟩⟩

private theorem slab_subset (n : ℕ) : Ioc a b ⊆
    (fun v : ℝ => (t (B.index n) : ℝ) + v / B.dilation n) ⁻¹'
      Icc (B.initial n : ℝ) (B.terminal n) := by
  intro v hv
  change (B.originalTime n _ : ℝ) ≤ _ ∧ _ ≤ (B.originalTime n _ : ℝ)
  rw [B.originalTime_val,B.originalTime_val]
  exact ⟨add_le_add_right (div_le_div_of_nonneg_right hv.1.le (B.dilation_pos n).le) _,
    add_le_add_right (div_le_div_of_nonneg_right hv.2 (B.dilation_pos n).le) _⟩

theorem ricci (n : ℕ) : RicciFlow.Geometry.Flow.IsRicciFlowOn (B.metric n) (Ioc a b) := by
  have h := (S.isRicciFlowOn_regular_slab (B.initial n) (B.terminal n)
    (B.physicalTime_mem n _).1 (B.initial_lt_terminal n).le).parabolic
    (B.dilation n) (B.dilation_pos n) (t (B.index n))
  exact ⟨h.metric_local_extension.mono (B.slab_subset n),fun r hr x v w =>
    (h.equation r (B.slab_subset n hr) x v w).mono (B.slab_subset n)⟩

abbrev normalizedKernel (n : ℕ) (K : KernelFunction S.Space) :=
  rescaledKernel (Module.finrank ℝ (Euc 4)) K (B.dilation n) (t (B.index n))

/-- Original fundamental solutions on every slab have a common pointed entropy floor
after dilation, for every choice of the two times and every spatial pole. -/
theorem exists_kernels :
    ∃ A : ℝ, ∃ K : ℕ → KernelFunction S.Space,
      (∀ n, IsEvolvingHeatKernel S.solution.family.metric (B.initial n) (B.terminal n) (K n)) ∧
      (∀ n, IsEvolvingHeatKernelOn (B.metric n) (Ioc a b) (B.normalizedKernel n (K n))) ∧
      ∀ n, ∀ u ∈ Ioc a b, ∀ v ∈ Ioc a b, u < v → ∀ x : S.Space,
        A ≤ pointedNashEntropy (B.metric n) (B.normalizedKernel n (K n)) u v x := by
  obtain ⟨A,hA⟩ := S.exists_identified_kernel_uniform_pointedNash_lower
  have hex (n : ℕ) := hA (B.initial n) (B.terminal n) (B.physicalTime_mem n _).1
    (B.initial_lt_terminal n) (S.flow.pointedPhysicalPoint _ _ _ _ (B.pole n))
  choose K hK _hrow hfloor using hex
  refine ⟨A,K,hK,?_,?_⟩
  · intro n
    let g := S.isRicciFlowOn_regular_slab (B.initial n) (B.terminal n)
      (B.physicalTime_mem n _).1 (B.initial_lt_terminal n).le
    have hKi : IsEvolvingHeatKernelOn S.solution.family.metric
        (Icc (B.initial n : ℝ) (B.terminal n)) (K n) := by
      intro s t hst hsub
      exact (hK n).restrict g.metric_local_extension (hsub (left_mem_Icc.mpr hst.le)).1 hst
        (hsub (right_mem_Icc.mpr hst.le)).2
    exact (hKi.parabolic_rescale g.metric_local_extension
      (B.dilation n) (B.dilation_pos n) (t (B.index n))).mono (B.slab_subset n)
  · intro n u hu v hv huv x
    let c := B.dilation n
    let o : ℝ := t (B.index n)
    have h := (hfloor n (o+u/c) (o+v/c) (B.slab_subset n hu).1
      (add_lt_add_right (div_lt_div_of_pos_right huv (B.dilation_pos n)) _)
      (B.slab_subset n hv).2 x).2 c (B.dilation_pos n) o
    have hc : c ≠ 0 := (B.dilation_pos n).ne'
    simpa only [add_sub_cancel_left,mul_comm c,div_mul_cancel₀ _ hc] using h

end BryantBlueprint.FirstBlowupSlab
