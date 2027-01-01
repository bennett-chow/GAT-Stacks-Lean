/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupGeometry
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RescaledPhysicalRows
import RicciFlow.Bamler.MetricFlow.RicciFlowOn

/-! # The actual finite-blowup slices are the rescaled full closed Ricci flow -/

noncomputable section
open Set Filter Function MeasureTheory Bamler Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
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

abbrev slabInclusion (n : ℕ) : Ioc a b ⊆ (B.originalPair n).times :=
  Ioc_subset_Icc_self.trans (B.actual n)

abbrev coordinate (n : ℕ) (v : Ioc a b) :
    (B.originalPair n).flow.Slice ⟨v, B.slabInclusion n v.2⟩ → S.Space :=
  (S.coords (B.originalTime n ⟨v,Ioc_subset_Icc_self v.2⟩)).symm ∘
    S.flow.pointedPhysicalPoint (t (B.index n)) (p (B.index n)) (l (B.index n))
      ⟨v, B.slabInclusion n v.2⟩

abbrev physicalPole (n : ℕ) : S.Space := B.coordinate n ⟨b,B.greatest.1⟩ (B.pole n)

theorem coordinate_edist (n : ℕ) (v : Ioc a b) (x y : (B.originalPair n).flow.Slice
    ⟨v, B.slabInclusion n v.2⟩) : edist x y = riemannianEDistOf (B.metric n v)
      (B.coordinate n v x) (B.coordinate n v y) := by
  let θ := B.originalTime n ⟨v,Ioc_subset_Icc_self v.2⟩
  let j := S.flow.pointedPhysicalPoint _ _ _ ⟨v, B.slabInclusion n v.2⟩
  have he := S.presentation.distance θ ((S.coords θ).symm (j x)) ((S.coords θ).symm (j y))
  simp only [Homeomorph.apply_symm_apply] at he
  change edist x y = riemannianEDistOf (scaleMetric (B.dilation n) (B.dilation_pos n)
    (S.solution.family.metric ((t (B.index n) : ℝ)+(v : ℝ)/B.dilation n)))
      ((S.coords θ).symm (j x)) ((S.coords θ).symm (j y))
  rw [edistOf_scale,← B.originalTime_val n ⟨v,Ioc_subset_Icc_self v.2⟩]
  rw [dilation,Real.sqrt_sq (NNReal.coe_nonneg _),ENNReal.ofReal_coe_nnreal]
  exact (S.flow.edist_pointedPhysicalPoint _ _ _ _ x y).trans
    (congrArg (fun z => (l (B.index n) : ℝ≥0∞)*z) he)

theorem coordinate_surjective (n : ℕ) (v : Ioc a b) : Surjective (B.coordinate n v) :=
  (S.coords _).symm.surjective.comp (S.flow.surjective_pointedPhysicalPoint _ _ _ _
    (S.sliceSupport_eq_univ _))

theorem coordinate_kernel (n : ℕ) {K : KernelFunction S.Space}
    (hK : IsEvolvingHeatKernel S.solution.family.metric (B.initial n) (B.terminal n) K)
    (u v : Ioc a b) (h : u ≤ v) (x : (B.originalPair n).flow.Slice ⟨v, B.slabInclusion n v.2⟩) :
    (((B.originalPair n).flow.kernel ⟨u,B.slabInclusion n u.2⟩ ⟨v, B.slabInclusion n v.2⟩ h x).map
      (B.coordinate n u)) = conjugateKernelMeasure (B.metric n) (B.normalizedKernel n K)
        v (B.coordinate n v x) u := by
  let θ (v : Ioc a b) := B.originalTime n ⟨v,Ioc_subset_Icc_self v.2⟩
  let j (v : Ioc a b) := S.flow.pointedPhysicalPoint _ _ _ ⟨v, B.slabInclusion n v.2⟩
  have hm := Measure.map_map
    (μ := (B.originalPair n).flow.kernel ⟨u,B.slabInclusion n u.2⟩ ⟨v, B.slabInclusion n v.2⟩ h x)
    (S.coords (θ u)).symm.continuous.measurable (S.flow.measurable_pointedPhysicalPoint _ _ _ _)
  apply hm.symm.trans
  apply (congrArg (Measure.map (S.coords (θ u)).symm)
    (S.flow.map_pointedPhysicalPoint_kernel _ _ _ h x)).trans
  rw [conjugateKernelMeasure_rescaled _ _ _ _ _ _ _ h,← B.originalTime_val n
    ⟨u,Ioc_subset_Icc_self u.2⟩,← B.originalTime_val n ⟨v,Ioc_subset_Icc_self v.2⟩]
  apply map_kernel_to_conjugate S (B.initial n) (B.terminal n) hK (θ u) (θ v)
  · exact S.flow.pointedPhysicalTime_le _ _ _ u.2.1.le
  · exact S.flow.pointedPhysicalTime_le _ _ _ v.2.2

variable {K : ℕ → KernelFunction S.Space}
  (hK : ∀ n, IsEvolvingHeatKernel S.solution.family.metric (B.initial n) (B.terminal n) (K n))
  (hKr : ∀ n, IsEvolvingHeatKernelOn (B.metric n) (Ioc a b) (B.normalizedKernel n (K n)))

/-- The native metric flow built from the original rescaled closed Ricci flow and its kernel. -/
def flow (n : ℕ) : MetricFlow.{u} (Ioc a b) := by
  let : PathConnectedSpace S.Space := S.pathConnectedSpace (t 0) (p 0)
  exact metricFlowOfRicciFlowOn ordConnected_Ioc (B.ricci n) (hKr n)

/-- On the full slab, including its upper face, the preexisting finite-time blowup
is identified with the native metric flow of the original rescaled closed tensors. -/
def flowIsometry (n : ℕ) :
    FlowIsometry ((B.originalPair n).flow.restrict (B.slabInclusion n)) (B.flow hKr n) := by
  let : PathConnectedSpace S.Space := S.pathConnectedSpace (t 0) (p 0)
  let j (v : Ioc a b) : ((B.originalPair n).flow.restrict (B.slabInclusion n)).Slice v ≃ᵢ
      (B.flow hKr n).Slice v := by
    let f : ((B.originalPair n).flow.restrict (B.slabInclusion n)).Slice v →
        (B.flow hKr n).Slice v := B.coordinate n v
    have hi : Isometry f := fun x y => (B.coordinate_edist n v x y).symm
    exact ⟨Equiv.ofBijective f ⟨hi.injective,B.coordinate_surjective n v⟩,hi⟩
  exact ⟨j,fun u v h x => (B.coordinate_kernel n (hK n) u v h x).trans
    (metricFlowOfRicciFlowOn_kernel ordConnected_Ioc (B.ricci n) (hKr n) h
      (B.coordinate n v x)).symm⟩

end BryantBlueprint.FirstBlowupSlab
