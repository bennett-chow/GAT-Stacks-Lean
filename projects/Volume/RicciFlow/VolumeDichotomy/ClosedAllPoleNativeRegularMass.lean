/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAllPoleAtlasMass
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasSliceRange

/-! # Every original later-pole law is concentrated on the native regular slice -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry Bamler Bamler.MetricFlow
open Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- On every strictly earlier slice the complement of the intrinsic dimension-four
stratum has zero mass for the prescribed closed-limit kernel, including terminal poles. -/
theorem original_kernel_null_off_native_four_slice (dim : Module.finrank ℝ E = 4)
    (full : Q.times = Iic h) (terminal : Q.HasSingletonSlice h)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4)) (h17 : BamlerUnitSplitStaticStatement E N)
    (hthree : ClosedPastThreeSplitUnitRegularity E N) :
    let S := P.originalOpenPairs none
    ∀ (a : S.times) (t : Q.times) (before : (a : ℝ) < t) (p : Q.flow.Slice t),
      let e := SliceManifold.toSlice (F := S.flow) (n := 4) a.2
      Nonempty (SliceManifold S.flow a 4) ∧
        Q.flow.kernel ⟨a,a.2.2⟩ t before.le p (range e)ᶜ = 0 := by
  intro S a t before p e
  let μ : Measure (S.flow.Slice a) := Q.flow.kernel ⟨a,a.2.2⟩ t before.le p
  let : IsProbabilityMeasure μ := (Q.flow.kernelProbability ⟨a,a.2.2⟩ t before.le p).property
  obtain ⟨σ,_,ι,_,K,_,_,_,_,_,mass⟩ :=
    P.exists_original_stable_covering_atlas_of_full_mass dim full terminal conc h17 hthree
  let s : Iio h := ⟨a,a.2.1⟩
  let V := P.originalAtlasSliceDomain σ K a 4
  have cover : μ (range (fun x : V => e x.val)) = 1 := by
    exact (congrArg μ (P.original_atlas_slice_range σ K a dim)).trans ((mass s).2 t before p)
  have one : μ (range e) = 1 := le_antisymm prob_le_one (cover.ge.trans
    (measure_mono (show range (fun x : V => e x.val) ⊆ range e from fun _ ⟨x,hx⟩ => ⟨x.val,hx⟩)))
  have live : ∀ᵐ y ∂μ, y ∈ range e := (mem_ae_iff_prob_eq_one
    (SliceManifold.isOpenEmbedding_toSlice_of_ne_zero (F := S.flow) a.2
      (by decide : 4 ≠ 0)).isOpen_range.measurableSet).mpr one
  obtain ⟨_,z,hz⟩ := live.exists
  exact ⟨⟨z⟩,ae_iff.mp live⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
