/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.ClosedSourceWEntropy
import RicciFlow.VolumeDichotomy.ScalarClosedDiagonalLimit
import RicciFlow.Bamler.Entropy.PointedWComparison
import RicciFlow.Bamler.Entropy.Signs

/-! # A single pointed Nash lower bound on the original closed flow -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [SigmaCompactSpace N] [T2Space N] [ConnectedSpace N] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

namespace ClosedBlowupSource
/-- The same genuine heat kernel on every compact slab in the regular interval. -/
def interiorKernel (B : ClosedBlowupSource (E := E) (N := N)) : KernelFunction N := by
  let : CompactSpace N := ⟨B.closed⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [B.dimension]; norm_num⟩
  let : IsManifold 𝓘(ℝ, E) 1 N := IsManifold.of_le (n := ∞) (by decide)
  exact heatKernelOverOfLocallySmooth B.flow.family.metric ordConnected_Ioo
    (fun a ha b hb hab => (nativeRicciFlowOn_of_solutionOn_regular_subset B.flow B.isSolution
      (show Icc a b ⊆ (RealTimeInterval.closedOpen 0 B.T B.T_pos).regular from
        fun _ hs => ⟨ha.1.trans_le hs.1,hs.2.trans_lt hb.2⟩)).locallySmooth
        a ⟨le_rfl,hab⟩ b ⟨hab,le_rfl⟩ hab)

omit [SigmaCompactSpace N] [T2Space (TangentBundle 𝓘(ℝ, E) N)] in
theorem interiorKernel_spec (B : ClosedBlowupSource (E := E) (N := N)) :
    let : CompactSpace N := ⟨B.closed⟩
    let : NeZero (Module.finrank ℝ E) := ⟨by rw [B.dimension]; norm_num⟩
    ∀ a ∈ Ioo 0 B.T, ∀ b ∈ Ioo 0 B.T, a ≤ b →
      IsEvolvingHeatKernel B.flow.family.metric a b B.interiorKernel := by
  let : CompactSpace N := ⟨B.closed⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [B.dimension]; norm_num⟩
  let : IsManifold 𝓘(ℝ, E) 1 N := IsManifold.of_le (n := ∞) (by decide)
  exact forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth _ ordConnected_Ioo
    (fun a ha b hb hab => (nativeRicciFlowOn_of_solutionOn_regular_subset B.flow B.isSolution
      (show Icc a b ⊆ (RealTimeInterval.closedOpen 0 B.T B.T_pos).regular from
        fun _ hs => ⟨ha.1.trans_le hs.1,hs.2.trans_lt hb.2⟩)).locallySmooth
        a ⟨le_rfl,hab⟩ b ⟨hab,le_rfl⟩ hab)

omit [T2Space (TangentBundle 𝓘(ℝ, E) N)] in
/-- On every slab following one fixed positive reference time, every pole
and comparison scale have the same lower bound for the actual pointed Nash entropy. -/
theorem interiorKernel_nash_lower (B : ClosedBlowupSource (E := E) (N := N))
    {a : ℝ} (ha : a ∈ Ioo 0 B.T) :
    let : CompactSpace N := ⟨B.closed⟩
    ∃ L : ℝ, ∀ s t : ℝ, a ≤ s → s < t → t < B.T → ∀ x : N,
      L ≤ pointedNashEntropy B.flow.family.metric B.interiorKernel s t x := by
  let : CompactSpace N := ⟨B.closed⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [B.dimension]; norm_num⟩
  let : IsManifold 𝓘(ℝ, E) 1 N := IsManifold.of_le (n := ∞) (by decide)
  obtain ⟨L,hL⟩ := wFunctional_four_uniform_lower (B.flow.family.metric a) B.dimension B.T
  refine ⟨L,?_⟩
  intro s t has hst ht x
  have hat := has.trans_lt hst
  have hK := B.interiorKernel_spec a ha t ⟨ha.1.trans hat,ht⟩ hat.le
  have hreg : Icc a t ⊆ Ioo 0 B.T := fun _ h => ⟨ha.1.trans_le h.1,h.2.trans_lt ht⟩
  have hgo := nativeRicciFlowOn_of_solutionOn_regular_subset B.flow B.isSolution hreg
  have hg := hgo.locallySmooth a ⟨le_rfl,hat.le⟩ t ⟨hat.le,le_rfl⟩ hat.le
  have hflow : Ioo a t ⊆ (RealTimeInterval.closedOpen 0 B.T B.T_pos).regular :=
    (Ioo_subset_Icc_self.trans hreg)
  have hcarrier : Icc a t ⊆ (RealTimeInterval.closedOpen 0 B.T B.T_pos).carrier :=
    hreg.trans Ioo_subset_Ico_self
  have hsm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun y => B.interiorKernel x t y a) :=
    (hK.smooth.contMDiff_spatial le_rfl hat le_rfl).comp (contMDiff_const.prodMk contMDiff_id)
  have hpos := hK.positive a t le_rfl hat le_rfl x
  have hm := hK.mass a t le_rfl hat le_rfl x
  have hw := hL (t-a) ⟨sub_pos.mpr hat,by linarith [ha.1]⟩ _ hsm hpos hm
  have hw' : L ≤ densityWEntropy (B.flow.family.metric a) (t-a)
      (fun y => B.interiorKernel x t y a) := by
    rwa [densityWEntropy_eq_wFunctional _ (sub_pos.mpr hat) hsm hpos, B.dimension]
  have hτ : t-s ∈ Ioc 0 (t-a) := ⟨sub_pos.mpr hst,by linarith⟩
  have hmono := pointedWEntropy_antitoneOn_scale B.flow B.isSolution hK hg le_rfl hflow hcarrier x
    hτ ⟨sub_pos.mpr hat,le_rfl⟩ hτ.2
  have hN := pointedWEntropy_le_nashEntropy B.flow B.isSolution hK hg le_rfl hflow hcarrier hτ x
  simp only [sub_sub_cancel] at hmono hN
  exact (hw'.trans hmono).trans hN
end ClosedBlowupSource
end RicciFlow.VolumeDichotomy
