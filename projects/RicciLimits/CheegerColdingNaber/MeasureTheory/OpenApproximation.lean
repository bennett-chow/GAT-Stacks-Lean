/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.OpenApproximation
import CheegerColdingNaber.MeasureTheory.FiniteOpenPortmanteau

/-! Open target sets retain their lower limiting mass in interiors of
source preimages under the original vanishing-distortion maps. Only a.e.
measurability is required; continuity of the maps is neither assumed nor inferred. -/

noncomputable section
open Set Metric Filter TopologicalSpace
open scoped Topology ENNReal

namespace MeasureTheory.FiniteMeasure
/-- The interiors of source preimages of an open target set retain
its full lower limiting mass under weak original pushforwards and vanishing distortion. -/
theorem le_liminf_measure_interior_preimage
    (X : ℕ → Type*) [∀ n, PseudoMetricSpace (X n)] [∀ n, MeasurableSpace (X n)]
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (ν : ∀ n, FiniteMeasure (X n)) (f : ∀ n, X n → Y)
    (hf : ∀ n, AEMeasurable (f n) (ν n : Measure (X n)))
    {μ : FiniteMeasure Y} (hμ : Tendsto (fun n => (ν n).map (f n)) atTop (𝓝 μ))
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hdis : ∀ n, ∀ x y, dist (f n x) (f n y) ≤ dist x y + δ n)
    {U : Set Y} (hU : IsOpen U) :
    (μ : Measure Y) U ≤ atTop.liminf (fun n =>
      (ν n : Measure (X n)) (interior (f n ⁻¹' U))) := by
  let V : Ioi (0 : ℝ) → Set Y := fun r => (cthickening r Uᶜ)ᶜ
  have hV : Antitone V := fun _ _ h => compl_subset_compl.mpr (cthickening_mono h _)
  have hUnion : (⋃ r, V r) = U := by
    simp only [V, ← compl_iInter, iInter_subtype, mem_Ioi]
    rw [← closure_eq_iInter_cthickening, hU.isClosed_compl.closure_eq, compl_compl]
  conv_lhs => rw [← hUnion, hV.measure_iUnion]
  apply iSup_le
  intro r
  have hnear : ∀ᶠ n in atTop, δ n < (r : ℝ) := hδ.eventually (Iio_mem_nhds r.property)
  calc
    _ ≤ atTop.liminf (fun n => ((ν n).map (f n) : Measure Y) (V r)) :=
      le_liminf_measure_open_of_tendsto hμ isClosed_cthickening.isOpen_compl
    _ ≤ _ := by
      refine liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
      filter_upwards [hnear] with n hn
      rw [map_apply' _ (hf n) isClosed_cthickening.measurableSet.compl]
      exact measure_mono (preimage_eroded_subset_interior (f n) hn (hdis n) U)

end MeasureTheory.FiniteMeasure
