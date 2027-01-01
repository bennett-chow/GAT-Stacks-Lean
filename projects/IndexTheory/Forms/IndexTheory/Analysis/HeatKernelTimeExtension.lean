import IndexTheory.Analysis.HeatTimeZeroExtension
import IndexTheory.Analysis.VolterraParametrix

/-! # Pairing and continuity under the common heat-kernel time extension -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace IndexTheory

/-- Applying the common time extension to an operator kernel commutes with its
integrated column pairing, including its zero values at nonpositive times. -/
theorem Volterra.colPair_heatTimeExtend {X V : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (μ : Measure X)
    (P : X → V →L[ℝ] V →L[ℝ] ℝ) (Q : ℝ → X → X → V →L[ℝ] V)
    (h : X → V) (c t : ℝ) (y : X) (b : V) :
    Volterra.colPair μ P (heatTimeExtend c Q) h t y b =
      heatTimeExtend c (fun r => Volterra.colPair μ P Q h r y b) t := by
  unfold Volterra.colPair
  by_cases ht : 0 < t
  · simp only [heatTimeExtend, ht, ↓reduceIte]
  · simp only [heatTimeExtend, ht, ↓reduceIte,
      Pi.zero_apply, _root_.zero_apply, map_zero, integral_zero]

/-- Joint positive-time continuity survives the common zero/cap extension of
an operator kernel. -/
theorem continuousOn_heatTimeExtend_kernel {X V : Type*} [TopologicalSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Q : ℝ → X → X → V →L[ℝ] V} {S : Set (X × X)} {c U : ℝ}
    (hc : 0 < c) (hcU : c < U)
    (hQ : ContinuousOn (fun z : ℝ × X × X => Q z.1 z.2.1 z.2.2) (Ioo 0 U ×ˢ S)) :
    ContinuousOn (fun z : ℝ × X × X => heatTimeExtend c Q z.1 z.2.1 z.2.2)
      (Ioi 0 ×ˢ S) := by
  have H := continuousOn_heatTimeExtend (f := fun t (xy : X × X) => Q t xy.1 xy.2) hc hcU hQ
  exact H.congr fun z hz => by
    simp only [heatTimeExtend, show 0 < z.1 from hz.1, ↓reduceIte]

end IndexTheory
