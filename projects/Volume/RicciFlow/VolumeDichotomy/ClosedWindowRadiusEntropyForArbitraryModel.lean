/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowPositiveRadius
import RicciFlow.VolumeDichotomy.ClosedOriginalStandardModelChart
import RicciFlow.VolumeDichotomy.ClosedOriginalChartBoundsSmoothness

/-! # Window regularity on the original closed approximators in any model space -/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Geometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume Bamler Bamler.MetricFlow
open Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u v
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  {h B : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
/-- A uniform positive original radius and an actual fixed-age pointed Nash
floor yield a genuine smooth-convergence witness. Source times may vary and
only converge to the target time. All chart and volume witnesses are derived. -/
theorem original_window_smooth_of_radius_entropy_general_model
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh B Q)
    {a b : ℝ} (hbh : b ≤ h) {H : ℝ≥0}
    (hS : Setting (restrictFamily P.poleRows (Ioo a b))
      (restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)) ∅ H)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b) :
    let pairs := restrictFamily P.poleRows (Ioo a b)
    let C := restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)
    let hI := hS.ordConnected_times
    let hIn := fun o => hS.nontrivial_times o
    let hc := hS.regularPartsCompatible'
    ∀ X : ∀ o, (pairs o).flow.SpaceTime,
      C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) ∅ →
      ∀ τ : ℝ, 0 < τ → a < (X none).time - τ →
      ∀ L : ℝ, 0 < L →
      (∀ᶠ k in atTop, ENNReal.ofReal L ≤
        curvatureRadius (toSolutionOn (P.metric k) (closedPoleSlab (P.depth k) h hh))
          (X (some k)).point.val (X (some k)).time) →
      ∀ Y : ℝ, (∀ᶠ k in atTop, -Y ≤ pointedNashEntropy (P.metric k)
        (heatKernelOverOfLocallySmooth (P.metric k) ordConnected_Icc
          (P.ricciFlow k).locallySmooth)
        ((X (some k)).time - τ) (X (some k)).time (X (some k)).point.val) →
      IsSmoothAt C ∅ hI (fun o => hIn o ⟨_, (X o).time.2⟩) hc (X none) := by
  classical
  intro pairs C hI hIn hc X hx τ hτ hτa L hL hrad Y hN
  let n := Module.finrank ℝ E
  have ht : ((X none).time : ℝ) ∈ Ioo a b := (htimes none).le (X none).time.2
  obtain ⟨ρ, hρ, hρL, hscale, hwindow⟩ :=
    exists_buffered_original_chart_scale ht.1 ht.2 hτ hL n
  let α := noncollapseVolumeConstant n * Real.exp (-Y) * (ρ / 2) ^ n
  have hα : 0 < α := mul_pos (mul_pos (noncollapseVolumeConstant_pos n)
    (Real.exp_pos _)) (pow_pos (half_pos hρ) _)
  have htop : ∃ s ∈ (Iic h ∩ Ioo a b), ((X none).time : ℝ) < s := by
    obtain ⟨s, hts, hsb⟩ := exists_between ht.2
    exact ⟨s, ⟨hsb.le.trans hbh, ht.1.trans hts, hsb⟩, hts⟩
  have hm := (hx.1.sub_const (ρ ^ 2)).eventually (isOpen_Ioo.mem_nhds
    (hwindow ⟨le_rfl, by linarith [sq_nonneg ρ]⟩))
  have hp := (hx.1.add_const (ρ ^ 2)).eventually (isOpen_Ioo.mem_nhds
    (hwindow ⟨by linarith [sq_nonneg ρ], le_rfl⟩))
  have hbase := (hx.1.sub_const τ).eventually
    (isOpen_Ioo.mem_nhds (show ((X none).time : ℝ) - τ ∈ Ioo a b from
      ⟨hτa, by linarith [ht.2]⟩))
  apply original_isSmoothAt_of_eventually_chart_bounds (hI := hI)
    (hIn := fun o => hIn o ⟨_, (X o).time.2⟩) (hcompat := hc) X hx htop hρ hα
  filter_upwards [hm, hp, hbase, hrad, hN] with k hkm hkp hkb hkr hkN
  have hleft : ∀ t ∈ (pairs (some k)).times,
      ∃ s ∈ (pairs (some k)).times, s < t := by
    intro t ht'
    have htt := (htimes (some k)).le ht'
    obtain ⟨s, has, hst⟩ := exists_between htt.1
    exact ⟨s, (htimes (some k)).ge ⟨has, hst.trans htt.2⟩, hst⟩
  have hbefore : ∀ t ∈ (pairs (some k)).times, t < h :=
    fun _ ht' => ((htimes (some k)).le ht').2.trans_le hbh
  have hs : Icc (((X (some k)).time : ℝ) - τ) (X (some k)).time ⊆
      (pairs (some k)).times := by
    intro u hu
    exact (htimes (some k)).ge
      ⟨hkb.1.trans_le hu.1, hu.2.trans_lt ((htimes (some k)).le (X (some k)).time.2).2⟩
  have hw : Icc (((X (some k)).time : ℝ) - ρ ^ 2) ((X (some k)).time + ρ ^ 2) ⊆
      (pairs (some k)).times := by
    intro u hu
    exact (htimes (some k)).ge ⟨hkm.1.trans_le hu.1, hu.2.trans_lt hkp.2⟩
  obtain ⟨_,ψ,y,htψ,_,hy,bounds,window⟩ :=
    closed_original_window_source_chart_bounds_of_general_model hh (P.depth k) (P.metric k)
    (P.ricciFlow k) (P.pole k) inter_subset_right (hI (some k)) hleft hbefore
    (X (some k)) hρ hscale hs
    (((ENNReal.ofReal_lt_ofReal_iff hL).mpr hρL).trans_le hkr) hw hkN
  exact ⟨ψ,y,htψ,hy,bounds,window⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
