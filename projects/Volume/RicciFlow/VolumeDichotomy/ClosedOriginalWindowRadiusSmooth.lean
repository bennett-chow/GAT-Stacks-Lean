/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowSourceBounds
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasWindow
import RicciFlow.Bamler.MetricFlow.ConvergenceChartRegularClauses
import RicciFlow.Bamler.MetricFlow.PointConvergenceCongr

/-! # Positive original radii give actual smooth convergence on a buffered window

Only actual original curvature radii and pointed Nash entropies enter the
quantitative assumptions. The chart witnesses are constructed on the genuine
support restrictions; no positive-radius regularity principle is assumed.
-/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Geometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume Bamler Bamler.MetricFlow
open Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u v
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
section InteriorWitness
variable {I : Option ℕ → Set ℝ} {P₀ : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C₀ : Correspondence.{u, v} (fun o => (P₀ o).flow) A} {J : Set ℝ}
  {hI₀ : ∀ o, (P₀ o).times.OrdConnected} {hIn₀ : ∀ o, (P₀ o).times.Nontrivial}
  {hc₀ : RegularPartsCompatible P₀}

private theorem window_isSmoothAt_of_chart_bounds
    (X : ∀ o, (P₀ o).flow.SpaceTime)
    (hx : C₀.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) J)
    (htop : ∃ s ∈ I none, ((X none).time : ℝ) < s)
    {r α : ℝ} (hr : 0 < r) (hα : 0 < α)
    (hc : ∀ᶠ k in atTop, ∃ (ψ : (P₀ (some k)).flow.RegularChart) (y : ψ.Carrier)
      (ht : ((X (some k)).time : ℝ) ∈ ψ.times),
      ψ.toSpaceTime (y, ⟨_, ht⟩) = X (some k) ∧
      (ψ.toChartFlow y (X (some k)).time).Bounds r α ∧
      Icc (((X (some k)).time : ℝ) - r ^ 2) ((X (some k)).time + r ^ 2) ⊆ ψ.openTimes) :
    IsSmoothAt C₀ J hI₀ hIn₀ hc₀ (X none) := by
  have hall : ∀ᶠ k in atTop,
      X (some k) ∈ (P₀ (some k)).flow.regularPart ∧
      RegularUnscathed hI₀ hIn₀ hc₀ (some k) (X (some k)) (r / 2) ∧
      RegularCurvatureBound hI₀ hIn₀ hc₀ (some k) (X (some k)) (r / 2) ∧
      ENNReal.ofReal α ≤ regularBallVolume hI₀ hIn₀ hc₀ (some k) (X (some k)) (r / 2) := by
    filter_upwards [hc] with k hk
    obtain ⟨ψ, y, ht, he, hb, hw⟩ := hk
    exact he ▸ regularClauses_of_bounds hI₀ hIn₀ hc₀ ψ y ht hr hb hw
  exact ⟨{
    scale := r / 2
    scale_pos := half_pos hr
    point := fun k => X (some k)
    converges := hx.congr_eventually (x := X)
      (y := extend (X none) (fun k => X (some k))) rfl (Eventually.of_forall fun _ => rfl)
    regular := hall.mono fun _ h => h.1
    unscathed := hall.mono fun _ h => h.2.1
    curvature := hall.mono fun _ h => h.2.2.1
    volume := (ENNReal.ofReal_pos.mpr hα).trans_le
      (le_liminf_of_le (by isBoundedDefault) (hall.mono fun _ h => h.2.2.2))
    terminal := fun hm => by
      obtain ⟨s, hs, hst⟩ := htop
      exact (not_le_of_gt hst (hm.2 hs)).elim }⟩

end InteriorWitness

variable {n : ℕ} [NeZero n] {N : Type u} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
  [T2Space N] [CompactSpace N] [ConnectedSpace N]
  {h B : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
private local instance : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩

/-- A uniform positive original radius and an actual fixed-age pointed Nash
floor yield a genuine smooth-convergence witness. Source times may vary and
only converge to the target time. All chart and volume witnesses are derived. -/
theorem original_window_isSmoothAt_of_eventually_radius_entropy
    (P : ClosedNoncollapsedLimitPresentation (E := EuclideanSpace ℝ (Fin n)) (N := N) hh B Q)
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
  have ht := (htimes none).le (X none).time.2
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
  apply window_isSmoothAt_of_chart_bounds (hI₀ := hI)
    (hIn₀ := fun o => hIn o ⟨_, (X o).time.2⟩) (hc₀ := hc) X hx htop hρ hα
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
  exact (closed_original_window_source_chart_bounds hh (P.depth k) (P.metric k)
    (P.ricciFlow k) (P.pole k) inter_subset_right (hI (some k)) hleft hbefore
    (X (some k)) hρ hscale hs
    (((ENNReal.ofReal_lt_ofReal_iff hL).mpr hρL).trans_le hkr) hw hkN).2

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
