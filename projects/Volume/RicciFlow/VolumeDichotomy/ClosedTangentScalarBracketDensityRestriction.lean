/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowPositiveSmoothDensity
import RicciFlow.Bamler.MetricFlow.RegularChartTimeLift
import RicciFlow.Bamler.MetricFlow.ConvergenceChartDensity

/-! # Pointwise distinguished densities under an open time restriction

The continuous nonnegative densities represent the same original conjugate
probability on the same chart slice. Their equality is pointwise, and the
lift retains the literal metric and slice map. Neither the pole nor the
normalization of the conjugate flow is changed.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry Bamler Bamler.MetricFlow
open Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy

/-- Restricting the original conjugate flow to a relatively open, left-accumulating
interval preserves its intrinsic density at every nonterminal chart point. -/
theorem closedTangent_nonterminalDensity_restrict_chart {I J : Set ℝ}
    {F : MetricFlow.{u} I} (hI : I.OrdConnected) (μ : F.ConjugateHeatFlow)
    (hJI : J ⊆ I) (hJ : J.OrdConnected)
    (hopen : IsOpen (Subtype.val ⁻¹' J : Set I))
    (hleft : ∀ t : J, IsLeftAccumulationTime J t)
    (φ : (F.restrict hJI).RegularChart) {s : ℝ} (hs : s ∈ φ.openTimes)
    (hsmJ : ¬ IsGreatest J s) (hsmI : ¬ IsGreatest I s) (p : φ.Carrier) :
    nonterminalDensity hJ (μ.restrict F hJI) (φ.toSpaceTime (p,⟨s,hs.1⟩)) =
      nonterminalDensity hI μ
        ((F.restrictSpaceTimeEquiv hJI (φ.toSpaceTime (p,⟨s,hs.1⟩))).val) := by
  let ψ := φ.liftTimeRestrictionOfLeftAccumulation hopen hleft
  have hsψ : s ∈ ψ.openTimes := by
    refine ⟨hs.1, ?_⟩
    have hm : J ∈ 𝓝[I] s := preimage_coe_mem_nhds_subtype.mp
      (hopen.mem_nhds (show (⟨s,hJI (φ.times_subset hs.1)⟩ : I) ∈
        Subtype.val ⁻¹' J from φ.times_subset hs.1))
    have hn : 𝓝[J] s = 𝓝[I] s := by
      simpa only [inter_eq_right.mpr hJI] using nhdsWithin_inter_of_mem' hm
    exact hn ▸ hs.2
  have hsmall := comap_eq_withDensity_nonterminalDensity hJ (μ.restrict F hJI) φ hs hsmJ
  have hlarge := comap_eq_withDensity_nonterminalDensity hI μ ψ hsψ hsmI
  exact RegularChart.density_eq_of_slice_eq_of_sigmaCompact ψ ψ hs.1 hs.1 _
    (continuous_nonterminalDensity hJ (μ.restrict F hJI) φ hs hsmJ)
    (continuous_nonterminalDensity hI μ ψ hsψ hsmI)
    (fun _ => nonterminalDensity_nonneg hJ (μ.restrict F hJI) _)
    (fun _ => nonterminalDensity_nonneg hI μ _) hsmall hlarge (p := p) (q := p) rfl


namespace ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- The distinguished density in an original open-window comparison is
pointwise the original tangent density, on the literal unchanged slice map.
No new conjugate flow, pole, kernel normalization or entropy constant is chosen. -/
theorem original_window_distinguished_density_eq_ambient
    (full : Q.times = Iic 0) {a b : ℝ} (hb : b ≤ 0)
    (htimes : (restrictFamily P.poleRows (Ioo a b) none).times = Ioo a b)
    (σ : ℕ → ℕ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    {t : ℝ} (ht : t ∈ interior K.lim.times) (x : K.lim.Carrier) :
    let R := restrictFamily P.poleRows (Ioo a b) none
    let hR : R.times.OrdConnected := htimes.symm ▸ ordConnected_Ioo
    let hQ : Q.times.OrdConnected := full.symm ▸ ordConnected_Iic
    let z := K.lim.toSpaceTime (x,⟨t,interior_subset ht⟩)
    nonterminalDensity hR R.conjugate z =
      nonterminalDensity hQ Q.conjugate
        ((Q.flow.restrictSpaceTimeEquiv (inter_subset_right : R.times ⊆ Q.times) z).val) := by
  intro R hR hQ z
  have hopen : IsOpen R.times := htimes.symm ▸ isOpen_Ioo
  have hleft (s : R.times) : IsLeftAccumulationTime R.times s :=
    isLeftAccumulationTime_of_isOpen hopen s.property
  have hs : t ∈ K.lim.openTimes :=
    ⟨interior_subset ht, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp ht)⟩
  have hband := htimes.le (K.lim.times_subset (interior_subset ht))
  have hmaxR : ¬ IsGreatest R.times t := by
    intro h
    obtain ⟨r,htr,hrb⟩ := exists_between hband.2
    exact (not_le_of_gt htr) (h.2 (htimes.ge ⟨hband.1.trans htr,hrb⟩))
  have hmaxQ : ¬ IsGreatest Q.times t := by
    intro h
    exact (not_le_of_gt (hband.2.trans_le hb)) (h.2 (full.ge (by norm_num)))
  exact closedTangent_nonterminalDensity_restrict_chart hQ Q.conjugate
    (inter_subset_right : R.times ⊆ Q.times) hR
    (hopen.preimage continuous_subtype_val) hleft K.lim hs hmaxR hmaxQ x

end ClosedNoncollapsedLimitPresentation

end RicciFlow.VolumeDichotomy
