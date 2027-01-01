/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketDensityRestriction
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketDistinguished

/-! # The same distinguished potential on the original window and strict past

Both restrictions retain the original conjugate probabilities. At unit age
the entropy-calibrated window potential is literally the global distinguished
potential minus that same W; no new normalization constant is chosen.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry Bamler Bamler.MetricFlow
open Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy
namespace ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- The original window density agrees pointwise with the distinguished
strict-past density, on exactly the same tangent point and time. -/
theorem original_window_distinguished_density_eq_strictPast
    (full : Q.times = Iic 0) {a b : ℝ} (hb : b ≤ 0)
    (htimes : (restrictFamily P.poleRows (Ioo a b) none).times = Ioo a b)
    (σ : ℕ → ℕ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    {t : ℝ} (ht : t ∈ interior K.lim.times) (x : K.lim.Carrier) :
    let R := restrictFamily P.poleRows (Ioo a b) none
    let hR : R.times.OrdConnected := htimes.symm ▸ ordConnected_Ioo
    let S := Q.restrict (Iio_subset_Iic_self (a := (0 : ℝ)))
    let hS : S.times.OrdConnected := ordConnected_Iio.inter (full.symm ▸ ordConnected_Iic)
    let inc : R.times ⊆ S.times := fun _ hs => ⟨(htimes.le hs).2.trans_le hb,hs.2⟩
    let z := K.lim.toSpaceTime (x,⟨t,interior_subset ht⟩)
    nonterminalDensity hR R.conjugate z =
      nonterminalDensity hS S.conjugate ((S.flow.restrictSpaceTimeEquiv inc z).val) := by
  intro R hR S hS inc z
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
  have hmaxS : ¬ IsGreatest S.times t := by
    intro h
    obtain ⟨r,htr,hr⟩ := exists_between (hband.2.trans_le hb)
    exact (not_le_of_gt htr) (h.2 ⟨hr,full.ge hr.le⟩)
  exact closedTangent_nonterminalDensity_restrict_chart hS S.conjugate inc hR
    (hopen.preimage continuous_subtype_val) hleft K.lim hs hmaxR hmaxS x

/-- The chart potential calibrated by W is literally the distinguished
unit-age potential calibrated by the same W, at the original chart point. -/
theorem original_window_calibrated_unit_potential_eq_distinguished
    (full : Q.times = Iic 0) {a b : ℝ} (hb : b ≤ 0)
    (htimes : (restrictFamily P.poleRows (Ioo a b) none).times = Ioo a b)
    (σ : ℕ → ℕ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (ht : (-1 : ℝ) ∈ interior K.lim.times) (x : K.lim.Carrier) (W : ℝ) :
    let R := restrictFamily P.poleRows (Ioo a b) none
    let hR : R.times.OrdConnected := htimes.symm ▸ ordConnected_Ioo
    let v := pullFun K.lim id (nonterminalDensity hR R.conjugate)
    let e : K.lim.Carrier → Q.flow.Slice ⟨-1,full.ge (by norm_num)⟩ :=
      K.lim.slice ⟨-1,interior_subset ht⟩
    show Prop from -Real.log (v (-1,x)) - (Module.finrank ℝ E : ℝ)/2 *
      Real.log (4*Real.pi*(0-(-1))) - W =
        distinguishedUnitPotential (Module.finrank ℝ E) full (e x) - W := by
  intro R hR v e
  have density := P.original_window_distinguished_density_eq_strictPast
    full hb htimes σ K ht x
  simp only [v, SmoothConvergence.pullFun, dite_eq_left (interior_subset ht), id_eq]
  rw [density]
  rfl

end ClosedNoncollapsedLimitPresentation
end RicciFlow.VolumeDichotomy
