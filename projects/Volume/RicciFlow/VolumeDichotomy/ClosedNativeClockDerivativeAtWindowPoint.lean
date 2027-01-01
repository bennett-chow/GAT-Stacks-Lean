/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedAgeWeightedClockPotential
import RicciFlow.VolumeDichotomy.ClosedClockPotentialValue
import RicciFlow.VolumeDichotomy.ClosedRegularChartFixedClockComparison
import RicciFlow.VolumeDichotomy.ClosedUnitPotentialGradientOnWindowChartImage
import RicciFlow.VolumeDichotomy.ClosedOriginalSubsequenceSmoothLocus

/-! # Transfer the clock derivative to an arbitrary regular chart at a comparison point -/
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Entropy
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

set_option maxHeartbeats 1600000 in
-- The native chart and the comparison chart represent the identical physical point.
/-- A finite-window comparison chart through a point determines the sign of the
age-weighted derivative for every native clock chart through that point. -/
theorem native_clock_derivative_at_window_chart_image (full : Q.times = Iic 0)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (W : ℝ) (anchor : Tendsto P.unitNashAnchor atTop (𝓝 W)) {a b : ℝ} (hb : b ≤ 0)
    (times : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (mono : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅) {t : ℝ} (ht : t ∈ interior K.lim.times) (p : K.lim.Carrier) :
    let S := Q.restrict (Iio_subset_Iic_self (a := (0 : ℝ)))
    let ord : S.times.OrdConnected := ordConnected_Iio.inter (full.symm ▸ ordConnected_Iic)
    ∀ (ψ : S.flow.RegularChart) (y : ψ.Carrier) (qt : t ∈ interior ψ.times),
      K.lim.slice ⟨t,interior_subset ht⟩ p = ψ.slice ⟨t,interior_subset qt⟩ y →
      ∃ d ≤ 0, HasDerivAt (fun r => ageWeightedClockPotentialValue (Module.finrank ℝ E) W r
        (pullFun ψ id (nonterminalDensity ord S.conjugate) (r,y))) d t := by
  intro S ord ψ y qt point
  let R := restrictFamily P.poleRows (Ioo a b) none
  let hR : R.times.OrdConnected := (times none).symm ▸ ordConnected_Ioo
  let v := nonterminalDensity ord S.conjugate
  let vR := nonterminalDensity hR R.conjugate
  have op : IsOpen R.times := (times none).symm ▸ isOpen_Ioo
  let inc : R.times ⊆ S.times := fun _ hr => ⟨((times none).le hr).2.trans_le hb,hr.2⟩
  let Φ := K.lim.liftTimeRestrictionOfLeftAccumulation (F := S.flow) (hJI := inc)
    (op.preimage continuous_subtype_val) (fun u => isLeftAccumulationTime_of_isOpen op u.2)
  have eq : Φ.toSpaceTime (p,⟨t,interior_subset ht⟩) =
      ψ.toSpaceTime (y,⟨t,interior_subset qt⟩) := by
    exact congrArg (fun x => (⟨⟨t,ψ.times_subset (interior_subset qt)⟩,x⟩ : S.flow.SpaceTime)) point
  have same := regular_chart_fixed_clock_observations_agree Φ ψ
    ((P.original_strict_past_setting full conc).regularPartsCompatible' none Φ ψ) ht qt p y eq v
  have law : (fun r => pullFun K.lim id vR (r,p)) =ᶠ[𝓝 t] fun r => pullFun ψ id v (r,y) := by
    filter_upwards [isOpen_interior.mem_nhds ht,same] with r hr matchAt
    apply Eq.trans _ matchAt
    have tm : r ∈ Φ.times := interior_subset hr
    have win : r ∈ K.lim.times := interior_subset hr
    simp only [SmoothConvergence.pullFun,dite_eq_left win,dite_eq_left tm,id_eq]
    exact P.original_window_distinguished_density_eq_strictPast full hb (times none) σ K hr p
  let V : Opens K.lim.Carrier := ⊤
  let : SigmaCompactSpace V := RegularChart.sigmaCompactSpace_opens K.lim V
  obtain ⟨hd,nonpos⟩ := P.age_weighted_potential_clock_derivative hε good anchor hb times σ mono
    K V ht ⟨p,mem_univ _⟩
  refine ⟨_,nonpos,hd.congr_of_eventuallyEq ?_⟩
  filter_upwards [law] with r hr
  exact congrArg (ageWeightedClockPotentialValue (Module.finrank ℝ E) W r) hr.symm

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
