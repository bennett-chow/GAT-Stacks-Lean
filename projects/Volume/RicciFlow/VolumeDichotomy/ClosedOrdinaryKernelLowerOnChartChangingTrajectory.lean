/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOrdinaryKernelLocalActionOnPhysicalPaths
import RicciFlow.VolumeDichotomy.ClosedOrdinaryKernelSeedOnPhysicalPath
import RicciFlow.VolumeDichotomy.ClosedOrdinaryKernelActionAcrossChartChanges
import RicciFlow.VolumeDichotomy.ClosedPhysicalCharacteristicPotentialAcrossCharts

/-! # Gaussian lower bound along a whole surviving calibrated characteristic -/
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic 0)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

set_option maxHeartbeats 1000000 in
-- Retain the time-indexed chart embeddings at the pole and at every earlier point.
/-- The lower bound for the actual two-point heat kernel holds along an entire
surviving trajectory in the specified heat-comparison atlas. Its coefficient uses
only the conserved pole potential and the distance of the pole time from zero. -/
theorem ordinary_kernel_lower_on_chart_changing_characteristic
    {H : ℝ≥0} (conc : Q.flow.IsHConcentrated H) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    {a b : ℝ} (hb : b ≤ 0)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) (W : ℝ) (anchor : Tendsto P.unitNashAnchor atTop (𝓝 W))
    {ι : Type*}
    (K : ι → ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (i : ι) (pairs : ∀ j, HeatKernelPairTendsto (K i) (K j))
    (p : (K i).lim.Carrier) {T age : ℝ} (ht : T ∈ interior (K i).lim.times) (pos : 0 < age) :
    let R := restrictFamily P.poleRows (Ioo a b) none
    let n := (Module.finrank ℝ E : ℝ)
    let hI : R.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
    let v := nonterminalDensity hI R.conjugate
    ∀ c : ℝ → R.flow.regularPart,
      (c T).val = (K i).lim.toSpaceTime (p,⟨T,interior_subset ht⟩) →
      (∀ q ∈ Icc (T - age) T, P.HasPhysicalCharacteristicAt htimes σ W c q) →
      (∀ q ∈ Icc (T - age) T, ∃ j, ∃ y : (K j).lim.Carrier, ∃ hy : q ∈ interior (K j).lim.times,
        (c q).val = (K j).lim.toSpaceTime (y,⟨q,interior_subset hy⟩)) →
      let C := (-Real.log (v (c T).val) - n / 2 * Real.log (4 * Real.pi * (0 - T)) - W) /
        (0 - T)
      Real.exp (-(C * age / 3) - n / 2 * Real.log (4 * Real.pi * age)) ≤
        R.flow.regularPartHeatKernel (c T).val (c (T - age)).val := by
  intro R n hI v c pole path cover C
  have endIn : T ∈ Icc (T - age) T := right_mem_Icc.mpr (sub_le_self T pos.le)
  obtain ⟨δ,dp,seed⟩ := P.ordinary_kernel_near_physical_characteristic_pole conc hε good hb
    htimes σ hσ W anchor (K i) (pairs i) p ht c (path T endIn) pole
  obtain ⟨r,rp,small⟩ := exists_between (lt_min dp pos)
  have ra : r < age := small.trans_le (min_le_right _ _)
  let k (x : ℝ) := R.flow.regularPartHeatKernel (c T).val (c (T - x)).val
  have inTime (x : ℝ) (hx : x ∈ Icc r age) : T - x ∈ Icc (T - age) T :=
    ⟨sub_le_sub_left hx.2 T,sub_le_self _ (rp.le.trans hx.1)⟩
  apply closedKernel_lower_across_local_action_charts n C k rp ra.le
  · intro x hx
    have clock := P.physical_characteristicAt_time htimes σ W c _ (path _ (inTime x hx))
    have later := P.physical_characteristicAt_time htimes σ W c T (path T endIn)
    have past (q : ℝ) (hq : q ∈ R.times) : ∃ z ∈ R.times, z < q := by
      obtain ⟨z,az,zq⟩ := exists_between ((htimes none).le hq).1
      exact ⟨z,(htimes none).ge ⟨az,zq.trans ((htimes none).le hq).2⟩,zq⟩
    apply regularPartHeatKernel_nonneg hI past (c (T - x)).property
    rw [clock,later]
    exact sub_lt_self T (rp.trans_le hx.1)
  · exact seed r ⟨rp,small.trans_le (min_le_left _ _)⟩
  · intro x hx
    have time := inTime x hx
    obtain ⟨j,y,hy,eq⟩ := cover _ time
    have fixed := P.physical_characteristic_potential_equal_on_connected_set htimes σ W hε good
      hb hσ c isPreconnected_Icc path time endIn
    obtain ⟨O,op,xO,mono⟩ := P.physical_characteristic_local_fixed_pole_action conc hε good hb
      htimes σ hσ W anchor (K i) (K j) (pairs j) p (interior_subset ht) (rp.trans_le hx.1)
      hy y c (path _ time) eq C (le_of_eq (congrArg (· / (0 - T)) fixed))
    refine ⟨O,op,xO,?_⟩
    intro y hy z hz le
    simpa only [k,pole] using mono hy.2 hz.2 le

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
