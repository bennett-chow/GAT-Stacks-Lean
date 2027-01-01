/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCubicTubesHeatRemovability
import RicciFlow.VolumeDichotomy.EuclideanParabolicWeyl

/-! # Pointwise recovery of a heat flow across stationary singular trajectories -/
noncomputable section
open Set Filter Metric MeasureTheory DifferentialGeometry.Integral.Measure
open scoped ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
private abbrev V := EuclideanSpace ℝ (Fin 4)
private abbrev I := Fin (Module.finrank ℝ V)

private theorem dense_compl_of_cubic_tubes {S : Set V} {C R : ℝ} (hR : 0 < R)
    (tube : ∀ r, 0 < r → r < R →
      volume (thickening r S) < ⊤ ∧ volume.real (thickening r S) ≤ C * r ^ 3) :
    Dense (closure S)ᶜ := by
  let r (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have small : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have limit : Tendsto (fun n => C * (r n)^3) atTop (𝓝 0) := by
    simpa using (small.pow 3).const_mul C
  have le : volume.real (closure S) ≤ 0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds limit
    filter_upwards [small.eventually (gt_mem_nhds hR)] with n near
    obtain ⟨finite,bound⟩ := tube _ (hr n) near
    exact (ENNReal.toReal_mono finite.ne (measure_mono (closure_subset_thickening (hr n) S))).trans
      bound
  have finite := lt_of_le_of_lt (measure_mono (closure_subset_thickening (half_pos hR) S))
    (tube _ (half_pos hR) (half_lt_self hR)).1
  have zero : volume (closure S) = 0 := by
    apply (ENNReal.toReal_eq_toReal_iff' finite.ne ENNReal.zero_ne_top).mp
    exact le_antisymm le measureReal_nonneg
  apply (volume : Measure V).dense_of_ae
  simpa only [ae_iff,notMem_compl_iff,not_not,Set.ofPred_mem_eq] using zero

/-- Space-time almost-everywhere equality identifies the original everywhere on the chart
when it is continuous on each spatial slice and jointly continuous off the closed deleted set. -/
theorem eqOn_of_spatial_continuity_off_dense_complement
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure (ℝ × X)}
    [μ.IsOpenPosMeasure] {W : Set (ℝ × X)} (openW : IsOpen W) {C : Set X} (closed : IsClosed C)
    (dense : Dense Cᶜ) {u w : ℝ × X → ℝ} (cw : ContinuousOn w W)
    (regular : ContinuousOn u (W \ (Prod.snd ⁻¹' C)))
    (slices : ∀ t, ContinuousOn (fun x => u (t, x)) (Prod.mk t ⁻¹' W)) (ae : u =ᵐ[μ.restrict W] w) :
    EqOn u w W := by
  let U := W \ (Prod.snd ⁻¹' C)
  have sub : U ⊆ W := sdiff_subset
  have equality : EqOn u w U := Measure.eqOn_open_of_ae_eq
    (ae_restrict_of_ae_restrict_of_subset sub ae) (openW.sdiff (closed.preimage continuous_snd))
    regular (cw.mono sub)
  rintro ⟨t,x⟩ hx
  let B := Prod.mk t ⁻¹' W
  have inc : Continuous (Prod.mk t : X → ℝ × X) := continuous_const.prodMk continuous_id
  have onGood : EqOn (fun y => u (t,y)) (fun y => w (t,y)) (B ∩ Cᶜ) :=
    fun y hy => equality (show (t,y) ∈ U from ⟨hy.1,hy.2⟩)
  apply onGood.of_subset_closure (slices t) (cw.comp inc.continuousOn (fun _ h => h))
    inter_subset_left _ hx
  exact fun y hy => (openW.preimage inc).inter_closure ⟨hy,dense y⟩

/-- For a bounded slice-continuous heat flow, the Weyl representative is the actual flow
even at the deleted points. Thus the original function is smooth on the full open set. -/
theorem contDiffOn_heat_of_cubic_spatial_tubes {Ω : Set (ℝ × V)} (op : IsOpen Ω)
    {S : Set V} {C R : ℝ} (hR : 0 < R) (tube : ∀ r, 0 < r → r < R →
      volume (thickening r S) < ⊤ ∧ volume.real (thickening r S) ≤ C * r ^ 3)
    {A : ℝ × V → Matrix I I ℝ} {β : ℝ × V → I → ℝ}
    (sA : ∀ i j, ContDiffOn ℝ ∞ (fun z => A z i j) Ω)
    (sB : ∀ i, ContDiffOn ℝ ∞ (fun z => β z i) Ω) (pos : ∀ z ∈ Ω, (A z).PosDef)
    {u : ℝ × V → ℝ} (meas : (letI : MeasurableSpace V := borel V
      AEStronglyMeasurable u ((volume : Measure ℝ).prod (modelHaar (E := V)))))
    (bounded : ∀ K, IsCompact K → K ⊆ Ω → ∃ B, ∀ z ∈ K, ‖u z‖ ≤ B)
    (weak : RegularityHormanderEuclideanEquation A β u (Ω \ (Prod.snd ⁻¹' closure S)))
    (regular : ContinuousOn u (Ω \ (Prod.snd ⁻¹' closure S)))
    (slices : ∀ t, ContinuousOn (fun x => u (t, x)) (Prod.mk t ⁻¹' Ω)) : ContDiffOn ℝ ∞ u Ω := by
  have eqn := regularityHormanderEuclideanEquation_of_cubic_spatial_tubes op hR tube sA sB
    meas bounded weak
  intro z hz
  obtain ⟨W,w,openW,inside,sub,smooth,ae⟩ := euclideanSmoothParabolicWeyl Ω op A β sA sB pos u
    eqn z hz
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  have eq := eqOn_of_spatial_continuity_off_dense_complement
    (μ := (volume : Measure ℝ).prod (modelHaar (E := V))) openW isClosed_closure
    (dense_compl_of_cubic_tubes hR tube) smooth.continuousOn
    (regular.mono (sdiff_subset_sdiff_left sub))
    (fun t => (slices t).mono (preimage_mono sub)) ae
  exact ((smooth.congr eq).contDiffAt (openW.mem_nhds inside)).contDiffWithinAt

end RicciFlow.VolumeDichotomy
