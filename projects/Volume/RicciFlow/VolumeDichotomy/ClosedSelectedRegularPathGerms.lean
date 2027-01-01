/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentCharacteristicChartIndependence
import RicciFlow.VolumeDichotomy.ClosedRegularPathsOnConnectedTimeSets

/-! # Physical paths described by the original regular charts on a time set -/
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry DifferentialGeometry.Geometry.Operator
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)
  {a b : ℝ} (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
  (σ : ℕ → ℕ) (W : ℝ) {J : Set ℝ}

local notation "R" => restrictFamily P.poleRows (Ioo a b) none

/-- A physical path in the regular part is represented at this time by an actual
negative-gradient solution for the distinguished density. The prescribed chart,
its open spatial domain and its local curve may vary with the time. -/
def HasCalibratedCharacteristicGerm (c : J → (R).flow.regularPart) (q : J) : Prop :=
  ∃ (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅) (U : Opens K.lim.Carrier) (γ : ℝ → U),
    (q : ℝ) ∈ interior K.lim.times ∧
    (let hI : (R).times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
     let v := nonterminalDensity hI (R).conjugate
     let f (r : ℝ) (y : U) := -Real.log (pullFun K.lim id v (r, y.val)) -
       (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(0-r)) - W
     ∀ᶠ r in 𝓝 (q : ℝ), HasMFDerivAt 𝓘(ℝ) (𝓡 K.lim.dim) γ r
       ((1 : ℝ →L[ℝ] ℝ).smulRight (-gradientFun ((K.lim.metric r).restrictOpen U)
         (f r) (γ r)))) ∧
    ∀ᶠ (r : J) in 𝓝 q, ∃ hr : (r : ℝ) ∈ K.lim.times,
      (c r).val = K.lim.toSpaceTime ((γ r).val, ⟨r, hr⟩)

/-- Regular physical paths are continuous wherever they have a calibrated chart germ. -/
theorem continuousAt_of_calibrated_characteristic_germ (c : J → (R).flow.regularPart) (q : J)
    (hc : P.HasCalibratedCharacteristicGerm htimes σ W c q) : ContinuousAt c q := by
  obtain ⟨K,U,γ,ht,der,rep⟩ := hc
  have openTimes : K.lim.openTimes ∈ 𝓝 (q : ℝ) := by
    filter_upwards [isOpen_interior.mem_nhds ht] with r hr
    exact ⟨interior_subset hr,mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hr)⟩
  have cont : ContinuousAt (fun r => (γ r).val) (q : ℝ) :=
    continuous_subtype_val.continuousAt.comp der.self_of_nhds.continuousAt
  apply closedChart_path_continuousAt_of_local_representation K.lim.toRegularPartChart
    c q (fun r => (γ r).val) cont openTimes
  filter_upwards [rep,continuous_subtype_val.continuousAt (x := q) openTimes] with r h hr
  obtain ⟨_,coord⟩ := h
  exact ⟨hr,Subtype.ext coord⟩

/-- Equality at any one time is equivalent to equality at every other time of
a connected set. The representing charts may change along either path. -/
theorem calibrated_regular_paths_equal_at_iff (hb : b ≤ 0) (hσ : StrictMono σ)
    {H : ℝ≥0} (conc : Q.flow.IsHConcentrated H) (connected : IsPreconnected J)
    (c d : J → (R).flow.regularPart)
    (first : ∀ q, P.HasCalibratedCharacteristicGerm htimes σ W c q)
    (second : ∀ q, P.HasCalibratedCharacteristicGerm htimes σ W d q) (s t : J) :
    c s = d s ↔ c t = d t := by
  let : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp connected
  apply closedRegularPaths_equal_at_iff c d
    (continuous_iff_continuousAt.mpr (fun q =>
      P.continuousAt_of_calibrated_characteristic_germ htimes σ W c q (first q)))
    (continuous_iff_continuousAt.mpr (fun q =>
      P.continuousAt_of_calibrated_characteristic_germ htimes σ W d q (second q))) _ s t
  intro q eq
  obtain ⟨A,U,γ,ha,vel₀,rep₀⟩ := first q
  obtain ⟨B,V,η,hb',vel₁,rep₁⟩ := second q
  obtain ⟨_,start⟩ := rep₀.self_of_nhds
  obtain ⟨_,finish⟩ := rep₁.self_of_nhds
  have hit := start.symm.trans ((congrArg Subtype.val eq).trans finish)
  have near := P.tangent_regular_characteristics_agree_on_chart_overlap conc hb htimes σ hσ
    A B U V ha hb' γ η W hit vel₀ vel₁
  filter_upwards [rep₀,rep₁,continuous_subtype_val.continuousAt (x := q) near] with r cA cB common
  obtain ⟨_,left⟩ := cA
  obtain ⟨_,right⟩ := cB
  obtain ⟨_,_,agree⟩ := common
  exact Subtype.ext (left.trans (agree.trans right.symm))

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
