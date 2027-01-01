/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedMaximalRegularPathFromGerms
import RicciFlow.VolumeDichotomy.ClosedPhysicalGermOnAnOpenChartInterval

/-! # Maximal physical soliton characteristics through prescribed regular points -/
noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

section Laws
variable {a b : ℝ} (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
  (σ : ℕ → ℕ) (W : ℝ)
local notation "R" => restrictFamily P.poleRows (Ioo a b) none

/-- The physical ODE at a time depends only on the path germ. -/
theorem physical_characteristicAt_congr (q : ℝ) (c d : ℝ → (R).flow.regularPart)
    (h : P.HasPhysicalCharacteristicAt htimes σ W c q) (eq : c =ᶠ[𝓝 q] d) :
    P.HasPhysicalCharacteristicAt htimes σ W d q :=
  P.calibrated_characteristic_germ_congr htimes σ W _ _ ⟨q,mem_univ q⟩ h
    ((continuous_subtype_val.tendsto (⟨q,mem_univ q⟩ : (univ : Set ℝ))) eq)

/-- Local equality of physically represented paths propagates over any connected
time set within which each of the two ambiently defined paths solves the ODE. -/
theorem physical_characteristic_eqOn_of_meeting (hb : b ≤ 0) (hσ : StrictMono σ)
    {H : ℝ≥0} (conc : Q.flow.IsHConcentrated H) (J : Set ℝ) (pre : IsPreconnected J)
    (c d : ℝ → (R).flow.regularPart) (hc : ∀ q ∈ J, P.HasPhysicalCharacteristicAt htimes σ W c q)
    (hd : ∀ q ∈ J, P.HasPhysicalCharacteristicAt htimes σ W d q) (q : ℝ) (hq : q ∈ J)
    (same : c q = d q) : EqOn c d J := by
  have res (z : ℝ → (R).flow.regularPart) (r : J)
      (h : P.HasPhysicalCharacteristicAt htimes σ W z r) :
      P.HasCalibratedCharacteristicGerm htimes σ W (fun k : J => z k.val) r :=
    P.calibrated_characteristic_germ_restrict htimes σ W (subset_univ J)
      (fun k : (univ : Set ℝ) => z k.val) r h
  intro r hr
  exact (P.calibrated_regular_paths_equal_at_iff htimes σ W hb hσ conc pre
    (fun k : J => c k.val) (fun k : J => d k.val) (fun k => res c k (hc k k.2))
    (fun k => res d k (hd k k.2)) ⟨q,hq⟩ ⟨r,hr⟩).mp same

end Laws

/-- Continue through every chart in which the calibrated trajectory is regular.
The domain contains every open solution interval through the specified physical
point and the solution agrees with each such continuation on its entire domain. -/
theorem exists_maximal_physical_regular_characteristic
    {H : ℝ≥0} (conc : Q.flow.IsHConcentrated H) {a b : ℝ} (hb : b ≤ 0)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) (W : ℝ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (U : Opens K.lim.Carrier) {t : ℝ} (ht : t ∈ interior K.lim.times) (x : U) :
    let R := restrictFamily P.poleRows (Ioo a b) none
    let t' : K.lim.openTimes := ⟨t,interior_subset ht,
      mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp ht)⟩
    let p := K.lim.toRegularPartChart (x.val,t')
    let G := P.HasPhysicalCharacteristicAt htimes σ W
    ∃ (I : Set ℝ) (c : ℝ → R.flow.regularPart), IsOpen I ∧ IsPreconnected I ∧ t ∈ I ∧ c t = p ∧
      (∀ q ∈ I, G c q) ∧ ∀ (J : Set ℝ) (d : ℝ → R.flow.regularPart), IsOpen J →
        IsPreconnected J → t ∈ J → d t = p → (∀ q ∈ J, G d q) → J ⊆ I ∧ EqOn c d J := by
  intro R t' p G
  exact closedRegularPath_maximal_of_germ_uniqueness (fun q c => G c q)
    (P.physical_characteristicAt_congr htimes σ W)
    (fun J _ => P.physical_characteristic_eqOn_of_meeting htimes σ W hb hσ conc J) t p
    (P.exists_open_physical_characteristic_interval htimes σ W hb hσ K U ht x)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
