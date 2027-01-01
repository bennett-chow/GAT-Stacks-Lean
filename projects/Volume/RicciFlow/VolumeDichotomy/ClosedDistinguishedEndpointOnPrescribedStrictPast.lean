/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedDistinguishedDensityAtPhysicalTrajectoryEndpoint
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketPotentialRestriction

/-! # Excluding disappearing strict-past tubes using the same distinguished probability -/
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic 0)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)
  (full : Q.times = Iic 0) {a b : ℝ} (hb : b ≤ 0)
  (times : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
  (σ : ℕ → ℕ) (W : ℝ)
local notation "R" => restrictFamily P.poleRows (Ioo a b) none
local notation "S" => Q.restrict (Iio_subset_Iic_self (a := (0 : ℝ)))

/-- The identity between window and native densities holds at the actual path point,
regardless of the chart supplying the local velocity. -/
theorem density_of_physical_germ_eq_original_strict_past
    (c : ℝ → (R).flow.regularPart) (t : ℝ) (germ : P.HasPhysicalCharacteristicAt times σ W c t) :
    let ord : (R).times.OrdConnected := (times none).symm ▸ ordConnected_Ioo
    let ordS : (S).times.OrdConnected := ordConnected_Iio.inter (full.symm ▸ ordConnected_Iic)
    let inc : (R).times ⊆ (S).times := fun _ ht => ⟨((times none).le ht).2.trans_le hb,ht.2⟩
    nonterminalDensity ord (R).conjugate (c t).val = nonterminalDensity ordS (S).conjugate
      (((S).flow.restrictSpaceTimeEquiv inc (c t).val).val) := by
  intro ord ordS inc
  obtain ⟨K,U,γ,ht,_,rep⟩ := germ
  obtain ⟨_,hit⟩ := rep.self_of_nhds
  rw [show (c t).val = _ from hit]
  exact P.original_window_distinguished_density_eq_strictPast full hb (times none) σ K ht (γ t).val

/-- The canonical vanishing test in the original strict-past spacetime fails for any
tube containing the image of a calibrated window path near its finite negative endpoint.
Both densities are those of the original chosen conjugate probability. -/
theorem strict_past_vanishing_tube_excluded_by_calibrated_path
    (mono : StrictMono σ) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (c : ℝ → (R).flow.regularPart) {J : Set ℝ} (pre : IsPreconnected J)
    (germs : ∀ q ∈ J, P.HasPhysicalCharacteristicAt times σ W c q) {s T : ℝ}
    (hs : s ∈ J) (neg : T < 0) (near : ∀ᶠ q in 𝓝[<] T, q ∈ J)
    (𝓢 : RicciFlowSpacetime (S).times (S).flow.regularPart) (B : Set (S).flow.regularPart) :
    let ordS : (S).times.OrdConnected := ordConnected_Iio.inter (full.symm ▸ ordConnected_Iic)
    let inc : (R).times ⊆ (S).times := fun _ ht => ⟨((times none).le ht).2.trans_le hb,ht.2⟩
    (∀ᶠ q in 𝓝[<] T, ∃ y ∈ B, ∃ z : (S).flow.regularPart, 𝓢.SurvivesTo y q z ∧
      z.val = ((S).flow.restrictSpaceTimeEquiv inc (c q).val).val) →
    ¬ 𝓢.SupTendstoZero B T (fun z => nonterminalDensity ordS (S).conjugate z.val) := by
  intro ordS inc track vanishes
  obtain ⟨d,dp,limit⟩ := P.distinguished_density_limit_at_finite_physical_endpoint hb times σ
    mono W hε good c pre germs hs neg near
  obtain ⟨δ,δp,small⟩ := vanishes (d / 2) (half_pos dp)
  have large := limit.eventually (Ioi_mem_nhds (half_lt_self dp))
  obtain ⟨t,ht,hj,⟨y,hy,z,rep,point⟩,lower⟩ := (Filter.Eventually.and
    (Ioo_mem_nhdsLT (sub_lt_self T δp)) (near.and (track.and large))).exists
  have eq := P.density_of_physical_germ_eq_original_strict_past full hb times σ W c t (germs t hj)
  change nonterminalDensity _ (R).conjugate (c t).val = nonterminalDensity ordS (S).conjugate
    (((S).flow.restrictSpaceTimeEquiv inc (c t).val).val) at eq
  rw [← point] at eq
  have above : d / 2 < nonterminalDensity _ (R).conjugate (c t).val := lower
  exact (not_lt_of_ge (above.trans_eq eq).le) (small t ht y hy z rep)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
