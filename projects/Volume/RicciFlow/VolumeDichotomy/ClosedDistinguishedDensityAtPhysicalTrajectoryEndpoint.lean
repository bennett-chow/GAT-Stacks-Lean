/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPhysicalCharacteristicPotentialAcrossCharts
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowPositiveSmoothDensity
import RicciFlow.Bamler.Spacetime.OpenParabolic

/-! # Distinguished density at a finite negative endpoint of a calibrated trajectory -/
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
  {a b : ℝ} (hb : b ≤ 0)
  (times : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
  (σ : ℕ → ℕ) (mono : StrictMono σ) (W : ℝ)
local notation "R" => restrictFamily P.poleRows (Ioo a b) none

include hb mono

/-- The distinguished density at a physical characteristic germ is the positive
density of the same limiting regular chart. -/
theorem distinguished_density_positive_at_physical_germ
    (c : ℝ → (R).flow.regularPart) (t : ℝ) (germ : P.HasPhysicalCharacteristicAt times σ W c t) :
    let ord : (R).times.OrdConnected := (times none).symm ▸ ordConnected_Ioo
    0 < nonterminalDensity ord (R).conjugate (c t).val := by
  intro ord
  obtain ⟨K,U,γ,ht,_,rep⟩ := germ
  obtain ⟨tm,hit⟩ := rep.self_of_nhds
  have pos := (P.original_window_actual_density_positive_smooth hb times σ mono K).1.2
    (t,(γ t).val) ht
  rw [show (c t).val = _ from hit]
  simp only [SmoothConvergence.pullFun,dite_eq_left tm,id_eq] at pos
  exact pos

/-- At any finite negative endpoint approached inside a connected physical characteristic,
the distinguished density converges to a strictly positive number. No limit point of the
trajectory is assumed to exist in the spacetime. -/
theorem distinguished_density_limit_at_finite_physical_endpoint
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (c : ℝ → (R).flow.regularPart) {J : Set ℝ} (pre : IsPreconnected J)
    (germs : ∀ q ∈ J, P.HasPhysicalCharacteristicAt times σ W c q) {s T : ℝ}
    (hs : s ∈ J) (neg : T < 0) (near : ∀ᶠ q in 𝓝[<] T, q ∈ J) :
    let ord : (R).times.OrdConnected := (times none).symm ▸ ordConnected_Ioo
    let v := nonterminalDensity ord (R).conjugate
    ∃ d : ℝ, 0 < d ∧ Tendsto (fun q => v (c q).val) (𝓝[<] T) (𝓝 d) := by
  intro ord v
  let n := (Module.finrank ℝ E : ℝ)
  let F := -Real.log (v (c s).val) - n / 2 * Real.log (4 * Real.pi * (0 - s))
  let D (q : ℝ) := Real.exp (-F - n / 2 * Real.log (4 * Real.pi * (0 - q)))
  have age : (4 * Real.pi * (0 - T)) ≠ 0 :=
    (mul_pos (mul_pos (by norm_num) Real.pi_pos) (sub_pos.mpr neg)).ne'
  have arg : ContinuousAt (fun q : ℝ => 4 * Real.pi * (0 - q)) T := by fun_prop
  have logArg : ContinuousAt (fun q : ℝ => Real.log (4 * Real.pi * (0 - q))) T :=
    arg.log age
  have smooth : ContinuousAt D T := Real.continuous_exp.continuousAt.comp
    (continuousAt_const.sub (continuousAt_const.mul logArg))
  refine ⟨D T,Real.exp_pos _,(smooth.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_⟩
  filter_upwards [near] with q hq
  have eq := P.physical_characteristic_potential_equal_on_connected_set times σ W hε good
    hb mono c pre germs hq hs
  change -Real.log (v (c q).val) - n / 2 * Real.log (4 * Real.pi * (0 - q)) - W = F - W at eq
  have pos := P.distinguished_density_positive_at_physical_germ hb times σ mono W c q (germs q hq)
  exact (congrArg Real.exp (show -F - n / 2 * Real.log (4 * Real.pi * (0 - q)) =
    Real.log (v (c q).val) by linarith only [eq])).trans (Real.exp_log pos)

/-- In the uniform vanishing conclusion of Bamler II, Theorem 9.24(b), a calibrated
trajectory cannot approach a finite negative endpoint inside the transported smaller ball. -/
theorem physical_path_excludes_vanishing_distinguished_density_tube
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (c : ℝ → (R).flow.regularPart) {J : Set ℝ} (pre : IsPreconnected J)
    (germs : ∀ q ∈ J, P.HasPhysicalCharacteristicAt times σ W c q) {s T : ℝ}
    (hs : s ∈ J) (neg : T < 0) (near : ∀ᶠ q in 𝓝[<] T, q ∈ J)
    (𝓢 : RicciFlowSpacetime (R).times (R).flow.regularPart) (B : Set (R).flow.regularPart)
    (track : ∀ᶠ t in 𝓝[<] T, ∃ y ∈ B, 𝓢.SurvivesTo y t (c t)) :
    let ord : (R).times.OrdConnected := (times none).symm ▸ ordConnected_Ioo
    ¬ 𝓢.SupTendstoZero B T (fun z => nonterminalDensity ord (R).conjugate z.val) := by
  intro ord fades
  obtain ⟨d,dp,limit⟩ := P.distinguished_density_limit_at_finite_physical_endpoint hb times σ
    mono W hε good c pre germs hs neg near
  obtain ⟨δ,δp,small⟩ := fades (d / 2) (half_pos dp)
  have large := limit.eventually (Ioi_mem_nhds (half_lt_self dp))
  obtain ⟨t,ht,⟨y,hy,rep⟩,lower⟩ := (Filter.Eventually.and
    (Ioo_mem_nhdsLT (sub_lt_self T δp)) (track.and large)).exists
  exact (not_lt_of_ge (le_of_lt lower)) (small t ht y hy _ rep)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
