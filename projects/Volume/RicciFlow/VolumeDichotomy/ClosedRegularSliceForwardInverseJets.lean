/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularSliceMetricTransitionJets
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Composition

/-! # Smooth convergence of the forward inverses of retracted charts -/
noncomputable section
open Set Filter DifferentialGeometry.CheegerGromovCompactness
open scoped ContDiff Topology
namespace RicciFlow.VolumeDichotomy

set_option synthInstance.maxHeartbeats 200000 in
-- Pullback convergence requires properness of a product of nested operator spaces.
/-- Smooth convergence of the backwards charts to the identity suffices for smooth
convergence of the chosen forward inverses on fixed, relatively compact neighborhoods.
The inverse maps are isometries for the Euclidean metric pulled back by the backward
maps. This provides all derivative bounds from the same chart sequence. -/
theorem closedRegularSlice_forward_inverse_jets_of_retraction
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U V Z : Set E} (uOpen : IsOpen U) (vOpen : IsOpen V) (zOpen : IsOpen Z)
    (uCompact : IsCompact (closure U)) (vCompact : IsCompact (closure V)) (vz : closure V ⊆ Z)
    (π Φ : ℕ → E → E) (smooth : ∀ i, ContDiffOn ℝ ∞ (π i) Z)
    (backward : MapCInfConvergenceOnCompacts Z π id)
    (inverse : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (Φ i) U ∧ MapsTo (Φ i) U V ∧
      ∀ x ∈ U, π i (Φ i x) = x) : MapCInfConvergenceOnCompacts U Φ id := by
  let G : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  let B (i : ℕ) (x : E) := pullbackForm (G,fderiv ℝ (π i) x)
  let standard := fun _ : E => G
  let _ : ProperSpace E := FiniteDimensional.proper ℝ E
  let _ : ProperSpace (E →L[ℝ] E →L[ℝ] ℝ) := by
    with_unfolding_all exact FiniteDimensional.proper ℝ (E →L[ℝ] E →L[ℝ] ℝ)
  let _ : ProperSpace (E →L[ℝ] E) := by
    with_unfolding_all exact FiniteDimensional.proper ℝ (E →L[ℝ] E)
  have jets := backward.pullbackForm_comp_fderiv zOpen isOpen_univ
    (mapCInfConvergence_const (U := (univ : Set E)) standard)
    smooth contDiffOn_id (fun _ => contDiffOn_const) contDiffOn_const
    (mapsTo_univ _ _) (fun _ => mapsTo_univ _ _)
  have idForm (x : E) : pullbackForm (G,fderiv ℝ (id : E → E) x) = G := by
    ext v w
    simp only [fderiv_id,pullbackForm_apply,ContinuousLinearMap.id_apply]
  have pulled : MapCInfConvergenceOnCompacts Z B standard :=
    jets.congr zOpen (fun _ _ _ => rfl) (fun x _ => (idForm x).symm)
  have sb (i : ℕ) : ContDiffOn ℝ ∞ (B i) Z :=
    pullbackForm.contDiff.comp_contDiffOn (contDiffOn_const.prodMk
      ((smooth i).fderiv_of_isOpen zOpen (by simp)))
  have euclidean : ‖G - G‖ ≤ (1 / 4 : ℝ) := by
    have zero := congrArg (fun A : E →L[ℝ] E →L[ℝ] ℝ => ‖A‖) (sub_self G)
    have hz : ‖(0 : E →L[ℝ] E →L[ℝ] ℝ)‖ = 0 := ContinuousLinearMap.opNorm_zero
    exact (zero.trans hz).le.trans (by norm_num : (0 : ℝ) ≤ 1 / 4)
  apply closedRegularSlice_transition_jets_of_metric_convergence uOpen vOpen isOpen_univ zOpen
    uCompact vCompact (subset_univ _) vz (fun _ => standard) B standard standard
    (fun _ => contDiffOn_const) sb contDiffOn_const contDiffOn_const
    (mapCInfConvergence_const standard) pulled (fun _ _ => euclidean) (fun _ _ => euclidean)
  · filter_upwards [inverse] with i row
    refine ⟨row.1,row.2.1,?_,?_⟩
    · intro x hx v w
      have px := (smooth i).differentiableOn (by simp) _ (vz (subset_closure (row.2.1 hx)))
      have fx := (row.1.differentiableOn (by simp) x hx).differentiableAt (uOpen.mem_nhds hx)
      have near : π i ∘ Φ i =ᶠ[𝓝 x] id :=
        Filter.mem_of_superset (uOpen.mem_nhds hx) (fun z hz => row.2.2 z hz)
      have deriv := near.fderiv_eq (𝕜 := ℝ)
      have pd := px.differentiableAt (zOpen.mem_nhds (vz (subset_closure (row.2.1 hx))))
      rw [fderiv_comp _ pd fx,fderiv_id] at deriv
      have val (u : E) := congrArg (fun a : E →L[ℝ] E => a u) deriv
      exact congrArg₂ (fun v w => G v w) (val v).symm (val w).symm
    · intro y _ u v
      exact real_inner_comm _ _
  · intro x hx
    apply Metric.tendsto_nhds.mpr
    intro ε pos
    obtain ⟨o,hi⟩ := backward (closure V) vCompact vz 0 (ε/2) (half_pos pos)
    filter_upwards [inverse,eventually_ge_atTop o] with i row late
    have near := hi i late 0 le_rfl (Φ i x) (subset_closure (row.2.1 hx))
    rw [mapDerivNorm,norm_iteratedFDeriv_zero] at near
    simpa only [id_eq,dist_comm (Φ i x),dist_eq_norm,row.2.2 x hx] using
      near.trans_lt (half_lt_self pos)

end RicciFlow.VolumeDichotomy
