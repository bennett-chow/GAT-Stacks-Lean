/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.AngularSpeedJets
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.GramJetReconstruction

/-! # All spatial derivatives of the rescaled soliton metrics in the fixed chart

At each order the Ricci and scalar derivatives come from intrinsic curvature
bounds. The scalar gains one derivative because its first derivative has no
connection correction. The soliton evolution controls every level-metric jet
with an axial slot, and the fixed-height hypotheses control the pure angular jets.
-/

noncomputable section
open Manifold Filter Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Cart)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M] [T3Space M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
local notation "Two" => Tensor0SField (I := I₄) (M := M) ∞ 2

private theorem polarMetricJets_on_source (C : NormalEndChart g f) (hsol : PositiveSolitonChart g f)
    (hc : C.ScaledCurvatureEstimates) (hrd : C.UniformRoundLimit) (ha : C.BoundedAngularMetricJets)
    (hscalar : Tendsto (fun x => ‖x‖ * metricScalarAt g (C.chart x))
      (comap (norm : Cart → ℝ) atTop) (𝓝 (3 / 2 : ℝ)))
    {ι : Type*} {L : Filter ι} {R t : ι → ℝ} {y : ι → Cart} {T : ℝ} {Y : Cart}
    (hR : Tendsto R L atTop) (ht : Tendsto t L (𝓝 T)) (hy : Tendsto y L (𝓝 Y))
    (hT : T < 1) (hY : Y ≠ 0) (hpos : ∀ i, 0 < R i)
    (hreg : ∀ i, y i ≠ 0 ∧ C.start < movingHeight (R i) (t i) (Real.log ‖y i‖))
    (n : ℕ) : MovingJetBound L y n (fun i => polarGramModel C (R i) (t i)) := by
  let P i := (nonempty_pullbackGerm (normalMovingChart C (R i) (t i) (hpos i))
    (scaleMetric (R i)⁻¹ (inv_pos.mpr (hpos i)) g) (0 : Two) (isCompact_singleton (x := y i))
    (singleton_subset_iff.mpr (mem_normalMovingChart C (hpos i) (hreg i).1 (hreg i).2))).some
  have hP i : y i ∈ (P i).region := (P i).covers (mem_singleton _)
  let p := logPolarParameter ∘ y
  let P₀ := logPolarParameter Y
  have hp : Tendsto p L (𝓝 P₀) := (logPolarParameter_smooth hY).continuousAt.tendsto.comp hy
  have hu (x : Cart) (hx : x ≠ 0) : (logPolarParameter x).2 ≠ 0 := norm_ne_zero_iff.mp
    ((NormalEndChart.norm_radialDirection (norm_pos_iff.mpr hx)).trans_ne one_ne_zero)
  have he : pointFromLogPolar ∘ p = y := funext fun i => pointFromLogPolar_parameter (hreg i).1
  have hsmall : ∀ᶠ i in L, polarOriginalScalar C (R i) (t i) (y i) < 1 :=
    (tendsto_moving_scalar_zero C hscalar hR ht hy hT hY).eventually (gt_mem_nhds zero_lt_one)
  induction n with
  | zero => exact polarGramModel_zero C hrd hscalar hR ht hy hT hY
  | succ n ih =>
    obtain ⟨hRic,hSc⟩ := moving_ricci_scalar_jets C hc hrd hscalar hR ht hy hT hY hpos P hP ih
    let V := fun i x => (1 - polarOriginalScalar C (R i) (t i) x)⁻¹
    have hV : SmoothMovingJets L y (n + 1) V := by
      refine ⟨?_,moving_reciprocal_speed_jets C hscalar hR ht hy hT hY hpos P hP hSc⟩
      filter_upwards [hsmall] with i hi
      exact (contDiffAt_const.sub (polarOriginalScalar_smoothAt C (hreg i).1 (hreg i).2)).inv
        (sub_pos.mpr hi).ne'
    apply movingGram_of_levelJets C hy hY hpos hreg _ hV
    intro v w
    have hAng : MovingJetBound L (fun i => (p i).2) (n + 1)
        (fun i u => movingAngularForm C (R i) (t i) v w ((p i).1,u)) :=
      movingAngularForm_angularJets C ha hR ht hp.fst_nhds hT (.of_forall fun i =>
        NormalEndChart.norm_radialDirection (norm_pos_iff.mpr (hreg i).1)) v w (n+1)
    apply MovingJetBound.of_angular_radial
      (.of_forall fun i => movingAngularForm_smoothAt C v w (hreg i).2 (hu _ (hreg i).1)) hAng
    apply movingAngularForm_axialJets C hsol hR hp (hu Y hY) hpos P
    · intro i
      change (pointFromLogPolar ∘ p) i ∈ (P i).region
      rw [he]
      exact hP i
    · change ∀ᶠ i in L, polarOriginalScalar C (R i) (t i) ((pointFromLogPolar ∘ p) i) < 1
      rwa [he]
    · rw [he]
      exact ⟨hV.smooth,hV.bound.mono (Nat.le_succ n)⟩
    · rwa [he]

/-- Uniform bounds for all spatial derivatives from the original spherical-end hypotheses
along arbitrary varying spacetime points before the cylinder disappears. -/
theorem polarGramModel_spatial_jets (C : NormalEndChart g f) (hsol : PositiveSolitonChart g f)
    (hc : C.ScaledCurvatureEstimates) (hrd : C.UniformRoundLimit) (ha : C.BoundedAngularMetricJets)
    (hscalar : Tendsto (fun x => ‖x‖ * metricScalarAt g (C.chart x))
      (comap (norm : Cart → ℝ) atTop) (𝓝 (3 / 2 : ℝ)))
    {ι : Type*} {L : Filter ι} {R t : ι → ℝ} {y : ι → Cart} {T : ℝ} {Y : Cart}
    (hR : Tendsto R L atTop) (ht : Tendsto t L (𝓝 T)) (hy : Tendsto y L (𝓝 Y))
    (hT : T < 1) (hY : Y ≠ 0) (n : ℕ) :
    MovingJetBound L y n (fun i => polarGramModel C (R i) (t i)) := by
  let S := {i | 0 < R i ∧ y i ≠ 0 ∧ C.start < movingHeight (R i) (t i) (Real.log ‖y i‖)}
  have hS : S ∈ L := (eventually_moving_levels C hR ht hy hT hY (a := 0) (b := 2-T)
    (sub_pos.mpr hT) (by linarith)).mono fun i hi => ⟨hi.1,hi.2.1,hi.2.2.1⟩
  apply MovingJetBound.of_subtype hS
  exact polarMetricJets_on_source C hsol hc hrd ha hscalar (hR.comp tendsto_comap)
    (ht.comp tendsto_comap) (hy.comp tendsto_comap) hT hY (fun i : S => i.property.1)
    (fun i : S => i.property.2) n

end BryantLaw
