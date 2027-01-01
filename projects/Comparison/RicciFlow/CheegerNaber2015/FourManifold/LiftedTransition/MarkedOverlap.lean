/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.LiftedTransition.CoverLift
import RicciFlow.CheegerNaber2015.FourManifold.LiftedTransition.Estimates
import RicciFlow.CheegerNaber2015.FourManifold.ShellPullback.Uniform

/-! Actual transitions between two marked quotient shell embeddings in a common length unit. -/
noncomputable section
open Set Manifold Metric Filter Function
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]
  {g : SmoothRiemannianMetric (𝓡 4) M} {p : M} {a b c d ε : ℝ} {Q D : RoundSphereQuotient V 3}
  {e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞}
  {e' : PartialDiffeomorph J (𝓡 4) (positiveRadius × D.Q) M ∞}

private theorem smooth_cartesian_shell (H : IsMarkedC1RoundShellApproximation Q g p a b ε e)
    (ha : 0 ≤ a) :
    ContMDiffOn (𝓡 4) (𝓡 4) ∞ (e ∘ roundShellCover Q) (openCartesianAnnulus a b) := by
  intro x hx
  have h : a < ‖x‖ ∧ ‖x‖ < b := hx
  have hz := norm_ne_zero_iff.mp (ha.trans_lt h.1).ne'
  have hπ := (roundShellCover_smooth Q).contMDiffAt
    (puncturedFourSpace.isOpen.mem_nhds (show x ∈ puncturedFourSpace from hz))
  apply ContMDiffAt.contMDiffWithinAt
  apply ContMDiffAt.comp _ _ hπ
  apply e.contMDiffOn_toFun.contMDiffAt (e.open_source.mem_nhds _)
  apply H.source
  change a ≤ (roundShellCover Q x).1.val ∧ (roundShellCover Q x).1.val ≤ b
  rw [roundShellCover_radius Q x hz]
  exact ⟨h.1.le,h.2.le⟩

/-- A single smooth Cartesian lift represents the transition throughout a buffered overlap.
The estimates include the radial mark, invertible derivative and full Hessian in common units. -/
theorem exists_lifted_transition_on_marked_overlap
    (he : IsMarkedC1RoundShellApproximation Q g p a b ε e)
    (he' : IsMarkedC1RoundShellApproximation D g p c d ε e')
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    {l r : ℝ} (hl : a ≤ l) (hr : r ≤ b) (hlr : l < r)
    (hl' : c + 2 * ε ≤ l) (hr' : r + 2 * ε ≤ d) :
    ∃ F : V → V, ContDiffOn ℝ ∞ F (openCartesianAnnulus l r) ∧
      ∀ x ∈ openCartesianAnnulus l r,
        roundShellCover D (F x) = e'.symm (e (roundShellCover Q x)) ∧
        e' (roundShellCover D (F x)) = e (roundShellCover Q x) ∧
        |‖F x‖ - ‖x‖| < 2*ε ∧
        (∀ v, ‖fderiv ℝ F x v‖ ≤ 2*‖v‖ ∧ ‖v‖ ≤ 2*‖fderiv ℝ F x v‖) ∧
        (∀ v, |‖fderiv ℝ F x v‖^2 - ‖v‖^2| ≤ 5*ε*‖v‖^2) ∧
        ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ 54*ε := by
  let U := openCartesianAnnulus l r
  let X := e ∘ roundShellCover Q
  let Y := e' ∘ roundShellCover D
  let f := e'.symm ∘ X
  let rad (x : V) := (riemannianEDistOf g (X x) p).toReal
  have hU : U ≤ openCartesianAnnulus a b := fun x hx =>
    ⟨hl.trans_lt hx.1,hx.2.trans_le hr⟩
  have hX := smooth_cartesian_shell he ha
  have hY := smooth_cartesian_shell he' hc
  have hcap (x : V) (hx : x ∈ U) : X x ∈ e'.target ∧ |(f x).1.val - ‖x‖| < 2*ε := by
    have hz : x ≠ 0 := norm_ne_zero_iff.mp ((ha.trans hl).trans_lt hx.1).ne'
    have hrad := roundShellCover_radius Q x hz
    have h₀ : roundShellCover Q x ∈ roundShell Q a b := by
      change a ≤ (roundShellCover Q x).1.val ∧ (roundShellCover Q x).1.val ≤ b
      rw [hrad]
      exact ⟨(hU hx).1.le,(hU hx).2.le⟩
    have h₁ := he.forward _ h₀
    rw [hrad] at h₁
    change |rad x - ‖x‖| < ε at h₁
    have hx' : l < ‖x‖ ∧ ‖x‖ < r := hx
    obtain ⟨ht,h₂⟩ := he'.capture (X x)
      (by change c ≤ rad x; linarith [(abs_lt.mp h₁).1])
      (by change rad x ≤ d; linarith [(abs_lt.mp h₁).2])
    change |(f x).1.val - rad x| < ε at h₂
    exact ⟨ht,(abs_sub_le _ _ _).trans_lt (by linarith)⟩
  have hf : ContMDiffOn (𝓡 4) J ∞ f U := fun x hx =>
    ((e'.contMDiffOn_invFun.contMDiffAt (e'.open_target.mem_nhds (hcap x hx).1)).comp x
      (hX.contMDiffAt ((openCartesianAnnulus a b).isOpen.mem_nhds (hU hx)))).contMDiffWithinAt
  let := simplyConnectedSpace_openCartesianAnnulus (ha.trans hl) hlr
  let z₀ : U := Classical.choice inferInstance
  obtain ⟨w,hw⟩ := D.proj_surjective (f z₀.val).2
  obtain ⟨F,hF,_,hproj⟩ := exists_smooth_roundShellCover_lift D (ha.trans hl) hlr f hf z₀ w hw
  have hmark (x : V) (hx : x ∈ U) : |‖F x‖ - ‖x‖| < 2*ε := by
    rw [← roundShellCover_radius D (F x) (hproj x hx).1, (hproj x hx).2]
    exact (hcap x hx).2
  have hbnd (x : V) (hx : x ∈ U) : F x ∈ openCartesianAnnulus c d := by
    have h := abs_lt.mp (hmark x hx)
    have hx' : l < ‖x‖ ∧ ‖x‖ < r := hx
    change c < ‖F x‖ ∧ ‖F x‖ < d
    constructor <;> linarith
  have heq (x : V) (hx : x ∈ U) : Y (F x) = X x := by
    change e' (roundShellCover D (F x)) = _
    rw [(hproj x hx).2]
    exact e'.right_inv (hcap x hx).1
  refine ⟨F,hF,fun x hx => ⟨(hproj x hx).2,heq x hx,hmark x hx,?_⟩⟩
  let A := pullbackMetricCoefficients g X
  let B := pullbackMetricCoefficients g Y
  have hF' (u : V) (hu : u ∈ U) := hF.contDiffAt (U.isOpen.mem_nhds hu)
  have hA := (contDiffOn_pullback_metric_coefficients g (openCartesianAnnulus a b).isOpen
    hX).contDiffAt ((openCartesianAnnulus a b).isOpen.mem_nhds (hU hx))
  have hB := (contDiffOn_pullback_metric_coefficients g (openCartesianAnnulus c d).isOpen
    hY).contDiffAt ((openCartesianAnnulus c d).isOpen.mem_nhds (hbnd x hx))
  have hmetric : ∀ᶠ z in 𝓝 x, ∀ u v, A z u v = B (F z) (fderiv ℝ F z u) (fderiv ℝ F z v) := by
    filter_upwards [U.isOpen.mem_nhds hx] with z hz u v
    have hgy : Y ∘ F =ᶠ[𝓝 z] X := Filter.eventually_of_mem (U.isOpen.mem_nhds hz) heq
    exact (pullbackMetricCoefficients_fderiv_of_eventuallyEq g
      ((hF' z hz).differentiableAt (by simp)) ((hY.contMDiffAt
      ((openCartesianAnnulus c d).isOpen.mem_nhds (hbnd z hz))).mdifferentiableAt (by simp))
      hgy u v).symm
  have h₁ := he.cartesian x (hU hx).1.le (hU hx).2.le
  have h₂ := he'.cartesian (F x) (hbnd x hx).1.le (hbnd x hx).2.le
  exact ⟨(derivative_bounds_of_near_flat_pullback _ hε' h₁.1.le h₂.1.le
    (fun u => hmetric.self_of_nhds u u)).1,
    norm_sq_transition_sub_le _ hε' h₁.1.le h₂.1.le (fun u => hmetric.self_of_nhds u u),
    norm_second_derivative_of_near_flat_pullback (hF' x hx) (hA.differentiableAt (by simp))
      (hB.differentiableAt (by simp)) (fun u v => g.symm _ _ _) hmetric hε' h₁.1.le h₂.1.le
      h₁.2.le h₂.2.le⟩

end DifferentialGeometry.FourManifold
