/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ShellScaling.Dyadic

/-! Sharpen the Hessian of an already selected transition using the actual chart accuracy. -/
noncomputable section
open Set Manifold Metric Filter Function
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]
  {g : SmoothRiemannianMetric (𝓡 4) M} {p : M} {Q D : RoundSphereQuotient V 3}
  {e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞}
  {e' : PartialDiffeomorph J (𝓡 4) (positiveRadius × D.Q) M ∞}

private theorem cartesian_smooth_on_band {a b ε : ℝ}
    (H : IsMarkedC1RoundShellApproximation Q g p a b ε e) (ha : 0 ≤ a) :
    ContMDiffOn (𝓡 4) (𝓡 4) ∞ (e ∘ roundShellCover Q) (openCartesianAnnulus a b) := by
  intro x hx
  have hz : x ≠ 0 := norm_ne_zero_iff.mp (ha.trans_lt hx.1).ne'
  have hsrc : roundShellCover Q x ∈ e.source := by
    apply H.source
    change a ≤ (roundShellCover Q x).1.val ∧ (roundShellCover Q x).1.val ≤ b
    rw [roundShellCover_radius Q x hz]
    exact ⟨hx.1.le,hx.2.le⟩
  exact ((e.contMDiffOn_toFun.contMDiffAt (e.open_source.mem_nhds hsrc)).comp x
    ((roundShellCover_smooth Q).contMDiffAt
      (puncturedFourSpace.isOpen.mem_nhds hz))).contMDiffWithinAt

/-- Shrink an aligned overlap to a band on which both chosen maps parameterize the original
metric. Its actual radial and Hessian bounds depend on the true smaller chart error. -/
theorem IsAlignedShellTransition.tighten {l r η t l' r' a b c d ε : ℝ} {K K' : Set V}
    {A : V ≃ₗᵢ[ℝ] V} {F : V → V} (H : IsAlignedShellTransition Q D e e' l r K η t A F)
    (h₁ : IsMarkedC1RoundShellApproximation Q g p a b ε e)
    (h₂ : IsMarkedC1RoundShellApproximation D g p c d ε e') (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hε : ε ≤ 1 / 2) (hU : openCartesianAnnulus l' r' ≤ openCartesianAnnulus l r)
    (hin : openCartesianAnnulus l' r' ≤ openCartesianAnnulus a b)
    (hout : MapsTo F (openCartesianAnnulus l' r') (openCartesianAnnulus c d)) (hK : K' ⊆ K) :
    IsAlignedShellTransition Q D e e' l' r' K' η ε A F := by
  let U := openCartesianAnnulus l' r'
  let X := e ∘ roundShellCover Q
  let Y := e' ∘ roundShellCover D
  let B := pullbackMetricCoefficients g X
  let C := pullbackMetricCoefficients g Y
  have eq (x : V) (hx : x ∈ U) : Y (F x) = X x := (H.transition x (hU hx)).2
  have hxS := cartesian_smooth_on_band h₁ ha
  have hyS := cartesian_smooth_on_band h₂ hc
  have hf x (hx : x ∈ U) := H.smooth.contDiffAt ((openCartesianAnnulus l r).isOpen.mem_nhds (hU hx))
  refine ⟨H.smooth.mono hU,H.deck,fun x hx => H.transition x (hU hx),?_,?_,
    fun x hx => H.close x (hK hx)⟩
  · intro x hx
    have hi := hin hx
    have ho := hout hx
    have hn := roundShellCover_radius Q x (norm_ne_zero_iff.mp (ha.trans_lt hi.1).ne')
    have hm := roundShellCover_radius D (F x) (norm_ne_zero_iff.mp (hc.trans_lt ho.1).ne')
    have hA := h₁.forward (roundShellCover Q x) ⟨hn ▸ hi.1.le,hn ▸ hi.2.le⟩
    have hB := h₂.forward (roundShellCover D (F x)) ⟨hm ▸ ho.1.le,hm ▸ ho.2.le⟩
    rw [hn] at hA
    rw [hm,(H.transition x (hU hx)).2] at hB
    rw [abs_sub_comm] at hB
    exact (abs_sub_le _ _ _).trans_lt (by linarith)
  · intro x hx
    have hi := hin hx
    have ho := hout hx
    have hB := (contDiffOn_pullback_metric_coefficients g (openCartesianAnnulus a b).isOpen
      hxS).contDiffAt ((openCartesianAnnulus a b).isOpen.mem_nhds hi)
    have hC := (contDiffOn_pullback_metric_coefficients g (openCartesianAnnulus c d).isOpen
      hyS).contDiffAt ((openCartesianAnnulus c d).isOpen.mem_nhds ho)
    have hmet : ∀ᶠ z in 𝓝 x, ∀ u v, B z u v = C (F z) (fderiv ℝ F z u) (fderiv ℝ F z v) := by
      filter_upwards [U.isOpen.mem_nhds hx] with z hz u v
      have heq : Y ∘ F =ᶠ[𝓝 z] X := Filter.eventually_of_mem (U.isOpen.mem_nhds hz) eq
      have hY := hyS.contMDiffAt ((openCartesianAnnulus c d).isOpen.mem_nhds (hout hz))
      exact (pullbackMetricCoefficients_fderiv_of_eventuallyEq g ((hf z hz).differentiableAt
        (by simp)) (hY.mdifferentiableAt (by simp)) heq u v).symm
    have hA := h₁.cartesian x hi.1.le hi.2.le
    have hD := h₂.cartesian (F x) ho.1.le ho.2.le
    exact norm_second_derivative_of_near_flat_pullback (hf x hx) (hB.differentiableAt (by simp))
      (hC.differentiableAt (by simp)) (fun u v => g.symm _ _ _) hmet hε hA.1.le hD.1.le
      hA.2.le hD.2.le

end DifferentialGeometry.FourManifold
