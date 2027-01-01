/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ShellScaling.Dilation
import RicciFlow.CheegerNaber2015.FourManifold.ShellPullback.Uniform

/-! Cartesian coefficients and first derivatives under simultaneous radial and metric scaling. -/
noncomputable section
open Set Manifold Metric Filter Function
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]
  (Q : RoundSphereQuotient V 3) (g : SmoothRiemannianMetric (𝓡 4) M)
  (e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞) {s : ℝ} (hs : 0 < s)

/-- Reexpress an already chosen smooth shell map in the larger length unit. -/
def rescaledRoundShellMap : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞ :=
  (roundShellDilation Q s hs).toPartialDiffeomorph.trans e

omit [IsManifold (𝓡 4) ∞ M] in
private theorem smoothAt_cover_map {x : V} (hx : x ≠ 0) (he : roundShellCover Q x ∈ e.source) :
    ContMDiffAt (𝓡 4) (𝓡 4) ∞ (e ∘ roundShellCover Q) x :=
  (e.contMDiffOn_toFun.contMDiffAt (e.open_source.mem_nhds he)).comp x
    ((roundShellCover_smooth Q).contMDiffAt (puncturedFourSpace.isOpen.mem_nhds hx))

private theorem cartesian_coefficient_eq {x : V} (hx : x ≠ 0)
    (he : roundShellCover Q (s • x) ∈ e.source) :
    let G := scaleMetric (s⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hs)) g
    let f := rescaledRoundShellMap Q e hs
    pullbackMetricCoefficients G (f ∘ roundShellCover Q) x =
      pullbackMetricCoefficients g (e ∘ roundShellCover Q) (s • x) := by
  intro G f
  let L := s • ContinuousLinearMap.id ℝ V
  have hL : ∀ y, L y = s • y := fun _ => rfl
  have hm : (e ∘ roundShellCover Q) ∘ L =ᶠ[𝓝 x] f ∘ roundShellCover Q := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (show x ∈ ({0}ᶜ : Set V) from hx)] with y hy
    exact congrArg e (roundShellDilation_cover Q hs hy).symm
  have hz : s • x ≠ 0 := smul_ne_zero hs.ne' hx
  ext u v
  have h := pullbackMetricCoefficients_fderiv_of_eventuallyEq g L.differentiableAt
    ((smoothAt_cover_map Q e hz he).mdifferentiableAt (by simp)) hm u v
  rw [L.fderiv] at h
  change G.inner _ _ _ = _
  dsimp only [G]
  erw [scaleMetric_inner]
  change s⁻¹^2 * pullbackMetricCoefficients g (f ∘ roundShellCover Q) x u v = _
  rw [← h,hL,hL,hL]
  simp only [map_smul,smul_apply,smul_eq_mul]
  field_simp

theorem rescaledRoundShellMap_cartesian {x : V} (hx : x ≠ 0)
    (he : roundShellCover Q (s • x) ∈ e.source) :
    let G := scaleMetric (s⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hs)) g
    let f := rescaledRoundShellMap Q e hs
    let A := pullbackMetricCoefficients g (e ∘ roundShellCover Q)
    let B := pullbackMetricCoefficients G (f ∘ roundShellCover Q)
    B x = A (s • x) ∧ ‖fderiv ℝ B x‖ ≤ ‖fderiv ℝ A (s • x)‖ * s := by
  intro G f A B
  let L := s • ContinuousLinearMap.id ℝ V
  have h₀ : L x ≠ 0 := smul_ne_zero hs.ne' hx
  have hπ := (roundShellCover_smooth Q).contMDiffAt (puncturedFourSpace.isOpen.mem_nhds h₀)
  have hmem := (hπ.continuousAt.comp L.continuous.continuousAt).preimage_mem_nhds
    (e.open_source.mem_nhds he)
  have h : B =ᶠ[𝓝 x] A ∘ L := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (show x ∈ ({0}ᶜ : Set V) from hx),hmem]
      with z hz hs' using cartesian_coefficient_eq Q g e hs hz hs'
  have hS : ({0}ᶜ : Set V) ∩ (roundShellCover Q ⁻¹' e.source) ∈ 𝓝 (L x) :=
    inter_mem (isOpen_compl_singleton.mem_nhds h₀)
      (hπ.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds he))
  obtain ⟨O,hO,ho,hxO⟩ := _root_.mem_nhds_iff.mp hS
  have hfO : ContMDiffOn (𝓡 4) (𝓡 4) ∞ (e ∘ roundShellCover Q) O := fun z hz =>
    (smoothAt_cover_map Q e (hO hz).1 (hO hz).2).contMDiffWithinAt
  have hA := (contDiffOn_pullback_metric_coefficients g ho hfO).contDiffAt (ho.mem_nhds hxO)
  refine ⟨h.eq_of_nhds,?_⟩
  rw [h.fderiv_eq,fderiv_comp _ (hA.differentiableAt (by simp)) L.differentiableAt,L.fderiv]
  exact ((fderiv ℝ A (L x)).opNorm_comp_le L).trans_eq (by simp [L,norm_smul,abs_of_pos hs])

end DifferentialGeometry.FourManifold
