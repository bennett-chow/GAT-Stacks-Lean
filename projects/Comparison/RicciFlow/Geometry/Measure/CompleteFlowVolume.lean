/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.Geometry.Measure.FlowVolumeDerivative
import DifferentialGeometry.Analysis.ODE.Flow.Complete
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! Actual complete flows preserve volume on sets whose trajectories have zero divergence. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Integral.Measure
open Geometry.Connection Geometry.Operator Analysis.ODE
  Geometry.Riemannian.VolumeComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The density of the canonical complete smooth flow has the divergence
derivative at every real time, including zero and negative times. -/
theorem hasDerivAt_riemannianVolumeDensity_curveAt
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hc : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ X)
    (t : ℝ) (x : M) :
    HasDerivAt
      (fun s => riemannianVolumeDensity g
        (Diffeomorph.pullbackMetric g (curveAtDiffeomorph X X.contMDiff hc s)) x)
      (divergence (LeviCivita g) X (curveAt X hc x t) *
        riemannianVolumeDensity g
          (Diffeomorph.pullbackMetric g (curveAtDiffeomorph X X.contMDiff hc t)) x) t := by
  let Φ := curveAtDiffeomorph X X.contMDiff hc
  let Ψ : ℝ → (M ≃ₘ⟮I, I⟯ M) := fun s => Φ (s + (t - 1))
  have hode : ∀ y : M, ∀ s ∈ Ioo (0 : ℝ) 2,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun r => Ψ r y) (Ici (0 : ℝ)) s
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X (Ψ s y))) := by
    intro y s _
    exact ((curveAt_integralCurve X hc y).comp_add (t - 1) s).hasMFDerivWithinAt
  have hjoint : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞
      (fun p : ℝ × M => Ψ p.1 p.2) (Ioo (0 : ℝ) 2 ×ˢ univ) := by
    have hpair : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
        (fun p : ℝ × M => (p.1 + (t - 1), p.2)) :=
      (contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd
    exact ((contMDiff_curveAt X X.contMDiff hc).comp hpair).contMDiffOn
  have hd := hasDerivAt_riemannianVolumeDensity_flow g (fun _ => X) 2 Ψ hode hjoint
    1 (by norm_num) x
  have htime : 1 + (t - 1) = t := by ring
  dsimp only [Ψ, Φ] at hd
  rw [htime] at hd
  have hd' : HasDerivAt
      (fun s => riemannianVolumeDensity g
        (Diffeomorph.pullbackMetric g
          (curveAtDiffeomorph X X.contMDiff hc (s + (t - 1)))) x)
      (divergence (LeviCivita g) X (curveAt X hc x t) *
        riemannianVolumeDensity g
          (Diffeomorph.pullbackMetric g (curveAtDiffeomorph X X.contMDiff hc t)) x)
      (t - (t - 1)) := by simpa only [sub_sub_cancel, curveAtDiffeomorph_apply] using hd
  simpa only [Function.comp_def, id_eq, sub_add_cancel, mul_one] using
    hd'.comp t ((hasDerivAt_id t).sub_const (t - 1))

omit [I.Boundaryless] in
private theorem volume_restrict_eq_of_density_one
    (g h : SmoothRiemannianMetric I M) {U : Set M} (hU : MeasurableSet U)
    (hρ : ∀ x ∈ U, riemannianVolumeDensity g h x = 1) :
    (riemannianVolumeMeasure I M h).restrict U =
      (riemannianVolumeMeasure I M g).restrict U := by
  rw [riemannianVolumeMeasure_eq_withDensity g h, restrict_withDensity hU]
  calc
    _ = ((riemannianVolumeMeasure I M g).restrict U).withDensity (fun _ => 1) := by
      apply withDensity_congr_ae
      filter_upwards [ae_restrict_mem hU] with x hx
      rw [hρ x hx, ENNReal.ofReal_one]
    _ = _ := withDensity_one

/-- The canonical flow preserves the restricted volume of a measurable set
whenever divergence vanishes along its actual trajectories up to time T. -/
theorem measurePreserving_curveAt_restrict_of_divergence_zero
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hc : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ X)
    (T : ℝ) (hT : 0 ≤ T) (U : Set M) (hU : @MeasurableSet M (borel M) U)
    (hdiv : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) T,
      divergence (LeviCivita g) X (curveAt X hc x t) = 0) :
    letI : MeasurableSpace M := borel M
    MeasurePreserving (curveAtDiffeomorph X X.contMDiff hc T)
      ((riemannianVolumeMeasure I M g).restrict U)
      ((riemannianVolumeMeasure I M g).restrict
        ((curveAtDiffeomorph X X.contMDiff hc T) '' U)) := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let Φ := curveAtDiffeomorph X X.contMDiff hc
  have hρ (x : M) (hx : x ∈ U) :
      riemannianVolumeDensity g (Diffeomorph.pullbackMetric g (Φ T)) x = 1 := by
    let ρ : ℝ → ℝ := fun t =>
      riemannianVolumeDensity g (Diffeomorph.pullbackMetric g (Φ t)) x
    have hcρ : Continuous ρ :=
      (show Differentiable ℝ ρ from fun t =>
        (hasDerivAt_riemannianVolumeDensity_curveAt g X hc t x).differentiableAt).continuous
    have hz (t : ℝ) (ht : t ∈ Ico (0 : ℝ) T) :
        HasDerivWithinAt ρ 0 (Ici t) t := by
      have hd := hasDerivAt_riemannianVolumeDensity_curveAt g X hc t x
      rw [hdiv x hx t ⟨ht.1, ht.2.le⟩, zero_mul] at hd
      exact hd.hasDerivWithinAt
    have hh := constant_of_has_deriv_right_zero hcρ.continuousOn hz T ⟨hT, le_rfl⟩
    simpa only [ρ, Φ, curveAtDiffeomorph_zero, Diffeomorph.pullbackMetric_refl,
      riemannianVolumeDensity_self] using hh
  have hm := (measurePreserving_riemannianVolume_pullback g (Φ T)).restrict_image_emb
    (Φ T).toHomeomorph.measurableEmbedding U
  rw [volume_restrict_eq_of_density_one g (Diffeomorph.pullbackMetric g (Φ T)) hU hρ] at hm
  exact hm
/-- The canonical flow preserves the restricted volume of a measurable set
whenever divergence vanishes along its actual trajectories between zero and any real time T. -/
theorem measurePreserving_curveAt_restrict_of_divergence_zero_on_uIcc
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hc : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ X)
    (T : ℝ) (U : Set M) (hU : @MeasurableSet M (borel M) U)
    (hdiv : ∀ x ∈ U, ∀ t ∈ uIcc (0 : ℝ) T,
      divergence (LeviCivita g) X (curveAt X hc x t) = 0) :
    letI : MeasurableSpace M := borel M
    MeasurePreserving (curveAtDiffeomorph X X.contMDiff hc T)
      ((riemannianVolumeMeasure I M g).restrict U)
      ((riemannianVolumeMeasure I M g).restrict
        ((curveAtDiffeomorph X X.contMDiff hc T) '' U)) := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let Φ := curveAtDiffeomorph X X.contMDiff hc
  have hρ (x : M) (hx : x ∈ U) :
      riemannianVolumeDensity g (Diffeomorph.pullbackMetric g (Φ T)) x = 1 := by
    let ρ : ℝ → ℝ := fun t =>
      riemannianVolumeDensity g (Diffeomorph.pullbackMetric g (Φ t)) x
    have hcρ : Continuous ρ :=
      (show Differentiable ℝ ρ from fun t =>
        (hasDerivAt_riemannianVolumeDensity_curveAt g X hc t x).differentiableAt).continuous
    have hz (t : ℝ) (ht : t ∈ Ico (min (0 : ℝ) T) (max (0 : ℝ) T)) :
        HasDerivWithinAt ρ 0 (Ici t) t := by
      have hd := hasDerivAt_riemannianVolumeDensity_curveAt g X hc t x
      rw [hdiv x hx t ⟨ht.1, ht.2.le⟩, zero_mul] at hd
      exact hd.hasDerivWithinAt
    have hT := constant_of_has_deriv_right_zero hcρ.continuousOn hz T
      ⟨min_le_right _ _, le_max_right _ _⟩
    have h0 := constant_of_has_deriv_right_zero hcρ.continuousOn hz 0
      ⟨min_le_left _ _, le_max_left _ _⟩
    have hh : ρ T = ρ 0 := hT.trans h0.symm
    simpa only [ρ, Φ, curveAtDiffeomorph_zero, Diffeomorph.pullbackMetric_refl,
      riemannianVolumeDensity_self] using hh
  have hm := (measurePreserving_riemannianVolume_pullback g (Φ T)).restrict_image_emb
    (Φ T).toHomeomorph.measurableEmbedding U
  rw [volume_restrict_eq_of_density_one g (Diffeomorph.pullbackMetric g (Φ T)) hU hρ] at hm
  exact hm
end DifferentialGeometry.Integral.Measure
