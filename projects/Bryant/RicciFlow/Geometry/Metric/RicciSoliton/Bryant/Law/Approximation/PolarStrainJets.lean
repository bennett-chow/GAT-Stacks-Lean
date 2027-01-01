/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.MovingTensorForm
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.SharpCartesianStrain

/-! # Uniform derivatives of the rescaled rotation strain -/

noncomputable section
open Set Filter Metric Topology Manifold
open scoped ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open BryantBlueprint BryantLaw
namespace BryantBlueprint.NormalEndChart
local notation "E₄" => Euc 4
local notation "I₄" => 𝓘(ℝ, E₄)

private def rotationSlotsCLM (A : E₄ →L[ℝ] E₄) : CartesianBilinear →L[ℝ] CartesianBilinear :=
  LinearMap.toContinuousLinearMap
    { toFun := fun T => rotationSlots T A
      map_add' := by intro T S; ext v w; simp [rotationSlots_apply]; abel
      map_smul' := by intro c T; ext v w; simp [rotationSlots_apply,mul_add] }

/-- Local smoothness of the Lie derivative in Cartesian coordinates. -/
theorem rotationStrainForm_smoothAt {G : E₄ → CartesianBilinear} {y : E₄}
    (h : ContDiffAt ℝ ∞ G y) (A : E₄ →L[ℝ] E₄) :
    ContDiffAt ℝ ∞ (fun z => rotationStrainForm G z A) y :=
  ((h.fderiv_right (m := ∞) le_rfl).clm_apply A.contDiff.contDiffAt).add
    ((rotationSlotsCLM A).contDiff.contDiffAt.comp y h)

private theorem moving_rotationStrain {ι : Type*} {L : Filter ι} {p : ι → E₄} {y : E₄}
    {G : ι → E₄ → CartesianBilinear} (hp : Tendsto p L (𝓝 y)) (A : E₄ →L[ℝ] E₄) (n : ℕ)
    (hs : ∀ᶠ i in L, ContDiffAt ℝ ∞ (G i) (p i)) (hG : MovingJetBound L p (n + 1) G) :
    MovingJetBound L p n (fun i z => rotationStrainForm (G i) z A) := by
  have hD := hs.mono fun i hi => hi.fderiv_right (m := ∞) le_rfl
  have hA : ∀ᶠ i in L, ContDiffAt ℝ ∞ A (p i) := .of_forall fun _ => A.contDiff.contDiffAt
  let B := (ContinuousLinearMap.apply ℝ CartesianBilinear (E := E₄)).flip
  have ht := hG.fderiv.bilinear (MovingJetBound.fixed A.contDiff.contDiffAt hp) B (hD.and hA)
  have hr := (hG.mono (Nat.le_succ n)).clm (rotationSlotsCLM A) hs
  apply ht.add hr
  filter_upwards [hs,hD,hA] with i hi hd ha
  exact ⟨hd.clm_apply ha,(rotationSlotsCLM A).contDiff.contDiffAt.comp _ hi⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M}
  {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

/-- Uniform bounds for all ordinary derivatives on a fixed annulus around the unit sphere. -/
theorem polarRotationStrain_boundedJets (hs : PositiveSolitonChart g f)
    (he : IntrinsicSphericalEndEstimates C) (A : E₄ →L[ℝ] E₄) :
    AngularBoundedJets (fun R y => rotationStrainForm (polarGramModel C R 0) y A) := by
  intro n
  let K := closedBall (0:E₄) 2 ∩ {y : E₄ | 1/2 ≤ ‖y‖}
  have hK : IsCompact K := (isCompact_closedBall ..).inter_right (isClosed_le
    continuous_const continuous_norm)
  let F (R : ℝ) (y : E₄) := ‖iteratedFDeriv ℝ n
    (fun z => rotationStrainForm (polarGramModel C R 0) z A) y‖
  obtain ⟨D,hD⟩ : ∃ D : ℝ, ∀ᶠ R in atTop, ∀ y ∈ K, F R y ≤ D := by
    apply compact_bound_of_product_bounds hK
    intro y hy
    have hy₀ : y ≠ 0 := by
      apply norm_pos_iff.mp
      exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hy.2
    let L := (atTop : Filter ℝ) ×ˢ 𝓝 y
    have hr : Tendsto Prod.fst L atTop := tendsto_fst
    have ht : Tendsto (fun _ : ℝ × E₄ => (0:ℝ)) L (𝓝 0) := tendsto_const_nhds
    have hp : Tendsto Prod.snd L (𝓝 y) := tendsto_snd
    have hg := eventually_moving_levels C hr ht hp (by norm_num) hy₀ (a := 0) (b := 2)
      (by norm_num) (by norm_num)
    have h := polarGramModel_spatial_jets C hs he.curvature he.uniform_round he.angular_jets
      he.scalar_leading hr ht hp (by norm_num) hy₀ (n+1)
    apply (moving_rotationStrain hp A n _ h).order le_rfl
    exact hg.mono fun p hq => polarGramModel_smoothAt C hq.1 hq.2.1 hq.2.2.1
  refine ⟨1/2,by norm_num,max D 0,le_max_right ..,?_⟩
  filter_upwards [hD] with R h y hy
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hy
  have hyK : y ∈ K := ⟨by simpa using (by linarith only [h₂] : ‖y‖ ≤ 2),
    by change 1/2 ≤ ‖y‖; linarith only [h₁]⟩
  simpa only [neg_zero,Real.rpow_zero,mul_one,F] using (h y hyK).trans (le_max_left D 0)

end BryantBlueprint.NormalEndChart
