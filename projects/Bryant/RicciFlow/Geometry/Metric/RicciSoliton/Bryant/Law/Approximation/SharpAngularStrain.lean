/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.RelativeAngularJets

/-! # Strict power decay of the angular Lie strain of the lifted rotations -/

noncomputable section
open Manifold Filter Metric Set Topology
open scoped ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open BryantBlueprint
namespace BryantBlueprint.NormalEndChart
local notation "E₄" => Euc 4
local notation "I₄" => 𝓘(ℝ, E₄)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

/-- The angular Lie derivative of the round metric vanishes, including the
derivatives of both projected constant test vectors. -/
theorem roundPair_rotation (A : E₄ →L[ℝ] E₄) (hA : ∀ a b, ⟪A a, b⟫_ℝ + ⟪a, A b⟫_ℝ = 0)
    {θ : E₄} (hθ : ‖θ‖ = 1) (v w : E₄) :
    let I (a b y : E₄) := ⟪polarTangent y a,polarTangent y b⟫_ℝ
    fderiv ℝ (I v w) θ (A θ) + I (A v) w θ + I v (A w) θ = 0 := by
  let I (a b y : E₄) := ⟪polarTangent y a,polarTangent y b⟫_ℝ
  let Y (t : ℝ) := θ+t • A θ
  obtain ⟨hY₀,hY,_,_,hP⟩ := rotation_angular_curve A hA hθ
  change Y 0 = θ at hY₀
  change HasDerivAt Y (A θ) 0 at hY
  change ∀ u : E₄, HasDerivAt (fun t => polarTangent (Y t) u)
    (A (angularPart θ u) - angularPart θ (A u)) 0 at hP
  have hθ₀ : θ ≠ 0 := norm_ne_zero_iff.mp (hθ.trans_ne one_ne_zero)
  have hi := (polarTangent_smoothAt v hθ₀).inner ℝ (polarTangent_smoothAt w hθ₀)
  have hd : HasDerivAt (I v w ∘ Y) (fderiv ℝ (I v w) θ (A θ)) 0 := by
    have h := (hi.differentiableAt (by simp)).hasFDerivAt
    rw [← hY₀] at h
    simpa only [hY₀] using h.comp_hasDerivAt 0 hY
  have he := (hP v).inner ℝ (hP w)
  have h := hd.unique he
  change fderiv ℝ (I v w) θ (A θ) = _ at h
  change fderiv ℝ (I v w) θ (A θ) + I (A v) w θ + I v (A w) θ = _
  rw [h]
  have hr : radialDirection θ = θ := by simp [radialDirection,hθ]
  simp only [hY₀,I,polarTangent,hr,inner_sub_left,inner_sub_right]
  linarith only [hA (angularPart θ v) (angularPart θ w)]

/-- The common radial factor disappears exactly when taking the angular Lie derivative. -/
theorem rotationStrainForm_relative (A : E₄ →L[ℝ] E₄)
    (hA : ∀ a b, ⟪A a, b⟫_ℝ + ⟪a, A b⟫_ℝ = 0) {s : ℝ} (hs : C.start < s)
    {θ : E₄} (hθ : ‖θ‖ = 1) (v w : E₄) :
    s / 4 * rotationStrainForm C.gram (s • θ) A (angularPart θ v) (angularPart θ w) =
      fderiv ℝ (C.relativeAngularError s v w) θ (A θ) +
        C.relativeAngularError s (A v) w θ + C.relativeAngularError s v (A w) θ := by
  let I (a b y : E₄) := ⟪polarTangent y a,polarTangent y b⟫_ℝ
  let F := C.normalizedAngularPair s v w
  let b := C.levelFactor s
  have hθ₀ := norm_ne_zero_iff.mp (hθ.trans_ne one_ne_zero)
  have hi : DifferentiableAt ℝ (I v w) θ :=
    ((polarTangent_smoothAt v hθ₀).inner ℝ (polarTangent_smoothAt w hθ₀)).differentiableAt (by simp)
  have hF : DifferentiableAt ℝ F θ := (C.normalizedAngularPair_smooth hs v w hθ₀).differentiableAt
    (by simp)
  have hd : fderiv ℝ (C.relativeAngularError s v w) θ (A θ) =
      fderiv ℝ F θ (A θ)-b*fderiv ℝ (I v w) θ (A θ) := by
    change fderiv ℝ (F-b • I v w) θ (A θ) = _
    have hbi : DifferentiableAt ℝ (b • I v w) θ := hi.const_smul b
    rw [fderiv_sub hF hbi,fderiv_const_smul hi]
    rfl
  rw [C.rotationStrainForm_normalized_tangential A hA hs hθ,hd]
  have h := roundPair_rotation A hA hθ v w
  change fderiv ℝ (I v w) θ (A θ) + I (A v) w θ + I v (A w) θ = 0 at h
  change _ = _ + (C.normalizedAngularPair s (A v) w θ-b*I (A v) w θ) +
    (C.normalizedAngularPair s v (A w) θ-b*I v (A w) θ)
  linear_combination b*h

/-- A fixed pair of angular slots for any prescribed skew generator has the
strict power decay inherited from the relative metric jets. -/
theorem rotation_strain_pair_strict [SigmaCompactSpace M] (hs : PositiveSolitonChart g f)
    (he : IntrinsicSphericalEndEstimates C) (hf : C.CompactTailBands)
    (A : E₄ →L[ℝ] E₄) (hA : ∀ a b, ⟪A a, b⟫_ℝ + ⟪a, A b⟫_ℝ = 0)
    (v w : E₄) {a : ℝ} (ha : a < 33 / 64) :
    ∃ B ≥ 0, ∀ᶠ s : ℝ in atTop, ∀ θ : E₄, ‖θ‖ = 1 →
      ‖s / 4 * rotationStrainForm C.gram (s • θ) A (angularPart θ v) (angularPart θ w)‖ ≤
        B * s ^ (-a) := by
  obtain ⟨d,hd,K,hK,hK'⟩ := C.relativeAngularError_jet_rate hs he hf v w 1 ha
  obtain ⟨d₁,hd₁,J,hJ,hJ'⟩ := C.relativeAngularError_jet_rate hs he hf (A v) w 0 ha
  obtain ⟨d₂,hd₂,H,hH,hH'⟩ := C.relativeAngularError_jet_rate hs he hf v (A w) 0 ha
  refine ⟨K*‖A‖+J+H,by positivity,?_⟩
  filter_upwards [hK',hJ',hH',eventually_gt_atTop C.start] with s hk hj hh hs' θ hθ
  have h₁ := hk θ (by simpa only [hθ,sub_self,abs_zero] using hd)
  have h₂ := hj θ (by simpa only [hθ,sub_self,abs_zero] using hd₁)
  have h₃ := hh θ (by simpa only [hθ,sub_self,abs_zero] using hd₂)
  rw [norm_iteratedFDeriv_one] at h₁
  rw [norm_iteratedFDeriv_zero] at h₂ h₃
  have hθA : ‖A θ‖ ≤ ‖A‖ := by simpa only [hθ,mul_one] using A.le_opNorm θ
  have hb := (ContinuousLinearMap.le_opNorm (fderiv ℝ (C.relativeAngularError s v w) θ) (A θ)).trans
    (mul_le_mul h₁ hθA (norm_nonneg _)
      (mul_nonneg hK (Real.rpow_nonneg (C.start_pos.trans hs').le _)))
  rw [C.rotationStrainForm_relative A hA hs' hθ]
  apply (norm_add_le ..).trans
  have h := (norm_add_le ..).trans (add_le_add hb h₂)
  linarith only [h,h₃]

end BryantBlueprint.NormalEndChart
