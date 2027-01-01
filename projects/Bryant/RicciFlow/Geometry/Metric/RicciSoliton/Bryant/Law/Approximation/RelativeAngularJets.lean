/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.RelativeMetricRate
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.AngularMetricRate

/-! # Angular jets of the difference with the radially scaled round metric -/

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

/-- Remaining angular error after removing the common radial multiple of round. -/
def relativeAngularError (s : ℝ) (v w y : E₄) :=
  C.normalizedAngularPair s v w y - C.levelFactor s * ⟪polarTangent y v, polarTangent y w⟫_ℝ

private theorem projection_smul (θ v : E₄) (b : ℝ) :
    angularPart θ (b • v) = b • angularPart θ v := by
  simp [angularPart,real_inner_smul_right,smul_sub,smul_smul]

omit [T3Space M] in
private theorem levelPair_smul (s : ℝ) (θ v w : E₄) (b : ℝ) :
    C.levelPair s θ (b • v) (b • w) = b^2*C.levelPair s θ v w := by
  simp only [levelPair,angularForm,projection_smul]
  let G := C.gram (s • θ)
  change s^2*G (b • angularPart θ v) (b • angularPart θ w)/(4*s) =
    b^2*(s^2*G (angularPart θ v) (angularPart θ w)/(4*s))
  rw [G.map_smul,smul_apply,(G (angularPart θ v)).map_smul,smul_eq_mul,smul_eq_mul]
  ring

theorem relativeAngularError_smooth {s : ℝ} (hs : C.start < s) (v w : E₄) {y : E₄} (hy : y ≠ 0) :
    ContDiffAt ℝ ∞ (C.relativeAngularError s v w) y :=
  (C.normalizedAngularPair_smooth hs v w hy).sub (contDiffAt_const.mul
    ((polarTangent_smoothAt v hy).inner ℝ (polarTangent_smoothAt w hy)))

private theorem shell_ne_zero' {y : E₄} (hy : |‖y‖ - 1| < 1 / 2) : y ≠ 0 := by
  apply norm_pos_iff.mp
  linarith only [(abs_lt.mp hy).1]

/-- Relative metric errors in arbitrary fixed slots have the same sharp zeroth-order bound. -/
theorem relativeAngularError_value [SigmaCompactSpace M] (hs : PositiveSolitonChart g f)
    (he : IntrinsicSphericalEndEstimates C) (hf : C.CompactTailBands) (v w : E₄) :
    AngularPowerBound (fun s => C.relativeAngularError s v w) (33 / 64) := by
  obtain ⟨J,hJ,hJ'⟩ := C.levelMetric_relative_strict hs he hf
  let b := (1+2*‖v‖+2*‖w‖)⁻¹
  have hb : 0 < b := by dsimp only [b]; positivity
  refine ⟨1/2,by norm_num,J/b^2,by positivity,?_⟩
  filter_upwards [hJ',eventually_gt_atTop C.start] with s hb' hs' y hy
  let θ := radialDirection y
  have hθ : ‖θ‖ = 1 := norm_radialDirection (norm_pos_iff.mpr (shell_ne_zero' hy))
  have hs₀ := C.start_pos.trans hs'
  have hunit (z : E₄) (hz : 2*‖z‖ ≤ 1+2*‖v‖+2*‖w‖) : ‖angularPart θ (b • z)‖ ≤ 1 := by
    rw [projection_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hb]
    apply (mul_le_mul_of_nonneg_left (norm_angularPart_le θ z hθ) hb.le).trans
    dsimp only [b]
    rwa [inv_mul_le_iff₀ (by positivity),mul_one]
  have hv := hunit v (by linarith only [norm_nonneg w])
  have hw := hunit w (by linarith only [norm_nonneg v])
  have h := hb' θ hθ (b • v) (b • w) hv hw
  rw [C.levelPair_smul,projection_smul,projection_smul,real_inner_smul_left,
    real_inner_smul_right] at h
  let L := ⟪angularPart θ v,angularPart θ w⟫_ℝ
  have heq : b^2*C.levelPair s θ v w-C.levelFactor s*(b*(b*L)) =
      b^2*(C.levelPair s θ v w-C.levelFactor s*L) := by ring
  rw [heq,abs_mul,abs_of_nonneg (sq_nonneg b)] at h
  change |(s/4)*C.polarGram v w (s,y)-C.levelFactor s*L| ≤ _
  rw [C.normalizedPolarGram_eq_level v w hs₀]
  change |C.levelPair s θ v w-C.levelFactor s*L| ≤ J/b^2*s^(-(33/64 : ℝ))
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hb)).mp
  convert h using 1
  field_simp [hb.ne']

private theorem relativeAngularError_boundedJets (hj : C.BoundedAngularMetricJets)
    (hr : C.RoundLimit) (v w : E₄) :
    AngularBoundedJets (fun s => C.relativeAngularError s v w) := by
  intro j
  let I (x : E₄) := ⟪polarTangent x v,polarTangent x w⟫_ℝ
  have hI (x : E₄) (hx : x ≠ 0) : ContDiffAt ℝ ∞ I x :=
    (polarTangent_smoothAt v hx).inner ℝ (polarTangent_smoothAt w hx)
  let S := sphere (0 : E₄) 1
  have hS (θ : E₄) (hθ : θ ∈ S) : ‖θ‖ = 1 := by simpa [S,mem_sphere] using hθ
  have hcont : ContinuousOn (fun x => ‖iteratedFDeriv ℝ j I x‖) S := fun θ hθ =>
    ((hI θ (norm_ne_zero_iff.mp ((hS θ hθ).trans_ne one_ne_zero))).continuousAt_iteratedFDeriv
      (by simp)).norm.continuousWithinAt
  obtain ⟨K,hK⟩ := (isCompact_sphere (0 : E₄) 1).bddAbove_image hcont
  obtain ⟨J,hJ,hJ'⟩ := hj v w j
  have hb := (C.levelFactor_tendsto hr).abs.eventually (gt_mem_nhds (by norm_num : |(1:ℝ)| < 2))
  refine ⟨1/2,by norm_num,(J+2*|K|)*2^j,by positivity,?_⟩
  filter_upwards [hb,hJ',eventually_gt_atTop C.start] with s hB h₁ hs y hy
  have hr' : ∀ (a : ℝ), 0 < a → ∀ z, C.relativeAngularError s v w (a • z) =
      C.relativeAngularError s v w z := by
    intro a ha z
    have hdir : radialDirection (a • z) = radialDirection z := by
      simp [radialDirection,norm_smul,abs_of_pos ha,smul_smul,ha.ne']
    simp only [relativeAngularError,normalizedAngularPair,polarGram,polarPoint,polarTangent,hdir]
  have hθ := norm_radialDirection (norm_pos_iff.mpr (shell_ne_zero' hy))
  let θ := radialDirection y
  have hθ₀ : θ ≠ 0 := norm_ne_zero_iff.mp (hθ.trans_ne one_ne_zero)
  have hθS : θ ∈ S := by simpa only [S,mem_sphere,dist_zero_right] using hθ
  have h₀ : ‖iteratedFDeriv ℝ j (C.relativeAngularError s v w) θ‖ ≤ J+2*|K| := by
    change ‖iteratedFDeriv ℝ j (C.normalizedAngularPair s v w - C.levelFactor s • I) θ‖ ≤ _
    have hb' : ContDiffAt ℝ j (C.levelFactor s • I) θ :=
      ((hI θ hθ₀).const_smul (C.levelFactor s)).of_le (by simp)
    rw [iteratedFDeriv_sub_apply ((C.normalizedAngularPair_smooth hs v w hθ₀).of_le (by simp))
      hb',iteratedFDeriv_const_smul_apply ((hI θ hθ₀).of_le (by simp))]
    apply (norm_sub_le ..).trans (add_le_add (h₁ θ hθ) _)
    rw [norm_smul]
    have hk : ‖iteratedFDeriv ℝ j I θ‖ ≤ |K| := (hK ⟨θ,hθS,rfl⟩).trans (le_abs_self _)
    exact mul_le_mul hB.le hk (norm_nonneg _) (by norm_num)
  simpa only [neg_zero,Real.rpow_zero,mul_one] using
    (norm_iteratedFDeriv_shell _ j hr'
      (fun z hz => C.relativeAngularError_smooth hs v w hz) hy).trans
      (mul_le_mul_of_nonneg_right h₀ (by positivity))

/-- All fixed angular derivatives converge with any exponent strictly below `33/64`. -/
theorem relativeAngularError_jet_rate [SigmaCompactSpace M] (hs : PositiveSolitonChart g f)
    (he : IntrinsicSphericalEndEstimates C) (hf : C.CompactTailBands)
    (v w : E₄) (j : ℕ) {a : ℝ} (ha : a < 33 / 64) :
    AngularPowerBound (fun s => iteratedFDeriv ℝ j (C.relativeAngularError s v w)) a := by
  apply AngularPowerBound.iteratedFDeriv_of_boundedJets j (by norm_num : (0:ℝ) < 33/64) ha
    (C.relativeAngularError_value hs he hf v w) _
    (C.relativeAngularError_boundedJets he.angular_jets (he.uniform_round.pointwise C) v w)
  refine ⟨1/2,by norm_num,?_⟩
  filter_upwards [eventually_gt_atTop C.start] with s hs' y hy
  exact C.relativeAngularError_smooth hs' v w (shell_ne_zero' hy)

end BryantBlueprint.NormalEndChart
