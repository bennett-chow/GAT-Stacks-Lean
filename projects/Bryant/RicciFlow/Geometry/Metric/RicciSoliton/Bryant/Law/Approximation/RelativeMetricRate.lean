/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.RelativeMetricEvolution

/-! # A common radial metric factor and the strict convergence of the level metrics -/

noncomputable section
open Manifold Filter
open scoped ContDiff Manifold Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open BryantBlueprint
namespace BryantBlueprint.NormalEndChart
local notation "E₄" => Euc 4
local notation "I₄" => 𝓘(ℝ, E₄)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

/-- A fixed unit vector tangent to the sphere at the north pole. -/
def northTangent : E₄ := EuclideanSpace.single 1 (1 : ℝ)

@[simp] theorem norm_northTangent : ‖northTangent‖ = 1 := by
  simp [northTangent,PiLp.norm_single]

@[simp] theorem angularPart_northTangent : angularPart north northTangent = northTangent := by
  simp [angularPart,north,northTangent,EuclideanSpace.inner_single_left]

/-- A common scalar multiple of the round metric, measured on one actual angular slot. -/
def levelFactor (s : ℝ) : ℝ := C.levelPair s north northTangent northTangent

omit [T3Space M] in
theorem levelFactor_tendsto (hr : C.RoundLimit) : Tendsto C.levelFactor atTop (𝓝 1) := by
  change Tendsto (fun s => C.angularForm s north northTangent northTangent / (4*s)) atTop (𝓝 1)
  have h := hr north norm_north northTangent northTangent
  simpa only [angularPart_northTangent,real_inner_self_eq_norm_sq,norm_northTangent,one_pow] using h

private theorem ratio_derivative {F B κ E D : ℝ → ℝ} {s : ℝ}
    (hF : HasDerivAt F (κ s * F s + E s) s) (hB : HasDerivAt B (κ s * B s + D s) s)
    (hb : B s ≠ 0) : HasDerivAt (fun t => F t / B t) ((E s * B s - F s * D s) / (B s) ^ 2) s := by
  apply (hF.div hB hb).congr_deriv; ring

private theorem ratio_derivative_bound {F B E D K t : ℝ} (hb : 1 / 2 ≤ B) (hb' : B ≤ 2)
    (hF : |F| ≤ 2) (hE : |E| ≤ K * t) (hD : |D| ≤ K * t) :
    |(E * B - F * D) / B ^ 2| ≤ 16 * K * t := by
  have hb₀ : 0 < B := by linarith
  have hb₂ : 1/4 ≤ B^2 := by nlinarith only [hb,sq_nonneg (B-1/2)]
  rw [abs_div,abs_of_pos (sq_pos_of_pos hb₀)]
  apply (div_le_iff₀ (sq_pos_of_pos hb₀)).mpr
  have ht : 0 ≤ K*t := (abs_nonneg _).trans hE
  have hr := abs_sub (E*B) (F*D)
  rw [abs_mul,abs_mul,abs_of_pos hb₀] at hr
  nlinarith only [hr,mul_le_mul hE hb' hb₀.le ht,
    mul_le_mul hF hD (abs_nonneg _) (by norm_num),mul_le_mul_of_nonneg_right hb₂ ht]

/-- Uniform `f^(-33/64)` convergence of the normalized level metric to a scalar
multiple of round in all angular directions. -/
theorem levelMetric_relative_strict [SigmaCompactSpace M] (hs : PositiveSolitonChart g f)
    (he : IntrinsicSphericalEndEstimates C) (hf : C.CompactTailBands) :
    ∃ J ≥ 0, ∀ᶠ s : ℝ in atTop, ∀ θ : E₄, ‖θ‖ = 1 → ∀ v w : E₄,
      ‖angularPart θ v‖ ≤ 1 → ‖angularPart θ w‖ ≤ 1 →
      |C.levelPair s θ v w - C.levelFactor s * ⟪angularPart θ v, angularPart θ w⟫_ℝ| ≤
        J * s ^ (-(33 / 64 : ℝ)) := by
  obtain ⟨K,hK,hK'⟩ := C.relativeLevelError_strict hs he hf
  let B := C.levelFactor
  have hB : Tendsto B atTop (𝓝 1) := C.levelFactor_tendsto (he.uniform_round.pointwise C)
  have hzero := C.scalar_zero_of_leading he.scalar_leading
  have hR := eventually_comap.mp (hzero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  have hh := hK'.and ((hB.eventually (lt_mem_nhds (by norm_num : (1/2 : ℝ) < 1))).and
    ((hB.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))).and
      ((he.uniform_round 1 one_pos).and (hR.and (eventually_gt_atTop C.start)))))
  obtain ⟨S,hS⟩ := eventually_atTop.mp hh
  let J := 16*K/(33/64)
  refine ⟨2*J,by dsimp only [J]; positivity,?_⟩
  filter_upwards [eventually_ge_atTop S] with s hsS θ hθ v w hv hw
  let I := ⟪angularPart θ v,angularPart θ w⟫_ℝ
  let F (t) := C.levelPair t θ v w
  let E (t) := C.relativeLevelError t θ v w
  let D (t) := C.relativeLevelError t north northTangent northTangent
  let V (t) := (E t*B t-F t*D t)/(B t)^2
  have hF₀ : Tendsto F atTop (𝓝 I) := he.uniform_round.pointwise C θ hθ v w
  have hlim := hF₀.div hB one_ne_zero
  have hlim' : Tendsto (fun t => F t / B t) atTop (𝓝 I) := by
    rw [div_one] at hlim
    exact hlim.congr (fun _ => rfl)
  have hpoint (t : ℝ) (ht : s ≤ t) :
      HasDerivAt (fun a => F a / B a) (V t) t ∧ |V t| ≤ 16*K*t^(-(33/64 : ℝ)-1) := by
    obtain ⟨herr,hb,hb',hround,hR,hstart⟩ := hS t (hsS.trans ht)
    have ht₀ := C.start_pos.trans hstart
    have hr (z : E₄) (hz : ‖z‖ = 1) : C.chartScalar (t • z) < 1 :=
      hR (t • z) (by simp [norm_smul,hz,abs_of_pos ht₀])
    have hder := C.levelPair_derivative hs hstart hθ v w (hr θ hθ)
    have hder' := C.levelPair_derivative hs hstart norm_north northTangent northTangent
      (hr north norm_north)
    have hF : |F t| ≤ 2 := by
      have hp := mul_le_mul hv hw (norm_nonneg _) zero_le_one
      have hi := abs_real_inner_le_norm (angularPart θ v) (angularPart θ w)
      have h := hround θ hθ v w
      change |F t-I| ≤ _ at h
      have ht := abs_add_le (F t-I) I
      rw [sub_add_cancel] at ht
      linarith only [ht,h,hi,hp]
    constructor
    · exact ratio_derivative (κ := C.rayLevelCoefficient) (E := E) (D := D) hder hder'
        (by linarith only [hb] : B t ≠ 0)
    · rw [show -(33/64 : ℝ)-1 = -(97/64 : ℝ) by norm_num]
      apply ratio_derivative_bound hb.le hb'.le hF (herr θ hθ v w hv hw)
      exact herr north norm_north northTangent northTangent (by simp) (by simp)
  have hs₀ := C.start_pos.trans (hS s hsS).2.2.2.2.2
  have hint := abs_sub_limit_le_rpow_of_derivative (q := 33/64) (by norm_num) hs₀ hlim'
    (fun t ht => (hpoint t ht).1) (fun t ht => (hpoint t ht).2)
  have hb := (hS s hsS).2.1
  have hb' := (hS s hsS).2.2.1
  have hpos : 0 < B s := by linarith only [hb]
  change |F s/B s-I| ≤ J*s^(-(33/64 : ℝ)) at hint
  have heq : F s-B s*I = B s*(F s/B s-I) := by field_simp [hpos.ne']
  change |F s-B s*I| ≤ _
  rw [heq,abs_mul,abs_of_pos hpos]
  exact (mul_le_mul hb'.le hint (abs_nonneg _) (by norm_num)).trans_eq (by ring)

end BryantBlueprint.NormalEndChart
