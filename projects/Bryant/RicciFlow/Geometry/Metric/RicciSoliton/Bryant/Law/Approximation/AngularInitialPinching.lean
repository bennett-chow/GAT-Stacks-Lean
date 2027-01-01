/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.AngularRicciBound
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.RadialSpeedBound
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.LogDerivative
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.LevelRate

/-! # Leading cylindrical behavior of the angular Ricci tensor

Uniform metric convergence together with radial regularity of the actual Ricci tensor
implies vanishing first logarithmic derivative of the normalized level metric.
-/

noncomputable section
open Set Manifold Filter
open scoped ContDiff Manifold Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature

namespace BryantBlueprint.NormalEndChart
local notation "E₄" => Euc 4
local notation "I₄" => 𝓘(ℝ, E₄)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M}
  {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

/-- Initial angular pinching follows from the zeroth round limit and curvature estimates,
uniformly over all pairs of unit angular slots. -/
theorem angularEvolutionDefect_tendsTo_zero (hs : PositiveSolitonChart g f)
    (he : IntrinsicSphericalEndEstimates C) :
    ∀ ε > 0, ∀ᶠ t in atTop, ∀ θ : E₄, ‖θ‖ = 1 → ∀ v w : E₄,
      ‖angularPart θ v‖ ≤ 1 → ‖angularPart θ w‖ ≤ 1 → |C.angularEvolutionDefect t θ v w| ≤ ε := by
  let ι := {i : E₄ × E₄ × E₄ // ‖i.1‖ = 1 ∧
    ‖angularPart i.1 i.2.1‖ ≤ 1 ∧ ‖angularPart i.1 i.2.2‖ ≤ 1}
  let F (i : ι) (t : ℝ) := C.angularForm t i.1.1 i.1.2.1 i.1.2.2 / (4*t)
  let L (i : ι) := ⟪angularPart i.1.1 i.1.2.1, angularPart i.1.1 i.1.2.2⟫_ℝ
  let A (i : ι) (t : ℝ) := (1-C.chartScalar (t • i.1.1))⁻¹
  let Q (i : ι) (t : ℝ) := C.angularRicciForm t i.1.1 i.1.2.1 i.1.2.2
  let B (i : ι) (t : ℝ) := A i t * Q i t / 2 - F i t
  have hB (i : ι) (t : ℝ) : C.angularEvolutionDefect t i.1.1 i.1.2.1 i.1.2.2 = 4*B i t := by
    unfold angularEvolutionDefect
    dsimp only [B, A, Q, F, chartScalar]
    ring
  obtain ⟨J, hJ, hj⟩ := C.angularRicciForm_log_bound hs he
  obtain ⟨K, hK, hk⟩ := C.inverse_speed_log_bound he
  have hF (d : ℝ) (hd : 0 < d) : ∀ᶠ t in atTop, ∀ i : ι, |F i t - L i| ≤ d := by
    filter_upwards [he.uniform_round d hd] with t ht
    intro i
    apply (ht i.1.1 i.2.1 i.1.2.1 i.1.2.2).trans
    calc
      _ ≤ d * 1 * 1 := by gcongr; exacts [i.2.2.1, i.2.2.2]
      _ = _ := by ring
  have hder : ∀ᶠ t in atTop, ∀ i : ι, HasDerivAt (F i) (B i t / t) t := by
    filter_upwards [hk, eventually_gt_atTop C.start] with t ht ht₀
    intro i
    have h := C.hasDerivAt_normalized_angularForm hs ht₀ i.2.1 i.1.2.1 i.1.2.2 (ht i.1.1 i.2.1).1
    rw [hB] at h
    apply h.congr_deriv
    ring
  have hBd : ∀ᶠ t in atTop, ∀ i : ι, ∃ b, HasDerivAt (B i) b t ∧
      |b| ≤ (K*J+2*J+J+2) / t := by
    filter_upwards [hk, hj, hF 1 one_pos, hder, eventually_gt_atTop C.start]
      with t htA htQ htF htFd ht₀
    intro i
    have ht := C.start_pos.trans ht₀
    obtain ⟨_, hA, a, had, hab⟩ := htA i.1.1 i.2.1
    obtain ⟨hQ, q, hqd, hqb⟩ := htQ i.1.1 i.2.1 i.1.2.1 i.1.2.2 i.2.2.1 i.2.2.2
    have hd := ((had.mul hqd).div_const 2).sub (htFd i)
    refine ⟨_, hd, ?_⟩
    change |(a * Q i t + A i t * q) / 2 - B i t / t| ≤ _
    have hL : |L i| ≤ 1 := by
      apply (abs_real_inner_le_norm ..).trans
      have h := mul_le_mul i.2.2.1 i.2.2.2 (norm_nonneg _) zero_le_one
      simpa using h
    have hF' : |F i t| ≤ 2 := by
      have h := abs_add_le (F i t - L i) (L i)
      rw [sub_add_cancel] at h
      linarith only [h, htF i, hL]
    have hB' : |B i t| ≤ J+2 := by
      have h := abs_sub (A i t*Q i t/2) (F i t)
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : 0 < (2 : ℝ))] at h
      apply h.trans
      linarith only [mul_le_mul hA hQ (abs_nonneg (Q i t)) (by norm_num), hF']
    have hb := abs_sub ((a*Q i t+A i t*q)/2) (B i t/t)
    rw [abs_div, abs_div, abs_of_pos ht, abs_of_pos (by norm_num : 0 < (2 : ℝ))] at hb
    have hp := abs_add_le (a*Q i t) (A i t*q)
    rw [abs_mul, abs_mul] at hp
    have h₁ := mul_le_mul hab hQ (abs_nonneg (Q i t)) hK
    have h₂ := mul_le_mul hA hqb (mul_nonneg ht.le (abs_nonneg q)) (by norm_num)
    apply (le_div_iff₀ ht).mpr
    have hb' := mul_le_mul_of_nonneg_right hb ht.le
    rw [add_mul, div_mul_cancel₀ _ ht.ne'] at hb'
    nlinarith only [hb', mul_le_mul_of_nonneg_right hp ht.le, h₁, h₂, hB',
      mul_nonneg hK hJ, hJ]
  have hall := eventually_log_derivative_small (L := L)
    (show 0 ≤ K*J+2*J+J+2 by positivity) hder hBd hF
  intro ε hε
  filter_upwards [hall (ε/4) (by positivity)] with t ht
  intro θ hθ v w hv hw
  let i : ι := ⟨(θ, v, w), hθ, hv, hw⟩
  have heq : C.angularEvolutionDefect t θ v w = 4*B i t := hB i t
  rw [heq, abs_mul, abs_of_pos (by norm_num : 0 < (4 : ℝ))]
  linarith only [ht i]

end BryantBlueprint.NormalEndChart
