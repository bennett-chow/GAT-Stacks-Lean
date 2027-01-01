/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.AngularInitialPinching
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.NormalizedAngularSlot

/-! # Tangential Brendle pinching in the original metric -/

noncomputable section
open Set Manifold Filter
open scoped ContDiff Manifold Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
namespace BryantBlueprint.NormalEndChart
local notation "E₄" => Euc 4
local notation "I₄" => 𝓘(ℝ, E₄)
local notation "L∞" => comap (norm : E₄ → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M}
  {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

/-- The full tangential bilinear form of the rescaled Brendle tensor tends to zero,
measured on unit tangent vectors in the actual metric of each level set. -/
theorem brendleDeviation_horizontal_small (hs : PositiveSolitonChart g f)
    (he : IntrinsicSphericalEndEstimates C) :
    ∀ ε > 0, ∀ᶠ x in L∞, ∀ V W : TangentSpace I₄ (C.chart x),
      g.inner _ V V = 1 → g.inner _ W W = 1 →
      g.inner _ (gradFun g f (C.chart x)) V = 0 → g.inner _ (gradFun g f (C.chart x)) W = 0 →
      |‖x‖ * brendleDeviation g f (C.chart x) (vec2 (I := I₄) V W)| ≤ ε := by
  have hR := C.scalar_zero_of_leading he.scalar_leading
  have h₁ := ((tendsto_const_nhds (x := (3/2 : ℝ))).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).sub hR)).sub he.scalar_leading
  have hdiff : Tendsto (fun x => 3/2*(1-C.chartScalar x)-‖x‖*C.chartScalar x) L∞ (𝓝 0) := by
    simpa only [chartScalar, sub_zero, mul_one, sub_self] using h₁
  have hint := he.uniform_round.inverse_ellipticity C hR
  intro ε hε
  have hsml := C.angularEvolutionDefect_tendsTo_zero hs he (ε/4) (by positivity)
  have hse := (Metric.tendsto_nhds.mp hdiff) (ε/2) (by positivity)
  filter_upwards [tendsto_comap.eventually hsml, hse, hint,
    tendsto_comap.eventually_gt_atTop C.start,
    hR.eventually (gt_mem_nhds (zero_lt_one' ℝ))] with x hx hdx hi hx₀ hRx
  let s := ‖x‖
  let θ := radialDirection x
  have hr := C.start_pos.trans hx₀
  have hθ : ‖θ‖ = 1 := norm_radialDirection hr
  have hxθ : s • θ = x := norm_smul_radialDirection hr
  have hgeom (z : E₄) (hz : s • θ = z) (hstart : C.start < s)
      (hmetric : ∀ u, ‖u‖^2 ≤ s * C.gram z u u)
      (hR' : C.chartScalar z < 1)
      (hE : |3/2*(1-C.chartScalar z)-s*C.chartScalar z| ≤ ε/2) :
      ∀ V W : TangentSpace I₄ (C.chart z),
        g.inner _ V V = 1 → g.inner _ W W = 1 →
        g.inner _ (gradFun g f (C.chart z)) V = 0 → g.inner _ (gradFun g f (C.chart z)) W = 0 →
        |s * brendleDeviation g f (C.chart z) (vec2 (I := I₄) V W)| ≤ ε := by
    subst z
    intro V W hV hW hVO hWO
    obtain ⟨v, hv, hv'⟩ := C.exists_normalized_angular_slot hstart hθ hmetric V hV hVO
    obtain ⟨w, hw, hw'⟩ := C.exists_normalized_angular_slot hstart hθ hmetric W hW hWO
    have hT := C.scaled_horizontal_deviation hstart v w V W hv' hw' hVO hR'
    let R := C.chartScalar (s • θ)
    let D := C.angularEvolutionDefect s θ v w
    let S := 3/2*(1-R)-s*R
    let G := g.inner (C.chart (s • θ)) V W
    change _ = 3/2*(1-R)*D + S*G at hT
    rw [hT]
    have hRpos : 0 < R := hs.scalar_pos _
    have hRsmall : 0 < 1-R := sub_pos.mpr hR'
    have hD : |D| ≤ ε/4 := hx θ hθ v w hv hw
    have hG : |G| ≤ 1 := by
      have h := Riemannian.abs_inner_le_sqrt_mul_sqrt g (C.chart (s • θ)) V W
      simpa only [hV, hW, Real.sqrt_one, one_mul, G] using h
    have hS : |S| ≤ ε/2 := hE
    have hb := abs_add_le (3/2*(1-R)*D) (S*G)
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hRsmall, abs_of_pos (by norm_num : 0 < (3/2 : ℝ))]
      at hb
    have h₁ := mul_le_mul_of_nonneg_right
      (show 3/2*(1-R) ≤ 3/2 by linarith only [hRpos]) (abs_nonneg D)
    have h₂ := mul_le_mul hS hG (abs_nonneg G) (by positivity)
    linarith only [hb, h₁, hD, h₂, hε]
  apply hgeom x hxθ hx₀ hi hRx
  simpa only [Real.dist_eq, sub_zero] using hdx.le

end BryantBlueprint.NormalEndChart
