/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.ScaledSource
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.InitialPinching
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.DeviationBarrier

/-! # Quantitative cylindrical pinching from the source estimates

The Brendle deviation satisfies a coercive squared-norm equation on the end. This gives an
elliptic proof of the first improvement in Zhao–Zhu's iteration in dimension four.
-/

noncomputable section
open Set Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
namespace BryantBlueprint.NormalEndChart
local notation "E₄" => Euc 4
local notation "I₄" => 𝓘(ℝ, E₄)
local notation "L∞" => comap (norm : E₄ → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M}
  {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

private theorem scale_weight {r a : ℝ} (hr : 0 < r) :
    r * r ^ (-1-2*a) = (r ^ (-a))^2 := by
  rw [← Real.rpow_mul_natCast hr.le, mul_comm r, ← Real.rpow_add_one hr.ne']
  congr 1; push_cast; ring

omit [SigmaCompactSpace M] in
/-- A source of order inverse potential to the power `1+a` gives a deviation of the
same order, for every positive exponent at most one. -/
theorem NormalSourceDecay.brendleDeviation_decay_of_pinching {a : ℝ} (hsrc : C.NormalSourceDecay a)
    (hs : PositiveSolitonChart g f) (hc : C.ScaledCurvatureEstimates)
    (hleading : Tendsto (fun x => ‖x‖ * metricScalarAt g (C.chart x)) L∞ (𝓝 (3 / 2 : ℝ)))
    (hlim : Tendsto (fun y => (f y) ^ 2 * normSq0S g y 2 (brendleDeviation g f y))
      (comap (f : M → ℝ) atTop) (𝓝 0))
    (hf : C.CompactTailBands) (ha : 0 < a) (ha₁ : a ≤ 1) :
    ∃ J ≥ 0, ∀ᶠ x in comap (f : M → ℝ) atTop,
      √(normSq0S g x 2 (brendleDeviation g f x)) ≤ J * (f x)^(-1-a) := by
  obtain ⟨A, hA, hrc⟩ := hc.ricci_decay C
  obtain ⟨K, hK, hk⟩ := hsrc
  let J := √A
  have hJ : 0 ≤ J := Real.sqrt_nonneg _
  let B := 4+(3*K+8)+(4*K+16*J^2+16*J*K)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  let T := brendleDeviation g f
  apply hs.pinching_decay_of_reaction T hf (δ := 1/4) (B := 16*B) (K := 13*B^2)
    (by norm_num) (by positivity) ha hlim
  have hsmall := eventually_comap.mp
    (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < (1/64 : ℝ)^2)))
  have hcurv := C.rescaled_curvature_cylindrical_of_pinching hs hc hleading hlim
    (1/65536) (by norm_num)
  have hzero := C.scalar_zero_of_leading hleading
  let P (x : M) :=
    let r := f x
    let N := normSq0S g x 2 (T x)
    let D := inner0S g x 2 (weightedRoughLaplacian0S g (-f) T x) (T x)
    (-(2-2*(1/4))*r*N - 2*(16*B)*r^(-a)*√N - 13*B^2*r^(-1-2*a) ≤ 2*r^2*D)
  have hp : ∀ᶠ x in L∞, P (C.chart x) := by
    filter_upwards [hrc, hk, hcurv, tendsto_comap.eventually hsmall,
      hleading.eventually (gt_mem_nhds (by norm_num : (3/2 : ℝ) < 8/5)),
      hzero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2)),
      tendsto_comap.eventually (eventually_ge_atTop (1 : ℝ)),
      tendsto_comap.eventually_gt_atTop C.start] with x hRc hx hc hsmall hR₈ hR₀ hr₁ hxs
    let y := C.chart x
    let r := ‖x‖
    let R := metricScalarAt g y
    let t := r ^ (-a)
    let X := gradFun g f y
    let N := √(normSq0S g y 2 (T y))
    have hr : 0 < r := C.start_pos.trans hxs
    have ht : 0 ≤ t := Real.rpow_nonneg hr.le _
    have hpot : f y = r := C.potential_eq x ((C.source_iff x).mpr hxs)
    have hsn := hsmall y hpot
    change (f y) ^ 2 * normSq0S g y 2 (T y) < (1/64 : ℝ)^2 at hsn
    rw [hpot] at hsn
    have hN₂ : N^2 = normSq0S g y 2 (T y) := Real.sq_sqrt (normSq0S_nonneg ..)
    have hu : r*N ≤ 1/64 := by
      apply le_of_sq_le_sq _ (by norm_num)
      rw [mul_pow, hN₂]
      exact hsn.le
    have hRt : r⁻¹ ≤ t := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hr₁ (by linarith only [ha₁])
    have hrt : 1 ≤ r*t := ((inv_le_iff_one_le_mul₀ hr).mp hRt).trans_eq (mul_comm ..)
    have hRpos : 0 ≤ R := (hs.scalar_pos _).le
    change r*R < 8/5 at hR₈
    change R < 1/2 at hR₀
    have hR : r*R ≤ 2 := by linarith only [hR₈]
    have hRsmall : R ≤ 2*t := by
      apply (mul_le_mul_iff_right₀ hr).mp
      linarith only [hrt, hR]
    have hR₂ : r*R^2 ≤ 4*t := by
      have h := mul_le_mul hR hRsmall hRpos (by norm_num)
      linarith only [h]
    have hgrad : X ≠ 0 := by
      intro hh
      have h := hs.hamilton y
      change R + g.inner y X X = 1 at h
      rw [hh, map_zero] at h
      change R + 0 = 1 at h
      linarith only [h, hR₀]
    obtain ⟨q, e, hq₀, hq₂, he', hX⟩ :=
      BryantComparison.exists_gradient_frame (g := g) (f := f) y hgrad
    have hq : 1/2 ≤ q := by
      by_contra! hq'
      have h := mul_self_lt_mul_self hq₀.le hq'
      have hh := hs.hamilton y
      change R + _ = 1 at hh
      nlinarith only [hq₂, h, hh, hR₀]
    obtain ⟨hdR, hRm⟩ := hx q e hq he' hX
    have hRc' (i j) : r*|ricciTensor g y (e i) (e j)| ≤ J := by
      have hb := abs_frameEntry_le_tensor_norm e he' (metricRicciAt g y) i j
      rw [tensorFrameEntries, metricRicciAt_apply_eq_ricciTensor] at hb
      apply (mul_le_mul_of_nonneg_left hb hr.le).trans
      apply (Real.le_sqrt (by positivity) hA).mpr
      rw [mul_pow, Real.sq_sqrt (normSq0S_nonneg ..), mul_comm]
      exact (le_div_iff₀ (sq_pos_of_pos hr)).mp hRc
    have h₁ : 4 ≤ B := by
      dsimp only [B]; nlinarith only [hK, sq_nonneg J, mul_nonneg hJ hK]
    have h₂ : 3*K+8 ≤ B := by
      dsimp only [B]; nlinarith only [hK, sq_nonneg J, mul_nonneg hJ hK]
    have h₃ : 4*K+16*J^2+16*J*K ≤ B := by dsimp only [B]; linarith only [hK]
    have hsource (i j) := hs.scale_brendle_source e he' hr.le ht hJ hK hR
      (by linarith only [hR₀]) hRsmall hRc' hdR hRm i j
    have hn (i) := hs.scale_normal_deviation e he' hq hX hr.le hR₂ hdR i
    have hpoint := hs.brendle_pointwise_reaction e he' hX hr ht hB
      (by linarith only [hR₀]) hR₈.le (hR₂.trans (mul_le_mul_of_nonneg_right h₁ ht)) hu
      (hc q e hq he' hX)
      (fun i => (hn i).trans (mul_le_mul_of_nonneg_right h₂ ht))
      (fun i j => (hsource i j).trans (mul_le_mul_of_nonneg_right h₃ ht))
    let D := inner0S g y 2 (weightedRoughLaplacian0S g (-f) T y) (T y)
    change -(3/2)*r^2*N^2 - 32*B*t*(r*N) - 13*B^2*t^2 ≤ 2*r^3*D at hpoint
    dsimp only [P]; change (-(2-2*(1/4))*(f y)*_ - 2*(16*B)*(f y)^(-a)*_ -
      13*B^2*(f y)^(-1-2*a) ≤ 2*(f y)^2*D)
    rw [hpot, ← hN₂, Real.sqrt_sq (Real.sqrt_nonneg _ : 0 ≤ N)]
    apply (mul_le_mul_iff_right₀ hr).mp
    have hscale : r*r^(-1-2*a) = t^2 := scale_weight hr
    linear_combination hpoint - 13*B^2*hscale
  obtain ⟨r, hr⟩ := C.tail_to_potential hp
  exact eventually_comap.mpr ((eventually_ge_atTop r).mono fun _ h p heq => hr p (heq ▸ h))

/-- Source improvement under the marked spherical end estimates. -/
theorem NormalSourceDecay.brendleDeviation_decay {a : ℝ} (hsrc : C.NormalSourceDecay a)
    (hs : PositiveSolitonChart g f) (he : IntrinsicSphericalEndEstimates C)
    (hf : C.CompactTailBands) (ha : 0 < a) (ha₁ : a ≤ 1) :
    ∃ J ≥ 0, ∀ᶠ x in comap (f : M → ℝ) atTop,
      √(normSq0S g x 2 (brendleDeviation g f x)) ≤ J * (f x)^(-1-a) := by
  exact hsrc.brendleDeviation_decay_of_pinching C hs he.curvature he.scalar_leading
    (C.brendleDeviation_initial_pinching hs he) hf ha ha₁

/-- The initial half-power improvement uses only the prescribed geometric end estimates. -/
theorem brendleDeviation_half_power (hs : PositiveSolitonChart g f)
    (he : IntrinsicSphericalEndEstimates C) (hf : C.CompactTailBands) :
    ∃ J ≥ 0, ∀ᶠ x in comap (f : M → ℝ) atTop,
      √(normSq0S g x 2 (brendleDeviation g f x)) ≤ J * (f x)^(-(3/2 : ℝ)) := by
  have h₀ := he.curvature.normalSourceDecay_half C hs.toSteadySolitonEquations
  have h := h₀.brendleDeviation_decay C hs he hf (by norm_num) (by norm_num)
  convert h using 3; norm_num

end BryantBlueprint.NormalEndChart
