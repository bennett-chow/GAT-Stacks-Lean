/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.HeatThirdCutoff
import RicciFlow.Bamler.MetricFlow.HeatHessianCompactBall

/-!
# Interior third-derivative estimate for the heat equation on relatively compact balls

The order-three analogue of `Bamler.StdParabolic.heat_hessNormSq_le_of_compactBall`, with the
same initial-distance cutoff and window fraction `θ = compactBallTheta n H₁`. The core estimate
is `heat_hess3NormSq_cutoff_le` with weight `e^{-Λ t / ρ²}`, `Λ = 4 + C₃ + C₃ H₁ / 2`; Young's
inequality (`young_reaction_le`) turns `C₃ |∇Rm| |∇²u| |∇³u|` into
`(C₃ H₁ / 2) (ρ⁻² |∇³u|² + ρ⁻⁴ |∇²u|²)`.

* `heat_hess3NormSq_le_of_compactBall`: if `B̄_{g_{q - θρ²}}(p, ρ)` is compact, `|Rm| ≤ ρ⁻²`,
  `|∇Rm| ≤ H₁ ρ⁻³` and `|∇²u|² ≤ K²` on it for times in `[q - θρ², q]`, then
  `ρ² |∇³u|²(q, p) ≤ C₃'(n, H₁, C₃) K²` (`thirdCompactBallConst`).

It takes joint smoothness and the evolution inequalities of `|∇²u|²` and `|∇³u|²` as hypotheses.

## Attribution

The two proofs are adapted from `heat_gradNormSq_le_of_initialBall` and
`heat_gradNormSq_le_of_compactBall` (this repository), whose cutoff constructions use
DifferentialGeometry (https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`, Apache License 2.0; see `NOTICE`).
-/

open Set Filter Bundle
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Riemannian
open RicciFlow.Geometry.HeatGradient
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace Bamler.StdParabolic

/-- The constant `e^Λ (2 + C₃ H₁ / 2) / θ`, `Λ = 4 + C₃ + C₃ H₁ / 2`, of the compact-ball
third-derivative estimate. -/
def thirdCompactBallConst (d : ℕ) (H₁ C₃ : ℝ) : ℝ :=
  Real.exp (4 + C₃ + C₃ * H₁ / 2) * (2 + C₃ * H₁ / 2) / compactBallTheta d H₁

theorem thirdCompactBallConst_pos (d : ℕ) {H₁ C₃ : ℝ} (hH₁ : 0 ≤ H₁) (hC₃ : 0 ≤ C₃) :
    0 < thirdCompactBallConst d H₁ C₃ := by
  have := (compactBallTheta_spec d hH₁).1
  unfold thirdCompactBallConst
  positivity

/-- **Young's inequality for the reaction of `|∇³u|²`.** If `|Rm| ≤ ρ⁻²` and
`|∇Rm| ≤ H₁ ρ⁻³`, then for `X, Y ≥ 0`,
`C (|Rm| Y + |∇Rm| √X √Y) ≤ (C + C H₁ / 2) ρ⁻² Y + (C H₁ / 2) ρ⁻⁴ X`. -/
theorem young_reaction_le {C H₁ ρ R₀ R₁ X Y : ℝ} (hC : 0 ≤ C) (hH₁ : 0 ≤ H₁) (hρ : 0 < ρ)
    (hR₀ : R₀ ≤ (ρ ^ 2)⁻¹) (hR₁ : R₁ ≤ H₁ / ρ ^ 3) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    C * (R₀ * Y + R₁ * Real.sqrt X * Real.sqrt Y) ≤
      (C + C * H₁ / 2) * (ρ ^ 2)⁻¹ * Y + C * H₁ / 2 * ((ρ ^ 2)⁻¹) ^ 2 * X := by
  set p := Real.sqrt X with hp
  set q := Real.sqrt Y with hq
  have hp0 : 0 ≤ p := Real.sqrt_nonneg _
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hX' : X = p ^ 2 := (Real.sq_sqrt hX).symm
  have hY' : Y = q ^ 2 := (Real.sq_sqrt hY).symm
  have hamgm : 2 * (p * q / ρ ^ 3) ≤ p ^ 2 * ((ρ ^ 2)⁻¹) ^ 2 + q ^ 2 * (ρ ^ 2)⁻¹ := by
    have e : p ^ 2 * ((ρ ^ 2)⁻¹) ^ 2 + q ^ 2 * (ρ ^ 2)⁻¹ - 2 * (p * q / ρ ^ 3) =
        (p / ρ ^ 2 - q / ρ) ^ 2 := by
      field_simp
      ring
    nlinarith [sq_nonneg (p / ρ ^ 2 - q / ρ)]
  have h1 : R₁ * p * q ≤ H₁ * (p * q / ρ ^ 3) := by
    have := mul_le_mul_of_nonneg_right hR₁ (mul_nonneg hp0 hq0)
    calc R₁ * p * q = R₁ * (p * q) := by ring
      _ ≤ H₁ / ρ ^ 3 * (p * q) := this
      _ = H₁ * (p * q / ρ ^ 3) := by ring
  have h2 : H₁ * (p * q / ρ ^ 3) ≤ H₁ / 2 * (p ^ 2 * ((ρ ^ 2)⁻¹) ^ 2 + q ^ 2 * (ρ ^ 2)⁻¹) := by
    nlinarith [mul_le_mul_of_nonneg_left hamgm hH₁]
  have h0 : R₀ * Y ≤ (ρ ^ 2)⁻¹ * Y := mul_le_mul_of_nonneg_right hR₀ hY
  have hsum : R₀ * Y + R₁ * p * q ≤
      (1 + H₁ / 2) * (ρ ^ 2)⁻¹ * Y + H₁ / 2 * ((ρ ^ 2)⁻¹) ^ 2 * X := by
    rw [hX', hY'] at *
    nlinarith
  have := mul_le_mul_of_nonneg_left hsum hC
  nlinarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- **Compact-ball third-derivative estimate on the window `[0, θ ρ²]`.** -/
theorem heat_hess3NormSq_le_of_initialBall [NeZero (Module.finrank ℝ E)]
    {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn S)
    {ρ H₁ : ℝ} (hρ : 0 < ρ) (hH₁ : 0 ≤ H₁)
    (hreg : Icc 0 (compactBallTheta (Module.finrank ℝ E) H₁ * ρ ^ 2) ⊆ D.regular) (p : M)
    (hball : IsCompact (riemannianClosedBallOf (S.base.metric 0) p ρ))
    (hcurv : ∀ s ∈ Icc 0 (compactBallTheta (Module.finrank ℝ E) H₁ * ρ ^ 2),
      ∀ y ∈ riemannianClosedBallOf (S.base.metric 0) p ρ,
        curvDerivNorm 0 (S.base.metric s) y ≤ (ρ ^ 2)⁻¹)
    (hshi : ∀ s ∈ Icc 0 (compactBallTheta (Module.finrank ℝ E) H₁ * ρ ^ 2),
      ∀ y ∈ riemannianClosedBallOf (S.base.metric 0) p ρ,
        curvDerivNorm 1 (S.base.metric s) y ≤ H₁ / ρ ^ 3)
    {Du : RealTimeInterval} {u : ℝ → M → ℝ} (hu : IsHeatOn Du (flowG S) u)
    (hDu : Icc 0 (compactBallTheta (Module.finrank ℝ E) H₁ * ρ ^ 2) ⊆ Du.regular)
    (hJ : HessianJointSmoothOn I M) (hEv : HessianEvolutionOn I M)
    (hJ3 : ThirdJointSmoothOn I M) {C₃ : ℝ} (hC₃ : 0 ≤ C₃) (hEv3 : ThirdEvolutionOn I M C₃)
    {B : ℝ} (hB : 0 ≤ B)
    (hHK : ∀ s ∈ Icc 0 (compactBallTheta (Module.finrank ℝ E) H₁ * ρ ^ 2),
      ∀ y ∈ riemannianClosedBallOf (S.base.metric 0) p ρ,
        hessNormSq (S.base.metric s) (u s) y ≤ B ^ 2) :
    ρ ^ 2 * hess3NormSq (S.base.metric (compactBallTheta (Module.finrank ℝ E) H₁ * ρ ^ 2))
        (u (compactBallTheta (Module.finrank ℝ E) H₁ * ρ ^ 2)) p ≤
      thirdCompactBallConst (Module.finrank ℝ E) H₁ C₃ * B ^ 2 := by
  classical
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  set n := Module.finrank ℝ E with hn
  obtain ⟨hθ, hθ1, hθF⟩ := compactBallTheta_spec n hH₁
  set θ := compactBallTheta n H₁ with hθdef
  set F := compactBallCutoffBound n H₁ with hFdef
  set T := θ * ρ ^ 2 with hTdef
  have hT : 0 < T := by positivity
  set Ball := riemannianClosedBallOf (S.base.metric 0) p ρ with hBall
  set K : ℝ := ((ρ ^ 2)⁻¹) ^ 2 with hKdef
  have hsqrtK : Real.sqrt K = (ρ ^ 2)⁻¹ := Real.sqrt_sq (by positivity)
  have hcurvK : ∀ s ∈ Icc 0 T, ∀ y : M,
      riemannianEDistOf (S.base.metric 0) p y ≤ ENNReal.ofReal ρ →
        nablaKRm04NormSqIntrinsic S 0 s y ≤ K := by
    intro s hs y hy
    rw [← curvNormSq_eq S 0 s y]
    have h1 := hcurv s hs y hy
    have h0 : 0 ≤ curvDerivNormSq 0 (S.base.metric s) y := normSq0S_nonneg _ _ _ _
    calc curvDerivNormSq 0 (S.base.metric s) y
        = Real.sqrt (curvDerivNormSq 0 (S.base.metric s) y) ^ 2 := (Real.sq_sqrt h0).symm
      _ ≤ K := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  have hslab : Icc 0 T ⊆ D.carrier := hreg.trans D.regular_subset
  have hreg' : Ioc 0 T ⊆ D.regular := Ioc_subset_Icc_self.trans hreg
  have hgram : ∀ (x₀ : M) (i j : Fin n),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix
          (S.base.metric q.1) x₀ q.2 i j)
        (Icc 0 T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) :=
    fun x₀ i j => hS.smoothMetric.chartGramMatrix_contDiffOn (G := S.family) hreg x₀ i j
  -- the connection difference
  set Θ : ℝ := T * (H₁ / ρ ^ 3) with hΘdef
  have hΘ : 0 ≤ Θ := by positivity
  have hint : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ball, nablaRmTimeIntegral S t x ≤ Θ := by
    intro t ht x hx
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (C := H₁ / ρ ^ 3)
      (f := fun s => Real.sqrt (nablaKRm04NormSqIntrinsic S 1 s x)) (by
        intro s hs
        rw [uIoc_of_le ht.1.le] at hs
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), ← curvNormSq_eq S 1 s x]
        exact hshi s ⟨hs.1.le, hs.2.trans ht.2⟩ x hx)
    calc nablaRmTimeIntegral S t x ≤ ‖nablaRmTimeIntegral S t x‖ := Real.le_norm_self _
      _ ≤ H₁ / ρ ^ 3 * |t - 0| := h
      _ ≤ Θ := by
        rw [sub_zero, abs_of_pos ht.1, hΘdef, mul_comm]
        exact mul_le_mul_of_nonneg_right ht.2 (by positivity)
  have hdiff0 := initialConnectionDifferenceBound_of_metric_regular S hS hT hslab hreg' hgram
    (B := Ball) (fun s hs y hy => hcurvK s hs y hy)
  set Cc0 : ℝ := 3 * Real.sqrt ((n : ℝ) ^ 5) *
    Real.exp (3 * ((n : ℝ) ^ 2 * Real.sqrt K) * T) with hCc0def
  have hCc0 : 0 ≤ Cc0 := by positivity
  have hdiff : InitialConnectionDifferenceBound S T Ball Cc0 (fun _ _ => Θ) := by
    intro t ht x hx v w
    refine (hdiff0 t ht x hx v w).trans ?_
    have := hint t ht x hx
    have h1 : 0 ≤ Real.sqrt ((S.base.metric 0).inner x v v) := Real.sqrt_nonneg _
    have h2 : 0 ≤ Real.sqrt ((S.base.metric 0).inner x w w) := Real.sqrt_nonneg _
    gcongr
  -- the Laplacian of the initial distance
  have hsec : ∀ y : M, riemannianEDistOf (S.base.metric 0) p y ≤ ENNReal.ofReal ρ →
      SectionalBoundedBelowAt (S.base.metric 0) y (-(ρ ^ 2)⁻¹) :=
    fun y hy => sectionalBoundedBelowAt_of_curvature_bound S (by positivity) y
      (hcurvK 0 ⟨le_rfl, hT.le⟩ y hy)
  have hlap := initialDistanceFlowLaplacianBoundOn_of_solution S hS hT hslab hreg'
    (fun s hs y hy => hcurvK s hs y hy) (r₁ := ρ / 4) (by positivity) hCc0
    (Ksec := -(ρ ^ 2)⁻¹) (Theta := fun _ _ => Θ) (fun _ _ _ => hΘ) hdiff p
  set E2 : ℝ := Real.exp (2 * ((n : ℝ) ^ 2 * Real.sqrt K) * T) with hE2def
  set Clap : ℝ := (n : ℝ) * E2 * (2 / (ρ / 4) + Real.sqrt (-(-(ρ ^ 2)⁻¹))) with hClapdef
  set Cc : ℝ := (n : ℝ) * E2 * Cc0 with hCcdef
  have hClap : 0 ≤ Clap := by positivity
  have hCc : 0 ≤ Cc := by positivity
  obtain ⟨cut⟩ := nonempty_shiInitialDistanceCutoff_of_solution S hS p hT hslab hreg' hball
    (by simp only [Left.neg_nonpos_iff]; positivity) hsec hcurvK (r₁ := ρ / 4) (r₂ := ρ / 2)
    (by positivity) (by linarith) (by linarith) hClap hCc (fun _ _ => hΘ) hlap
  set A' := shiInitialCutoffA n T K (ρ / 4) (ρ / 2) with hA'def
  set B' := shiInitialCutoffB n T K (ρ / 4) (ρ / 2) Clap with hB'def
  set D' := shiInitialCutoffD (ρ / 4) (ρ / 2) Cc with hD'def
  have hA'0 : 0 ≤ A' := shiInitialCutoffA_nonneg _ _ _ _ _
  have hB'0 : 0 ≤ B' := shiInitialCutoffB_nonneg _ (by linarith) hClap
  have hD'0 : 0 ≤ D' := shiInitialCutoffD_nonneg (by linarith) hCc
  set ε := max A' (B' + D' * Θ) with hεdef
  let pc := parabolicCutoffOfInitialDistance cut hA'0 hD'0 hΘ
  have hpc : ∀ t y, pc.chi t y = cut.chi y := fun t y => rfl
  have hεF : ε * ρ ^ 2 ≤ F := initialCutoffError_mul_sq_le n hρ hθ.le hθ1 hH₁
  have hε0 : 0 ≤ ε := hA'0.trans (le_max_left _ _)
  have hεT : ε * T ≤ F * θ := by
    rw [hTdef, ← mul_assoc, mul_comm ε θ, mul_assoc, mul_comm F θ]
    exact mul_le_mul_of_nonneg_left hεF hθ.le
  have hsmall : 34 * ε * T ≤ 1 / 2 := by nlinarith
  have hsupp : ∀ t ∈ Icc 0 T, ∀ x, 0 < pc.chi t x → x ∈ Ball := by
    intro t ht x hx
    rw [hpc] at hx
    have hxs : x ∈ cut.support := by
      by_contra hns
      rw [cut.support_zero x hns] at hx
      exact lt_irrefl 0 hx
    have hd := cut.support_subset_ball hxs
    exact le_of_lt (hd.trans_le (ENNReal.ofReal_le_ofReal (by linarith)))
  set Λ : ℝ := 4 + C₃ + C₃ * H₁ / 2 with hΛdef
  set a : ℝ := Λ * (ρ ^ 2)⁻¹ with hadef
  have ha : 0 ≤ a := by positivity
  set σ : ℝ := C₃ * H₁ / 2 * ((ρ ^ 2)⁻¹) ^ 2 with hσdef
  have hσ : 0 ≤ σ := by positivity
  have hRm' : ∀ t ∈ Icc 0 T, ∀ x, 0 < pc.chi t x →
      4 * curvDerivNorm 0 (S.base.metric t) x ≤ a := by
    intro t ht x hx
    have := hcurv t ht x (hsupp t ht x hx)
    have h4 : 4 * (ρ ^ 2)⁻¹ ≤ a := by
      rw [hadef, hΛdef]
      have : 0 ≤ (C₃ + C₃ * H₁ / 2) * (ρ ^ 2)⁻¹ := by positivity
      have e : (4 + C₃ + C₃ * H₁ / 2) * (ρ ^ 2)⁻¹ =
          4 * (ρ ^ 2)⁻¹ + (C₃ + C₃ * H₁ / 2) * (ρ ^ 2)⁻¹ := by ring
      linarith
    linarith
  have hreact' : ∀ t ∈ Icc 0 T, ∀ x, 0 < pc.chi t x →
      C₃ * (curvDerivNorm 0 (S.base.metric t) x * hess3NormSq (S.base.metric t) (u t) x +
          curvDerivNorm 1 (S.base.metric t) x *
            Real.sqrt (hessNormSq (S.base.metric t) (u t) x) *
            Real.sqrt (hess3NormSq (S.base.metric t) (u t) x)) ≤
        a * hess3NormSq (S.base.metric t) (u t) x +
          σ * hessNormSq (S.base.metric t) (u t) x := by
    intro t ht x hx
    have hy := young_reaction_le hC₃ hH₁ hρ (hcurv t ht x (hsupp t ht x hx))
      (hshi t ht x (hsupp t ht x hx))
      (hessNormSq_nonneg (S.base.metric t) (u t) x) (hess3NormSq_nonneg (S.base.metric t) (u t) x)
    refine hy.trans ?_
    have h3 := hess3NormSq_nonneg (S.base.metric t) (u t) x
    have hle : (C₃ + C₃ * H₁ / 2) * (ρ ^ 2)⁻¹ ≤ a := by
      rw [hadef, hΛdef]
      have : 0 ≤ 4 * (ρ ^ 2)⁻¹ := by positivity
      have e : (4 + C₃ + C₃ * H₁ / 2) * (ρ ^ 2)⁻¹ =
          4 * (ρ ^ 2)⁻¹ + (C₃ + C₃ * H₁ / 2) * (ρ ^ 2)⁻¹ := by ring
      linarith
    rw [hσdef]
    linarith [mul_le_mul_of_nonneg_right hle h3]
  have hHK' : ∀ t ∈ Icc 0 T, ∀ x, 0 < pc.chi t x →
      hessNormSq (S.base.metric t) (u t) x ≤ B ^ 2 :=
    fun t ht x hx => hHK t ht x (hsupp t ht x hx)
  have hcore := heat_hess3NormSq_cutoff_le pc hT hreg hu hDu hB ha hσ le_rfl hsmall
    (hJ D S hS Du u hu) (hJ3 D S hS Du u hu)
    (fun t ht x => hEv D S hS Du u hu T t hT ht (hreg ht) (hDu ht) x)
    (fun t ht x => hEv3 D S hS Du u hu T t hT ht (hreg ht) (hDu ht) x) hHK' hRm' hreact'
    T ⟨hT.le, le_rfl⟩ p
  have hchi : pc.chi T p = 1 := by
    rw [hpc]
    exact cut.chi_eq_one p (by rw [riemannianEDistOf_self]; exact bot_le)
  rw [hchi, one_pow, mul_one] at hcore
  set X := hess3NormSq (S.base.metric T) (u T) p with hX
  have hX0 : 0 ≤ X := hess3NormSq_nonneg _ _ _
  have haT : a * T = Λ * θ := by
    rw [hadef, hTdef]
    field_simp
  have hΛ0 : 0 ≤ Λ := by positivity
  have hexp : Real.exp (-Λ) ≤ Real.exp (-(a * T)) :=
    Real.exp_le_exp.mpr (by rw [haT]; linarith [mul_le_of_le_one_right hΛ0 hθ1])
  have hσT : T * σ * T ≤ C₃ * H₁ / 2 := by
    have hTT : T * σ * T = C₃ * H₁ / 2 * θ ^ 2 := by
      rw [hσdef, hTdef]; field_simp
    rw [hTT]
    have hθ2 : θ ^ 2 ≤ 1 := pow_le_one₀ hθ.le hθ1
    exact mul_le_of_le_one_right (by positivity) hθ2
  have hεT' : ε * T ≤ 1 / 68 := by linarith
  have h9 : B ^ 2 * (ε * T) ≤ B ^ 2 * (1 / 68) := mul_le_mul_of_nonneg_left hεT' (sq_nonneg B)
  have hγ : T * σ * B ^ 2 * T ≤ C₃ * H₁ / 2 * B ^ 2 :=
    calc T * σ * B ^ 2 * T = T * σ * T * B ^ 2 := by ring
      _ ≤ C₃ * H₁ / 2 * B ^ 2 := mul_le_mul_of_nonneg_right hσT (sq_nonneg B)
  have hTX : T * (Real.exp (-Λ) * X) ≤ (2 + C₃ * H₁ / 2) * B ^ 2 := by
    have h1 : 9 * ε * B ^ 2 * T = 9 * (B ^ 2 * (ε * T)) := by ring
    have h2 : 0 ≤ B ^ 2 := sq_nonneg B
    have h3 : T * (Real.exp (-Λ) * X) ≤ T * (Real.exp (-(a * T)) * X) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp hX0) hT.le
    linarith
  have hE : Real.exp (-Λ) * Real.exp Λ = 1 := by
    rw [← Real.exp_add]; norm_num
  calc ρ ^ 2 * X = T * (Real.exp (-Λ) * X) * (Real.exp Λ / θ) := by
        rw [show T * (Real.exp (-Λ) * X) * (Real.exp Λ / θ) =
          ρ ^ 2 * X * (θ / θ) * (Real.exp (-Λ) * Real.exp Λ) by rw [hTdef]; ring,
          div_self hθ.ne', hE, mul_one, mul_one]
    _ ≤ (2 + C₃ * H₁ / 2) * B ^ 2 * (Real.exp Λ / θ) :=
        mul_le_mul_of_nonneg_right hTX (by positivity)
    _ = thirdCompactBallConst n H₁ C₃ * B ^ 2 := by
        unfold thirdCompactBallConst
        rw [hΛdef]
        ring

/-- **Local interior third-derivative estimate for the heat equation on a relatively compact
ball.** Let `θ = compactBallTheta n H₁` and `a = q - θ ρ²`. If `[a, q]` consists of interior
times of the flow and of `u`, `B̄_{g_a}(p, ρ)` is compact, and on it `|Rm| ≤ ρ⁻²`,
`|∇Rm| ≤ H₁ ρ⁻³` and `|∇²u|² ≤ K²` at all times of `[a, q]`, then
`ρ² |∇³u|²(q, p) ≤ thirdCompactBallConst n H₁ C₃ · K²`. -/
theorem heat_hess3NormSq_le_of_compactBall [NeZero (Module.finrank ℝ E)]
    {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn S)
    {q ρ H₁ : ℝ} (hρ : 0 < ρ) (hH₁ : 0 ≤ H₁)
    (hreg : Icc (q - compactBallTheta (Module.finrank ℝ E) H₁ * ρ ^ 2) q ⊆ D.regular) (p : M)
    (hball : IsCompact (riemannianClosedBallOf
      (S.base.metric (q - compactBallTheta (Module.finrank ℝ E) H₁ * ρ ^ 2)) p ρ))
    (hcurv : ∀ s ∈ Icc (q - compactBallTheta (Module.finrank ℝ E) H₁ * ρ ^ 2) q,
      ∀ y ∈ riemannianClosedBallOf
        (S.base.metric (q - compactBallTheta (Module.finrank ℝ E) H₁ * ρ ^ 2)) p ρ,
        curvDerivNorm 0 (S.base.metric s) y ≤ (ρ ^ 2)⁻¹)
    (hshi : ∀ s ∈ Icc (q - compactBallTheta (Module.finrank ℝ E) H₁ * ρ ^ 2) q,
      ∀ y ∈ riemannianClosedBallOf
        (S.base.metric (q - compactBallTheta (Module.finrank ℝ E) H₁ * ρ ^ 2)) p ρ,
        curvDerivNorm 1 (S.base.metric s) y ≤ H₁ / ρ ^ 3)
    {Du : RealTimeInterval} {u : ℝ → M → ℝ} (hu : IsHeatOn Du (flowG S) u)
    (hDu : Icc (q - compactBallTheta (Module.finrank ℝ E) H₁ * ρ ^ 2) q ⊆ Du.regular)
    (hJ : HessianJointSmoothOn I M) (hEv : HessianEvolutionOn I M)
    (hJ3 : ThirdJointSmoothOn I M) {C₃ : ℝ} (hC₃ : 0 ≤ C₃) (hEv3 : ThirdEvolutionOn I M C₃)
    {K : ℝ} (hK : 0 ≤ K)
    (hHK : ∀ s ∈ Icc (q - compactBallTheta (Module.finrank ℝ E) H₁ * ρ ^ 2) q,
      ∀ y ∈ riemannianClosedBallOf
        (S.base.metric (q - compactBallTheta (Module.finrank ℝ E) H₁ * ρ ^ 2)) p ρ,
        hessNormSq (S.base.metric s) (u s) y ≤ K ^ 2) :
    ρ ^ 2 * hess3NormSq (S.base.metric q) (u q) p ≤
      thirdCompactBallConst (Module.finrank ℝ E) H₁ C₃ * K ^ 2 := by
  set T := compactBallTheta (Module.finrank ℝ E) H₁ * ρ ^ 2 with hTdef
  set a := q - T with hadef
  have hmet (s : ℝ) : (S.timeShift a).base.metric s = S.base.metric (s + a) := rfl
  have hm0 : (S.timeShift a).base.metric 0 = S.base.metric a := by rw [hmet, zero_add]
  have hwin (s : ℝ) (hs : s ∈ Icc 0 T) : s + a ∈ Icc a q := by
    rw [hadef]; constructor <;> linarith [hs.1, hs.2]
  have hTa : T + a = q := by rw [hadef]; ring
  have h := heat_hess3NormSq_le_of_initialBall (isSolutionOn_timeShift hS a) hρ hH₁
    (fun s hs => hreg (hwin s hs)) p (by rw [hm0]; exact hball)
    (fun s hs y hy => by rw [hmet]; exact hcurv _ (hwin s hs) y (by rw [hm0] at hy; exact hy))
    (fun s hs y hy => by rw [hmet]; exact hshi _ (hwin s hs) y (by rw [hm0] at hy; exact hy))
    (isHeatOn_timeShift hu a) (fun s hs => hDu (hwin s hs)) hJ hEv hJ3 hC₃ hEv3 hK
    (fun s hs y hy => by
      rw [hmet]; exact hHK _ (hwin s hs) y (by rw [hm0] at hy; exact hy))
  rw [hmet, hTa] at h
  exact h

end Bamler.StdParabolic
