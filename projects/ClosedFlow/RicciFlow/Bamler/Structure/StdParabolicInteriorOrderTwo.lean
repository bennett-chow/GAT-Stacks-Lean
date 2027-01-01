/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.HeatHessianCompactBall
import RicciFlow.Bamler.Structure.SliceChartInteriorDerivativeChildren

/-!
# Interior Lemma 9.15(b) at order two

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Lemma 9.15(b)
(`Lem_std_par_est`), at order `(m₁, m₂) = (2, 0)` in the interior case `τ = r²`: under `HypB`,
`|∇²u| ≤ C₂(n) A r⁻²` on `P(x; r/2, -r²/4)`.

## Proof

Put `ρ = e^{-n²} r / 64` and `θ = compactBallTheta n H₁` with `H₁ = shiGradConst n (e^{-n²}/64)³`,
so that Shi's bound `|∇Rm| ≤ shiGradConst n r⁻³` reads `|∇Rm| ≤ H₁ ρ⁻³`. Fix `(q, y)` in
`P(x; r/2, -r²/4)` and `a = q - θρ²`.
1. Every `z ∈ B̄_{g_a}(y, ρ)` has `d_{g_t}(y, z) < r/32` (ball capture), so for `s ∈ [a, q]` the
   compact-ball gradient estimate at `(s, z)` gives `|∇u|²(s, z) ≤ C(n, H₁) A² / ρ²`.
2. The compact-ball Hessian estimate at `(q, y)` with this bound gives
   `ρ² |∇²u|²(q, y) ≤ e⁴ C(n, H₁)² A² / ρ²`.

The Hessian estimate rests on two analytic statements about the heat equation under Ricci flow,
kept here as statement-only children:
* `HessianJointSmoothStatement`: `(t, x) ↦ |∇²u|²` is jointly smooth at regular times;
* `HessianEvolutionStatement`: `□ |∇²u|² ≤ -2 |∇³u|² + 4 |Rm| |∇²u|²`.

## Main results

* `conclB_order_two`: Lemma 9.15(b) at order `(2, 0)`, `τ = r²`, on one manifold, from
  `HessianJointSmoothOn` and `HessianEvolutionOn` for it.
* `stdParabolicInteriorModelAt_two_of`: `StdParabolicInteriorModelAt 2` from the two children.

## Attribution

`hessNormSq_eq_zero_of_finrank_eq_zero` is adapted from the private
`normSq0S_eq_zero_of_finrank_eq_zero` of DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`, Apache License 2.0; see `NOTICE`), file
`Geometry/Flow/RicciFlow/Estimates/Curvature/Flatness.lean`. Changes: specialised to the
Hessian of a function.
-/

open Set Filter Bundle
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry.HeatGradient
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace Bamler.StdParabolic

/-- The Shi constant at the covering scale `ρ = e^{-n²} r / 64`. -/
def order2ShiConst (d : ℕ) : ℝ := shiGradConst d * (Real.exp (-(d : ℝ) ^ 2) / 64) ^ 3

theorem order2ShiConst_nonneg (d : ℕ) : 0 ≤ order2ShiConst d :=
  mul_nonneg (shiGradConst_nonneg d) (by positivity)

/-- The constant `C₂(n) = 4096 e^{2n²} e² C(n, H₁)` of Lemma 9.15(b) at order `(2, 0)`. -/
def hessConstBCompact (d : ℕ) : ℝ :=
  4096 * Real.exp ((d : ℝ) ^ 2) ^ 2 * Real.exp 2 * compactBallConst d (order2ShiConst d)

theorem hessConstBCompact_pos (d : ℕ) : 0 < hessConstBCompact d := by
  unfold hessConstBCompact
  have := compactBallConst_pos d (order2ShiConst_nonneg d)
  positivity

section Proved

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [I.Boundaryless] [SigmaCompactSpace M] in
/-- In dimension `0` every Hessian vanishes. -/
theorem hessNormSq_eq_zero_of_finrank_eq_zero (g : SmoothRiemannianMetric I M) (f : M → ℝ)
    (y : M) (h : Module.finrank ℝ E = 0) : hessNormSq g f y = 0 := by
  unfold hessNormSq
  split_ifs with hf
  · have hx : Module.finrank ℝ (TangentSpace I y) = 0 := by
      have hfin : Module.finrank ℝ (TangentSpace I y) = Module.finrank ℝ E := rfl
      rw [hfin, h]
    let b := Module.finBasis ℝ (TangentSpace I y)
    rw [hx] at b
    rw [normSq0S_eq_coord g y 2 b (basisInvMetric g y b) (basisInvMetric_isInverse g y b)]
    refine Finset.sum_eq_zero (fun I0 _ => Finset.sum_eq_zero (fun J0 _ => ?_))
    exact Fin.elim0 (I0 ⟨0, by norm_num⟩)
  · rfl

omit [I.Boundaryless] [SigmaCompactSpace M] in
/-- `|∇² f| = |∇²f|²^{1/2}` for a smooth function. -/
theorem funDerivNorm_two_eq_sqrt_hessNormSq (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (y : M) :
    funDerivNorm g 2 f y = Real.sqrt (hessNormSq g f y) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)
  simp only [funDerivNorm, hf, dite_true]
  rw [Perelman.CanonicalNeighborhood.iterCov_zeroTensor_two_eq_hessianSec g _ f hf
    (fun z => Tensor0SField.fromScalarField_apply _ f hf z Fin.elim0), hessNormSq_eq g hf y]
  rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- The triangle inequality in the form `d(x, z) < α + β`. -/
theorem riemannianEDistOf_lt_add {g : SmoothRiemannianMetric I M} {x y z : M} {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (h1 : riemannianEDistOf g x y < ENNReal.ofReal α)
    (h2 : riemannianEDistOf g y z ≤ ENNReal.ofReal β) :
    riemannianEDistOf g x z < ENNReal.ofReal (α + β) :=
  calc riemannianEDistOf g x z ≤ riemannianEDistOf g x y + riemannianEDistOf g y z :=
        riemannianEDistOf_triangle _ x y z
    _ < ENNReal.ofReal α + ENNReal.ofReal β :=
        ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2) h1 h2
    _ = ENNReal.ofReal (α + β) := (ENNReal.ofReal_add hα hβ).symm

/-- **The data on a small closed ball.** Under `HypB` with `τ = r²`, let `ρ < e^{-n²} r / 32`,
`ρ ≤ r`, `θ ρ² ≤ r²/16` and `shiGradConst n r⁻³ ≤ H₁ ρ⁻³`. For `s ∈ [t - 5r²/16, t]`,
`d_{g_t}(x, z) < 5r/8` and `a = s - θρ²`, the closed ball `B̄_{g_a}(z, ρ)` is compact, lies in
`B_{g_t}(z, r/32)`, and on it `|Rm| ≤ ρ⁻²`, `|∇Rm| ≤ H₁ ρ⁻³` and `|u| ≤ A` at all times of
`[a, s] ⊆ (t - r², t]`. -/
theorem order_two_ball_facts {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}
    (hS : IsSolutionOn S) {Du : RealTimeInterval} {u : ℝ → M → ℝ} {x : M} {t r A α : ℝ}
    (h : HypB S Du u x t r (r ^ 2) A α) {ρ θ H₁ : ℝ} (hρ : 0 < ρ)
    (hρc : ρ < Real.exp (-(Module.finrank ℝ E : ℝ) ^ 2) * (r / 32)) (hρr : ρ ≤ r)
    (hθ : 0 ≤ θ) (hθρ : θ * ρ ^ 2 ≤ r ^ 2 / 16)
    (hH₁ : shiGradConst (Module.finrank ℝ E) / r ^ 3 ≤ H₁ / ρ ^ 3)
    {s : ℝ} {z : M} (hs : s ∈ Icc (t - 5 * r ^ 2 / 16) t)
    (hz : riemannianEDistOf (S.base.metric t) x z < ENNReal.ofReal (5 * r / 8)) :
    IsCompact (riemannianClosedBallOf (S.base.metric (s - θ * ρ ^ 2)) z ρ) ∧
      (∀ s' ∈ Icc (s - θ * ρ ^ 2) s,
        ∀ w ∈ riemannianClosedBallOf (S.base.metric (s - θ * ρ ^ 2)) z ρ,
          curvDerivNorm 0 (S.base.metric s') w ≤ (ρ ^ 2)⁻¹) ∧
      (∀ s' ∈ Icc (s - θ * ρ ^ 2) s,
        ∀ w ∈ riemannianClosedBallOf (S.base.metric (s - θ * ρ ^ 2)) z ρ,
          curvDerivNorm 1 (S.base.metric s') w ≤ H₁ / ρ ^ 3) ∧
      (∀ s' ∈ Icc (s - θ * ρ ^ 2) s,
        ∀ w ∈ riemannianClosedBallOf (S.base.metric (s - θ * ρ ^ 2)) z ρ, |u s' w| ≤ A) ∧
      Icc (s - θ * ρ ^ 2) s ⊆ Ioc (t - r ^ 2) t ∧
      (∀ w ∈ riemannianClosedBallOf (S.base.metric (s - θ * ρ ^ 2)) z ρ,
        riemannianEDistOf (S.base.metric t) z w < ENNReal.ofReal (r / 32)) := by
  have hr := h.r_pos
  set a := s - θ * ρ ^ 2 with hadef
  have hwin : uIcc t (t + -(r ^ 2)) = Icc (t - r ^ 2) t := by
    rw [uIcc_of_ge (by nlinarith [sq_nonneg r])]; ring_nf
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hθρ0 : 0 ≤ θ * ρ ^ 2 := by positivity
  have hwin1 : Icc a s ⊆ Icc (t - r ^ 2 / 2) t := fun s' hs' =>
    ⟨by nlinarith [hs'.1, hs.1], hs'.2.trans hs.2⟩
  have hwin2 : Icc a s ⊆ Ioc (t - r ^ 2) t := fun s' hs' =>
    ⟨by nlinarith [hs'.1, hs.1], hs'.2.trans hs.2⟩
  have hwin3 : Icc a s ⊆ Icc (t - r ^ 2) t := fun s' hs' =>
    ⟨(hwin2 hs').1.le, (hwin2 hs').2⟩
  have has : a ∈ Icc a s := ⟨le_rfl, by rw [hadef]; linarith⟩
  have hcap : ∀ w ∈ riemannianClosedBallOf (S.base.metric a) z ρ,
      riemannianEDistOf (S.base.metric t) z w < ENNReal.ofReal (r / 32) := by
    intro w hw
    refine flow_dist_lt_of_ball_subset hS hr (by positivity) h.carrier h.regular
      h.curvature (hwin3 has) (fun w' hw' => ?_) ?_
    · exact (riemannianEDistOf_lt_add (by linarith) (by linarith) hz hw').trans_le
        (ENNReal.ofReal_le_ofReal (by linarith))
    · exact (show riemannianEDistOf (S.base.metric a) z w ≤ ENNReal.ofReal ρ from hw).trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hρc)
  have hxw : ∀ w ∈ riemannianClosedBallOf (S.base.metric a) z ρ,
      riemannianEDistOf (S.base.metric t) x w < ENNReal.ofReal (21 * r / 32) := fun w hw =>
    (riemannianEDistOf_lt_add (by linarith) (by linarith) hz (hcap w hw).le).trans_le
      (ENNReal.ofReal_le_ofReal (by linarith))
  have hxwr : ∀ w ∈ riemannianClosedBallOf (S.base.metric a) z ρ,
      riemannianEDistOf (S.base.metric t) x w < ENNReal.ofReal r := fun w hw =>
    (hxw w hw).trans_le (ENNReal.ofReal_le_ofReal (by linarith))
  have hball : IsCompact (riemannianClosedBallOf (S.base.metric a) z ρ) :=
    h.isCompact_closure.of_isClosed_subset
      (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _)
      (fun w hw => subset_closure (hxwr w hw))
  have hmemP : ∀ s' ∈ Icc a s, ∀ w ∈ riemannianClosedBallOf (S.base.metric a) z ρ,
      (s', w) ∈ parabolicNbhd S.base.metric x t r (-(r ^ 2)) := fun s' hs' w hw =>
    ⟨by rw [hwin]; exact hwin3 hs', hxwr w hw⟩
  refine ⟨hball, fun s' hs' w hw => ?_, fun s' hs' w hw => ?_,
    fun s' hs' w hw => h.bound (s', w) (hmemP s' hs' w hw), hwin2, hcap⟩
  · exact (h.curvature (s', w) (hmemP s' hs' w hw)).trans
      (inv_anti₀ (by positivity) (pow_le_pow_left₀ hρ.le hρr 2))
  · refine (curvDerivNorm_one_le_of_closedBall_subset hS hr h.carrier h.regular
      h.curvature h.isCompact_closure (z := w) (fun w' hw' => ?_) (hwin1 hs')).trans hH₁
    exact (riemannianEDistOf_lt_add (by linarith) (by linarith) (hxw w hw) hw').trans_le
      (ENNReal.ofReal_le_ofReal (by linarith))

/-- The covering scale `ρ = e^{-n²} r / 64` of the order-two and order-three estimates. -/
def order2Rho (d : ℕ) (r : ℝ) : ℝ := Real.exp (-(d : ℝ) ^ 2) * r / 64

/-- The scale facts at `ρ = order2Rho n r`, `θ = compactBallTheta n H₁`,
`H₁ = order2ShiConst n`. -/
theorem order2_scale_facts (d : ℕ) {r : ℝ} (hr : 0 < r) :
    0 < order2Rho d r ∧ order2Rho d r < Real.exp (-(d : ℝ) ^ 2) * (r / 32) ∧
      order2Rho d r ≤ r ∧
      compactBallTheta d (order2ShiConst d) * order2Rho d r ^ 2 ≤ r ^ 2 / 4096 ∧
      shiGradConst d / r ^ 3 ≤ order2ShiConst d / order2Rho d r ^ 3 := by
  set c : ℝ := Real.exp (-(d : ℝ) ^ 2) with hcdef
  have hc : 0 < c := Real.exp_pos _
  have hc1 : c ≤ 1 := by
    rw [hcdef]; exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (d : ℝ)])
  have hρ : 0 < order2Rho d r := by unfold order2Rho; positivity
  have hρr : order2Rho d r ≤ r / 64 := by unfold order2Rho; rw [← hcdef]; nlinarith
  obtain ⟨hθ, hθ1, -⟩ := compactBallTheta_spec d (order2ShiConst_nonneg d)
  refine ⟨hρ, by unfold order2Rho; rw [← hcdef]; nlinarith, by linarith, ?_, ?_⟩
  · have h1 : compactBallTheta d (order2ShiConst d) * order2Rho d r ^ 2 ≤ order2Rho d r ^ 2 := by
      nlinarith [sq_nonneg (order2Rho d r)]
    have h2 : order2Rho d r ^ 2 ≤ (r / 64) ^ 2 := pow_le_pow_left₀ hρ.le hρr 2
    nlinarith
  · refine le_of_eq ?_
    rw [order2ShiConst, order2Rho, ← hcdef]
    field_simp

/-- **Pointwise gradient bound at the covering scale.** Under `HypB` with `τ = r²` and interior
regularity, at `(s, z)` with `s ∈ [t - 5r²/16, t]` and `d_{g_t}(x, z) < 5r/8`,
`|∇u|²(s, z) ≤ C(n, H₁) A² / ρ²`, `ρ = order2Rho n r`. -/
theorem order2_gradNormSq_le [NeZero (Module.finrank ℝ E)] {D : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn S) {Du : RealTimeInterval}
    {u : ℝ → M → ℝ} {x : M} {t r A α : ℝ} (h : HypB S Du u x t r (r ^ 2) A α)
    (hreg : Ioc (t - r ^ 2) t ⊆ D.regular) (hregu : Ioc (t - r ^ 2) t ⊆ Du.regular)
    {s : ℝ} {z : M} (hs : s ∈ Icc (t - 5 * r ^ 2 / 16) t)
    (hz : riemannianEDistOf (S.base.metric t) x z < ENNReal.ofReal (5 * r / 8)) :
    gradNormSq (S.base.metric s) (u s) z ≤
      compactBallConst (Module.finrank ℝ E) (order2ShiConst (Module.finrank ℝ E)) * A ^ 2 /
        order2Rho (Module.finrank ℝ E) r ^ 2 := by
  obtain ⟨hρ, hρc, hρr, hθρ, hshi⟩ := order2_scale_facts (Module.finrank ℝ E) h.r_pos
  have hH₁ := order2ShiConst_nonneg (Module.finrank ℝ E)
  have hθ := (compactBallTheta_spec (Module.finrank ℝ E) hH₁).1
  obtain ⟨hballz, hc0z, hc1z, huz, hwinz, -⟩ :=
    order_two_ball_facts hS h hρ hρc hρr hθ.le (by nlinarith [pow_pos h.r_pos 2]) hshi hs hz
  have hest := heat_gradNormSq_le_of_compactBall hS hρ hH₁
    (fun s' hs'' => hreg (hwinz hs'')) z hballz hc0z hc1z h.heat
    (fun s' hs'' => hregu (hwinz hs'')) h.bound_nonneg huz
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact hest

/-- **Pointwise Hessian bound at the covering scale.** Under `HypB` with `τ = r²` and interior
regularity, at `(s, z)` with `s ∈ [t - 9r²/32, t]` and `d_{g_t}(x, z) < 9r/16`,
`ρ² |∇²u|²(s, z) ≤ e⁴ C(n, H₁) · C(n, H₁) A² / ρ²`, `ρ = order2Rho n r`. -/
theorem order2_hessNormSq_le [NeZero (Module.finrank ℝ E)] (hJ : HessianJointSmoothOn I M)
    (hEv : HessianEvolutionOn I M) {D : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn S) {Du : RealTimeInterval}
    {u : ℝ → M → ℝ} {x : M} {t r A α : ℝ} (h : HypB S Du u x t r (r ^ 2) A α)
    (hreg : Ioc (t - r ^ 2) t ⊆ D.regular) (hregu : Ioc (t - r ^ 2) t ⊆ Du.regular)
    {s : ℝ} {z : M} (hs : s ∈ Icc (t - 9 * r ^ 2 / 32) t)
    (hz : riemannianEDistOf (S.base.metric t) x z < ENNReal.ofReal (9 * r / 16)) :
    order2Rho (Module.finrank ℝ E) r ^ 2 * hessNormSq (S.base.metric s) (u s) z ≤
      hessCompactBallConst (Module.finrank ℝ E) (order2ShiConst (Module.finrank ℝ E)) *
        (compactBallConst (Module.finrank ℝ E) (order2ShiConst (Module.finrank ℝ E)) * A ^ 2 /
          order2Rho (Module.finrank ℝ E) r ^ 2) := by
  have hr := h.r_pos
  obtain ⟨hρ, hρc, hρr, hθρ, hshi⟩ := order2_scale_facts (Module.finrank ℝ E) hr
  have hH₁ := order2ShiConst_nonneg (Module.finrank ℝ E)
  have hθ := (compactBallTheta_spec (Module.finrank ℝ E) hH₁).1
  have hC := compactBallConst_pos (Module.finrank ℝ E) hH₁
  have hs' : s ∈ Icc (t - 5 * r ^ 2 / 16) t := ⟨by nlinarith [hs.1, pow_pos hr 2], hs.2⟩
  have hz' : riemannianEDistOf (S.base.metric t) x z < ENNReal.ofReal (5 * r / 8) :=
    hz.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
  obtain ⟨hball, hc0, hc1, -, hwin, hcap⟩ :=
    order_two_ball_facts hS h hρ hρc hρr hθ.le (by nlinarith [pow_pos hr 2]) hshi hs' hz'
  set K : ℝ := Real.sqrt (compactBallConst (Module.finrank ℝ E)
    (order2ShiConst (Module.finrank ℝ E))) * A / order2Rho (Module.finrank ℝ E) r with hKdef
  have hK : 0 ≤ K := by have := h.bound_nonneg; positivity
  have hK2 : K ^ 2 = compactBallConst (Module.finrank ℝ E)
      (order2ShiConst (Module.finrank ℝ E)) * A ^ 2 / order2Rho (Module.finrank ℝ E) r ^ 2 := by
    rw [hKdef, div_pow, mul_pow, Real.sq_sqrt hC.le]
  rw [← hK2]
  refine heat_hessNormSq_le_of_compactBall hS hρ hH₁
    (fun s' hs'' => hreg (hwin hs'')) z hball hc0 hc1 h.heat
    (fun s' hs'' => hregu (hwin hs'')) hJ hEv hK (fun s' hs'' w hw => ?_)
  rw [hK2]
  have hs'' : s' ∈ Icc (t - 5 * r ^ 2 / 16) t :=
    ⟨by nlinarith [hs''.1, hs.1, pow_pos hr 2], hs''.2.trans hs.2⟩
  have hw' : riemannianEDistOf (S.base.metric t) x w < ENNReal.ofReal (5 * r / 8) :=
    (riemannianEDistOf_lt_add (by linarith) (by linarith) hz (hcap w hw).le).trans_le
      (ENNReal.ofReal_le_ofReal (by linarith))
  exact order2_gradNormSq_le hS h hreg hregu hs'' hw'

/-- **Lemma 9.15(b) at order `(2, 0)` in the interior case `τ = r²`.** Under `HypB` with `τ = r²`
and interior regularity of the times `(t - r², t]` for the flow and the solution, on a manifold on
which `|∇²u|²` is jointly smooth and satisfies `□ |∇²u|² ≤ -2 |∇³u|² + 4 |Rm| |∇²u|²` for every
Ricci flow and heat solution, `|∇²u| ≤ C₂(n) A r⁻²` on `P(x; r/2, -r²/4)` with
`C₂(n) = hessConstBCompact n`. -/
theorem conclB_order_two (hJ : HessianJointSmoothOn I M) (hEv : HessianEvolutionOn I M)
    {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}
    (hS : IsSolutionOn S) {Du : RealTimeInterval} {u : ℝ → M → ℝ} {x : M} {t r A α : ℝ}
    (h : HypB S Du u x t r (r ^ 2) A α)
    (hreg : Ioc (t - r ^ 2) t ⊆ D.regular) (hregu : Ioc (t - r ^ 2) t ⊆ Du.regular) :
    ConclB S u x t r (r ^ 2) A (hessConstBCompact (Module.finrank ℝ E)) 2 0 := by
  have hr := h.r_pos
  have hA := h.bound_nonneg
  set n := Module.finrank ℝ E with hn
  set c : ℝ := Real.exp (-(n : ℝ) ^ 2) with hcdef
  set L : ℝ := Real.exp ((n : ℝ) ^ 2) with hLdef
  have hcL : c * L = 1 := by rw [hcdef, hLdef, ← Real.exp_add]; simp
  obtain ⟨hρ, -, -, -, -⟩ := order2_scale_facts n hr
  set ρ : ℝ := order2Rho n r with hρdef
  set H₁ := order2ShiConst n with hH₁def
  have hH₁ : 0 ≤ H₁ := order2ShiConst_nonneg n
  set C := compactBallConst n H₁ with hCdef
  have hC : 0 < C := compactBallConst_pos n hH₁
  have key : ∀ p ∈ parabolicNbhd S.base.metric x t (r / 2) (-min (r ^ 2) (r ^ 2 / 4)),
      mixedDerivNorm S.base.metric 2 0 u p.1 p.2 ≤
        hessConstBCompact n * A * r ^ (-((2 + 2 * 0 : ℕ) : ℤ)) := by
    rintro ⟨q, y⟩ ⟨hq, hy⟩
    have hmin : min (r ^ 2) (r ^ 2 / 4) = r ^ 2 / 4 := min_eq_right (by nlinarith)
    rw [hmin, uIcc_of_ge (by nlinarith)] at hq
    change q ∈ Icc (t + -(r ^ 2 / 4)) t at hq
    change riemannianEDistOf (S.base.metric t) x y < ENNReal.ofReal (r / 2) at hy
    have hqwin : q ∈ Icc (t - r ^ 2) t := ⟨by nlinarith [hq.1], hq.2⟩
    have hsm : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u q) := h.heat.sliceSmooth q (h.heat_carrier hqwin)
    simp only [mixedDerivNorm, iteratedDeriv_zero]
    rw [funDerivNorm_two_eq_sqrt_hessNormSq _ hsm]
    have hpow : r ^ (-((2 + 2 * 0 : ℕ) : ℤ)) = (r ^ 2)⁻¹ := by
      rw [show ((2 + 2 * 0 : ℕ) : ℤ) = ((2 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
    have hB0 : 0 ≤ hessConstBCompact n * A * (r ^ 2)⁻¹ :=
      mul_nonneg (mul_nonneg (hessConstBCompact_pos n).le hA) (by positivity)
    rw [hpow, Real.sqrt_le_left hB0]
    set X := hessNormSq (S.base.metric q) (u q) y with hX
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · rw [hX, hessNormSq_eq_zero_of_finrank_eq_zero _ _ _ hn0]
      positivity
    · have : NeZero n := ⟨hnpos.ne'⟩
      have hq' : q ∈ Icc (t - 9 * r ^ 2 / 32) t := ⟨by nlinarith [hq.1, pow_pos hr 2], hq.2⟩
      have hy' : riemannianEDistOf (S.base.metric t) x y < ENNReal.ofReal (9 * r / 16) :=
        hy.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
      have hest := order2_hessNormSq_le hJ hEv hS h hreg hregu hq' hy'
      change ρ ^ 2 * X ≤ hessCompactBallConst n H₁ * (C * A ^ 2 / ρ ^ 2) at hest
      have hE4 : Real.exp 2 ^ 2 = Real.exp 4 := by
        rw [sq, ← Real.exp_add]; norm_num
      have hρL : ρ * (64 * L / r) = 1 := by
        rw [hρdef, order2Rho, ← hcdef]
        field_simp
        nlinarith [hcL]
      have hBeq : hessConstBCompact n * A * (r ^ 2)⁻¹ = Real.exp 2 * C * A / ρ ^ 2 := by
        have hρ' : (ρ ^ 2)⁻¹ = (64 * L / r) ^ 2 := by
          rw [← inv_pow]
          congr 1
          rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ hρ.ne', mul_comm]
          exact hρL
        rw [div_eq_mul_inv, hρ', hessConstBCompact, ← hLdef, ← hH₁def, ← hCdef]
        field_simp
        ring
      rw [hBeq]
      have hsq : (Real.exp 2 * C * A / ρ ^ 2) ^ 2 =
          hessCompactBallConst n H₁ * (C * A ^ 2 / ρ ^ 2) / ρ ^ 2 := by
        rw [hessCompactBallConst, ← hCdef, ← hE4]
        field_simp
      rw [hsq, le_div_iff₀ (by positivity), mul_comm]
      exact hest
  refine ⟨fun _ => key, fun K hK p hp => ?_⟩
  have hsum := sum_dataBound_nonneg (S := S) (u := u) (τ := r ^ 2) hr _ hK
  have := mul_nonneg (hessConstBCompact_pos n).le hsum
  linarith [key p hp]

end Proved

universe u uE

/-- **Child (joint smoothness of `|∇²u|²`).** On every manifold modelled on a finite-dimensional
inner product space, for every Ricci flow `S` and every solution `u` of the heat equation,
`(t, x) ↦ |∇²u_t|²_{g_t}(x)` is smooth on `(D.regular ∩ Du.regular) × M`. -/
def HessianJointSmoothStatement : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [SigmaCompactSpace M], HessianJointSmoothOn 𝓘(ℝ, E) M

/-- **Child (evolution inequality of `|∇²u|²`).** On every manifold modelled on a
finite-dimensional inner product space, for every Ricci flow and every solution `u` of the heat
equation, `□ |∇²u|² ≤ -2 |∇³u|² + 4 |Rm| |∇²u|²` at every time that is regular for both. -/
def HessianEvolutionStatement : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [SigmaCompactSpace M], HessianEvolutionOn 𝓘(ℝ, E) M

/-- **The interior Lemma 9.15(b) at order two**, from the two analytic children, with the
constant `hessConstBCompact n`. -/
theorem stdParabolicInteriorModelAt_two_of (hJ : HessianJointSmoothStatement.{u, uE})
    (hEv : HessianEvolutionStatement.{u, uE}) : StdParabolicInteriorModelAt.{u, uE} 2 := by
  intro n
  refine ⟨hessConstBCompact n, (hessConstBCompact_pos n).le, ?_⟩
  intro E _ _ _ hn M _ _ _ _ _ D S hS Du u x t r A α h hreg hregu
  have h2 := conclB_order_two (hJ E M) (hEv E M) hS h hreg hregu
  rwa [hn] at h2

end Bamler.StdParabolic
