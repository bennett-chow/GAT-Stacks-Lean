/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.HeatThirdCompactBall
import RicciFlow.Bamler.Structure.StdParabolicInteriorOrderTwo

/-!
# Interior Lemma 9.15(b) at order three

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Lemma 9.15(b)
(`Lem_std_par_est`), at order `(m₁, m₂) = (3, 0)` in the interior case `τ = r²`: under `HypB`,
`|∇³u| ≤ C₃(n) A r⁻³` on `P(x; r/2, -r²/4)`.

## Proof

With `ρ = order2Rho n r` and `θ` as at order two, fix `(q, y)` in `P(x; r/2, -r²/4)` and
`a = q - θρ²`. Every `z ∈ B̄_{g_a}(y, ρ)` has `d_{g_t}(x, z) < 9r/16`, so the pointwise Hessian
bound `order2_hessNormSq_le` gives `|∇²u|² ≤ K²` on `[a, q] × B̄_{g_a}(y, ρ)`. The compact-ball
third-derivative estimate `heat_hess3NormSq_le_of_compactBall` at `(q, y)`, which uses Shi's bound
`|∇Rm| ≤ H₁ ρ⁻³` for the reaction term `|∇Rm| |∇²u| |∇³u|`, then gives
`ρ² |∇³u|²(q, y) ≤ C K²`.

Besides the two order-two children (`HessianJointSmoothStatement`, `HessianEvolutionStatement`)
the proof uses one more statement-only child, `ThirdOrderHeatStatement`: the joint smoothness of
`|∇³u|²` and `□ |∇³u|² ≤ -2 |∇⁴u|² + C(n) (|Rm| |∇³u|² + |∇Rm| |∇²u| |∇³u|)`.

## Main results

* `conclB_order_three`: Lemma 9.15(b) at order `(3, 0)`, `τ = r²`, on one manifold.
* `stdParabolicInteriorModelAt_three_of`: `StdParabolicInteriorModelAt 3` from the three
  children.

## Attribution

`hess3NormSq_eq_zero_of_finrank_eq_zero` is adapted from the private
`normSq0S_eq_zero_of_finrank_eq_zero` of DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`, Apache License 2.0; see `NOTICE`), file
`Geometry/Flow/RicciFlow/Estimates/Curvature/Flatness.lean`. Changes: specialised to the third
covariant derivative of a function.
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

/-- The constant `C₃(n, C) = 64³ e^{3n²} e² C(n, H₁) (C₃'(n, H₁, C))^{1/2}` of Lemma 9.15(b) at
order `(3, 0)`, for the evolution constant `C` of `|∇³u|²`. -/
def thirdConstBCompact (d : ℕ) (C : ℝ) : ℝ :=
  262144 * Real.exp ((d : ℝ) ^ 2) ^ 3 * Real.exp 2 * compactBallConst d (order2ShiConst d) *
    Real.sqrt (thirdCompactBallConst d (order2ShiConst d) C)

theorem thirdConstBCompact_nonneg (d : ℕ) (C : ℝ) : 0 ≤ thirdConstBCompact d C := by
  unfold thirdConstBCompact
  have := compactBallConst_pos d (order2ShiConst_nonneg d)
  positivity

section Proved

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [I.Boundaryless] [SigmaCompactSpace M] in
/-- In dimension `0` every third covariant derivative vanishes. -/
theorem hess3NormSq_eq_zero_of_finrank_eq_zero (g : SmoothRiemannianMetric I M) (f : M → ℝ)
    (y : M) (h : Module.finrank ℝ E = 0) : hess3NormSq g f y = 0 := by
  unfold hess3NormSq
  split_ifs with hf
  · have hx : Module.finrank ℝ (TangentSpace I y) = 0 := by
      have hfin : Module.finrank ℝ (TangentSpace I y) = Module.finrank ℝ E := rfl
      rw [hfin, h]
    let b := Module.finBasis ℝ (TangentSpace I y)
    rw [hx] at b
    rw [normSq0S_eq_coord g y 3 b (basisInvMetric g y b) (basisInvMetric_isInverse g y b)]
    refine Finset.sum_eq_zero (fun I0 _ => Finset.sum_eq_zero (fun J0 _ => ?_))
    exact Fin.elim0 (I0 ⟨0, by norm_num⟩)
  · rfl

omit [I.Boundaryless] [SigmaCompactSpace M] in
/-- `|∇³ f| = |∇³f|²^{1/2}` for a smooth function. -/
theorem funDerivNorm_three_eq_sqrt_hess3NormSq (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (y : M) :
    funDerivNorm g 3 f y = Real.sqrt (hess3NormSq g f y) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)
  simp only [funDerivNorm, hf, dite_true]
  rw [iterCov_succ, Perelman.CanonicalNeighborhood.iterCov_zeroTensor_two_eq_hessianSec g _ f hf
    (fun z => Tensor0SField.fromScalarField_apply _ f hf z Fin.elim0), hess3NormSq_eq g hf y]
  rfl

/-- **Lemma 9.15(b) at order `(3, 0)` in the interior case `τ = r²`.** Under `HypB` with `τ = r²`
and interior regularity of `(t - r², t]`, on a manifold with the joint smoothness and evolution
inequalities of `|∇²u|²` and of `|∇³u|²` (constant `C₃ ≥ 0`),
`|∇³u| ≤ C₃(n, C₃) A r⁻³` on `P(x; r/2, -r²/4)` with `C₃(n, C₃) = thirdConstBCompact n C₃`. -/
theorem conclB_order_three (hJ : HessianJointSmoothOn I M) (hEv : HessianEvolutionOn I M)
    (hJ3 : ThirdJointSmoothOn I M) {C₃ : ℝ} (hC₃ : 0 ≤ C₃) (hEv3 : ThirdEvolutionOn I M C₃)
    {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}
    (hS : IsSolutionOn S) {Du : RealTimeInterval} {u : ℝ → M → ℝ} {x : M} {t r A α : ℝ}
    (h : HypB S Du u x t r (r ^ 2) A α)
    (hreg : Ioc (t - r ^ 2) t ⊆ D.regular) (hregu : Ioc (t - r ^ 2) t ⊆ Du.regular) :
    ConclB S u x t r (r ^ 2) A (thirdConstBCompact (Module.finrank ℝ E) C₃) 3 0 := by
  have hr := h.r_pos
  have hA := h.bound_nonneg
  set n := Module.finrank ℝ E with hn
  set c : ℝ := Real.exp (-(n : ℝ) ^ 2) with hcdef
  set L : ℝ := Real.exp ((n : ℝ) ^ 2) with hLdef
  have hcL : c * L = 1 := by rw [hcdef, hLdef, ← Real.exp_add]; simp
  obtain ⟨hρ, hρc, hρr, hθρ, hshi⟩ := order2_scale_facts n hr
  set ρ : ℝ := order2Rho n r with hρdef
  set H₁ := order2ShiConst n with hH₁def
  have hH₁ : 0 ≤ H₁ := order2ShiConst_nonneg n
  have hθ := (compactBallTheta_spec n hH₁).1
  set C := compactBallConst n H₁ with hCdef
  have hC : 0 < C := compactBallConst_pos n hH₁
  set C' := thirdCompactBallConst n H₁ C₃ with hC'def
  have hC' : 0 < C' := thirdCompactBallConst_pos n hH₁ hC₃
  have key : ∀ p ∈ parabolicNbhd S.base.metric x t (r / 2) (-min (r ^ 2) (r ^ 2 / 4)),
      mixedDerivNorm S.base.metric 3 0 u p.1 p.2 ≤
        thirdConstBCompact n C₃ * A * r ^ (-((3 + 2 * 0 : ℕ) : ℤ)) := by
    rintro ⟨q, y⟩ ⟨hq, hy⟩
    have hmin : min (r ^ 2) (r ^ 2 / 4) = r ^ 2 / 4 := min_eq_right (by nlinarith)
    rw [hmin, uIcc_of_ge (by nlinarith)] at hq
    change q ∈ Icc (t + -(r ^ 2 / 4)) t at hq
    change riemannianEDistOf (S.base.metric t) x y < ENNReal.ofReal (r / 2) at hy
    have hqwin : q ∈ Icc (t - r ^ 2) t := ⟨by nlinarith [hq.1], hq.2⟩
    have hsm : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u q) := h.heat.sliceSmooth q (h.heat_carrier hqwin)
    simp only [mixedDerivNorm, iteratedDeriv_zero]
    rw [funDerivNorm_three_eq_sqrt_hess3NormSq _ hsm]
    have hpow : r ^ (-((3 + 2 * 0 : ℕ) : ℤ)) = (r ^ 3)⁻¹ := by
      rw [show ((3 + 2 * 0 : ℕ) : ℤ) = ((3 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
    have hB0 : 0 ≤ thirdConstBCompact n C₃ * A * (r ^ 3)⁻¹ :=
      mul_nonneg (mul_nonneg (thirdConstBCompact_nonneg n C₃) hA) (by positivity)
    rw [hpow, Real.sqrt_le_left hB0]
    set X := hess3NormSq (S.base.metric q) (u q) y with hX
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · rw [hX, hess3NormSq_eq_zero_of_finrank_eq_zero _ _ _ hn0]
      positivity
    · have : NeZero n := ⟨hnpos.ne'⟩
      have hq' : q ∈ Icc (t - 5 * r ^ 2 / 16) t := ⟨by nlinarith [hq.1, pow_pos hr 2], hq.2⟩
      have hy' : riemannianEDistOf (S.base.metric t) x y < ENNReal.ofReal (5 * r / 8) :=
        hy.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
      obtain ⟨hball, hc0, hc1, -, hwin, hcap⟩ :=
        order_two_ball_facts hS h hρ hρc hρr hθ.le (by nlinarith [pow_pos hr 2]) hshi hq' hy'
      set Q : ℝ := hessCompactBallConst n H₁ * (C * A ^ 2 / ρ ^ 2) with hQdef
      have hQ : 0 ≤ Q := by
        have := hessCompactBallConst_pos n hH₁
        positivity
      set K : ℝ := Real.sqrt (Q / ρ ^ 2) with hKdef
      have hK : 0 ≤ K := Real.sqrt_nonneg _
      have hK2 : K ^ 2 = Q / ρ ^ 2 := Real.sq_sqrt (by positivity)
      have hHK : ∀ s ∈ Icc (q - compactBallTheta n H₁ * ρ ^ 2) q,
          ∀ z ∈ riemannianClosedBallOf (S.base.metric (q - compactBallTheta n H₁ * ρ ^ 2)) y ρ,
            hessNormSq (S.base.metric s) (u s) z ≤ K ^ 2 := by
        intro s hs z hz
        have hs' : s ∈ Icc (t - 9 * r ^ 2 / 32) t :=
          ⟨by nlinarith [hs.1, hq.1, pow_pos hr 2], hs.2.trans hq.2⟩
        have hz' : riemannianEDistOf (S.base.metric t) x z < ENNReal.ofReal (9 * r / 16) :=
          (riemannianEDistOf_lt_add (by linarith) (by linarith) hy (hcap z hz).le).trans_le
            (ENNReal.ofReal_le_ofReal (by linarith))
        have hest := order2_hessNormSq_le hJ hEv hS h hreg hregu hs' hz'
        rw [hK2, le_div_iff₀ (by positivity), mul_comm]
        exact hest
      have hest := heat_hess3NormSq_le_of_compactBall hS hρ hH₁
        (fun s' hs' => hreg (hwin hs')) y hball hc0 hc1 h.heat
        (fun s' hs' => hregu (hwin hs')) hJ hEv hJ3 hC₃ hEv3 hK hHK
      change ρ ^ 2 * X ≤ C' * K ^ 2 at hest
      have hE4 : Real.exp 2 ^ 2 = Real.exp 4 := by
        rw [sq, ← Real.exp_add]; norm_num
      have hρL : ρ * (64 * L / r) = 1 := by
        rw [hρdef, order2Rho, ← hcdef]
        field_simp
        nlinarith [hcL]
      have hBeq : thirdConstBCompact n C₃ * A * (r ^ 3)⁻¹ =
          Real.sqrt C' * Real.exp 2 * C * A / ρ ^ 3 := by
        have hρ' : (ρ ^ 3)⁻¹ = (64 * L / r) ^ 3 := by
          rw [← inv_pow]
          congr 1
          rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ hρ.ne', mul_comm]
          exact hρL
        rw [div_eq_mul_inv, hρ', thirdConstBCompact, ← hLdef, ← hH₁def, ← hCdef, ← hC'def]
        field_simp
        ring
      rw [hBeq]
      have hsq : (Real.sqrt C' * Real.exp 2 * C * A / ρ ^ 3) ^ 2 = C' * K ^ 2 / ρ ^ 2 := by
        rw [hK2, hQdef, hessCompactBallConst, ← hCdef, ← hE4]
        have hs2 : Real.sqrt C' ^ 2 = C' := Real.sq_sqrt hC'.le
        field_simp
        rw [hs2]
        ring
      rw [hsq, le_div_iff₀ (by positivity), mul_comm]
      exact hest
  refine ⟨fun _ => key, fun K hK p hp => ?_⟩
  have hsum := sum_dataBound_nonneg (S := S) (u := u) (τ := r ^ 2) hr _ hK
  have := mul_nonneg (thirdConstBCompact_nonneg n C₃) hsum
  linarith [key p hp]

end Proved

universe u uE

/-- **Child (order three).** In every dimension `n` there is `C ≥ 0` such that on every manifold
modelled on an `n`-dimensional inner product space, for every Ricci flow and every solution `u`
of the heat equation, `(t, x) ↦ |∇³u|²` is jointly smooth at the regular times and
`□ |∇³u|² ≤ -2 |∇⁴u|² + C (|Rm| |∇³u|² + |∇Rm| |∇²u| |∇³u|)`. -/
def ThirdOrderHeatStatement : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      Module.finrank ℝ E = n →
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
        [T2Space M] [SigmaCompactSpace M],
        ThirdJointSmoothOn 𝓘(ℝ, E) M ∧ ThirdEvolutionOn 𝓘(ℝ, E) M C

/-- **The interior Lemma 9.15(b) at order three**, from the two order-two children and the
order-three child. -/
theorem stdParabolicInteriorModelAt_three_of (hJ : HessianJointSmoothStatement.{u, uE})
    (hEv : HessianEvolutionStatement.{u, uE}) (h3 : ThirdOrderHeatStatement.{u, uE}) :
    StdParabolicInteriorModelAt.{u, uE} 3 := by
  intro n
  obtain ⟨C₃, hC₃, h3n⟩ := h3 n
  refine ⟨thirdConstBCompact n C₃, thirdConstBCompact_nonneg n C₃, ?_⟩
  intro E _ _ _ hn M _ _ _ _ _ D S hS Du u x t r A α h hreg hregu
  obtain ⟨hJ3, hEv3⟩ := h3n E hn M
  have h3' := conclB_order_three (hJ E M) (hEv E M) hJ3 hC₃ hEv3 hS h hreg hregu
  rwa [hn] at h3'

end Bamler.StdParabolic
