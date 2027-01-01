/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoRegularSliceConeDataAtAgeProof
import RicciFlow.Bamler.Structure.SplitRadialConeGradientCalculus
import DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.NormDiamond
import DifferentialGeometry.External.TauCeti.Geometry.Manifold.IntegralCurve.Maximal

/-! # Completeness of the gradient flows from the ball bound

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_limit_from_almost_cone`,
line 5838, with `k = n - 1`.

This file proves `GradientFlowCompleteOfBallBoundStatement n`
(`CodimTwoRegularSliceConeDataAtAgeProof.lean`) outright (`gradientFlowCompleteOfBallBound`).

Proof. By the metric compatibility of the Levi-Civita connection (`gradientPairingDeriv`),
`d|∇q|²(v) = 2∇²q(v, ∇q)`, and with `|∇q|² = 4q` and the Hessian identity,
`4 dq(∇y_j) = 2∇²q(∇y_j, ∇q) = 4⟨∇y_j, ∇q⟩ - 4 Σ_i δ_ij ⟨∇y_i, ∇q⟩ = 0`. So along an
integral curve of a field `W ∈ {∇q, ∇y_j}` the function `q` satisfies `(q ∘ γ)' = c (q ∘ γ)`
(`c = 4` or `0`), and the speed is `√(κ q ∘ γ)` (`κ = 4` or `1 / q(γ 0)`). From a point
`z₁ = γ(t₀)` the curve over a time `< τ` (`τ` independent of `z₁`) has length `< c₀ √q(z₁)`,
so it stays in the relatively compact ball of the hypothesis; by the escape lemma for the
maximal integral curve (`eventually_notMem_nhdsLT_maximalIntegralCurve`) its maximal interval
is unbounded on both sides.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry Bundle MeasureTheory
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal Topology
universe u
namespace RicciFlow.Bamler.Structure.GradientFlowBall

/-- Euclidean space `ℝ^n`. -/
local notation:max "𝔼" n:max => EuclideanSpace ℝ (Fin n)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A `C¹` curve with speed at most `C` on `[a, b]` joins points at distance `≤ C (b - a)`. -/
theorem riemannianEDistOf_le_of_speed_le {n : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (𝔼 n) N] [IsManifold (𝓡 n) ∞ N] (g : SmoothRiemannianMetric (𝓡 n) N)
    {γ : ℝ → N} {a b : ℝ} (hab : a ≤ b) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) 1 γ (Icc a b))
    {C : ℝ} (hC : ∀ t ∈ Icc a b,
      Real.sqrt (g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)) ≤ C) :
    riemannianEDistOf (I := 𝓡 n) g (γ a) (γ b) ≤ ENNReal.ofReal (C * (b - a)) := by
  let cg : ContinuousRiemannianMetric (𝔼 n) (fun x : N => TangentSpace (𝓡 n) x) :=
    g.toContinuousRiemannianMetric
  let _ : RiemannianBundle (fun x : N => TangentSpace (𝓡 n) x) := ⟨cg.toRiemannianMetric⟩
  have hpath : riemannianEDist (𝓡 n) (γ a) (γ b) ≤ pathELength (𝓡 n) γ a b :=
    riemannianEDist_le_pathELength hγ rfl rfl hab
  change riemannianEDist (𝓡 n) (γ a) (γ b) ≤ _
  refine hpath.trans ?_
  rw [pathELength_eq_lintegral_mfderiv_Icc]
  have hpoint : ∀ t ∈ Icc a b, ‖mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1‖ₑ ≤ ENNReal.ofReal C := by
    intro t ht
    rw [DifferentialGeometry.Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm
      (I := 𝓡 n) g]
    exact ENNReal.ofReal_le_ofReal (hC t ht)
  refine (setLIntegral_mono' measurableSet_Icc hpoint).trans_eq ?_
  rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul']
  · exact sub_nonneg.mpr hab

/-- **Escape from relatively compact balls.** Let `W` be a smooth field and `q` a smooth
function with `dq(W) = c q`, let `x` satisfy `q(x) > 0`, and suppose that `|W|² ≤ κ q` on the
level sets `{q = e^{cs} q(x)}` and that the `g`-ball of radius `c₀ √q(z)` about every
`z ∈ {q > 0}` has compact closure. Then the integral curve of `W` through `x` is defined on
all of `ℝ`. -/
theorem exists_isMIntegralCurve_of_ballBound {n : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (𝔼 n) N] [IsManifold (𝓡 n) ∞ N] [T2Space N]
    (g : SmoothRiemannianMetric (𝓡 n) N) {q : N → ℝ} (hqs : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ q)
    {W : (x : N) → TangentSpace (𝓡 n) x}
    (hW : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, W x⟩ : TangentBundle (𝓡 n) N))
    {c κ c₀ : ℝ} (hκ : 0 ≤ κ) (hc₀ : 0 < c₀) {x : N} (hx : 0 < q x)
    (hqW : ∀ z, mfderiv (𝓡 n) 𝓘(ℝ, ℝ) q z (W z) = c * q z)
    (hspeed : ∀ z, (∃ s : ℝ, q z = Real.exp (c * s) * q x) → g.inner z (W z) (W z) ≤ κ * q z)
    (hball : ∀ z, 0 < q z → IsCompact (closure {w | riemannianEDistOf (I := 𝓡 n) g z w <
      ENNReal.ofReal (c₀ * Real.sqrt (q z))})) :
    ∃ γ : ℝ → N, γ 0 = x ∧ IsMIntegralCurve γ W := by
  have hv1 : ContMDiff (𝓡 n) (𝓡 n).tangent 1
      fun x => (⟨x, W x⟩ : TangentBundle (𝓡 n) N) :=
    hW.of_le (WithTop.coe_le_coe.mpr le_top)
  set J := maximalIntegralCurveInterval W x with hJdef
  set γ := maximalIntegralCurve W x with hγdef
  have h0 : (0 : ℝ) ∈ J := zero_mem_maximalIntegralCurveInterval (hv1 x)
  have hγ : IsMIntegralCurveOn γ W J := isMIntegralCurveOn_maximalIntegralCurve hv1
  have hJo : IsOpen J := isOpen_maximalIntegralCurveInterval
  have hJc : IsPreconnected J := isPreconnected_maximalIntegralCurveInterval
  have hγ0 : γ 0 = x := maximalIntegralCurve_zero h0
  have hder : ∀ s ∈ J,
      HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 n) γ s ((1 : ℝ →L[ℝ] ℝ).smulRight (W (γ s))) :=
    fun s hs => (hγ.isMIntegralCurveAt (hJo.mem_nhds hs)).hasMFDerivAt
  have hqd : ∀ s ∈ J, HasDerivAt (fun τ => q (γ τ)) (c * q (γ s)) s := by
    intro s hs
    have h := SplitRadialCone.hasDerivAt_comp_of_smulRight (hder s hs)
      ((hqs (γ s)).mdifferentiableAt (by simp))
    rw [hqW] at h
    exact h
  have hqf : ∀ s ∈ J, q (γ s) = Real.exp (c * s) * q x := by
    intro s hs
    have h := eq_exp_mul_of_hasDerivAt hJo hJc h0 hqd s hs
    rw [hγ0] at h
    exact h
  have hqpos : ∀ s ∈ J, 0 < q (γ s) := fun s hs => by
    rw [hqf s hs]
    exact mul_pos (Real.exp_pos _) hx
  have hsmooth : ∀ s ∈ J, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) 1 γ s := fun s hs =>
    ((hγ.isMIntegralCurveAt (hJo.mem_nhds hs)).contMDiffAt_two (hv1 (γ s))).of_le
      (by norm_num)
  have hmf : ∀ s ∈ J, mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1 = W (γ s) := by
    intro s hs
    rw [(hder s hs).mfderiv]
    change (1 : ℝ) • W (γ s) = W (γ s)
    rw [one_smul]
  -- the uniform time
  set A : ℝ := Real.sqrt (κ * Real.exp |c|) with hA
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  set τ : ℝ := min 1 (c₀ / (A + 1)) with hτ
  have hτ0 : 0 < τ := lt_min one_pos (div_pos hc₀ (by linarith))
  have hτ1 : τ ≤ 1 := min_le_left _ _
  have hAτ : A * τ < c₀ := by
    have h1 : τ ≤ c₀ / (A + 1) := min_le_right _ _
    have h2 : A * τ ≤ A * (c₀ / (A + 1)) := mul_le_mul_of_nonneg_left h1 hA0
    have h3 : A * (c₀ / (A + 1)) < c₀ := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  -- a curve piece of duration `< τ` stays in the ball about any of its points
  have hstay : ∀ a b t₀, a ≤ b → b - a < τ → Icc a b ⊆ J → t₀ ∈ Icc a b →
      riemannianEDistOf (I := 𝓡 n) g (γ a) (γ b) <
        ENNReal.ofReal (c₀ * Real.sqrt (q (γ t₀))) := by
    intro a b t₀ hab hba hJab ht₀
    have hq₁ := hqpos t₀ (hJab ht₀)
    have hsq : 0 < Real.sqrt (q (γ t₀)) := Real.sqrt_pos.mpr hq₁
    have hC : ∀ σ ∈ Icc a b, Real.sqrt (g.inner (γ σ) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ σ 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ σ 1)) ≤ A * Real.sqrt (q (γ t₀)) := by
      intro σ hσ
      rw [hmf σ (hJab hσ)]
      have hrel : q (γ σ) = Real.exp (c * (σ - t₀)) * q (γ t₀) := by
        rw [hqf σ (hJab hσ), hqf t₀ (hJab ht₀), ← mul_assoc, ← Real.exp_add]
        ring_nf
      have hst : |σ - t₀| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [hσ.1, hσ.2, ht₀.1, ht₀.2]
      have hexp : Real.exp (c * (σ - t₀)) ≤ Real.exp |c| := by
        apply Real.exp_le_exp.mpr
        calc c * (σ - t₀) ≤ |c * (σ - t₀)| := le_abs_self _
          _ = |c| * |σ - t₀| := abs_mul _ _
          _ ≤ |c| * 1 := mul_le_mul_of_nonneg_left hst (abs_nonneg _)
          _ = |c| := mul_one _
      have h1 := hspeed (γ σ) ⟨σ, hqf σ (hJab hσ)⟩
      calc Real.sqrt (g.inner (γ σ) (W (γ σ)) (W (γ σ)))
          ≤ Real.sqrt (κ * q (γ σ)) := Real.sqrt_le_sqrt h1
        _ ≤ Real.sqrt ((κ * Real.exp |c|) * q (γ t₀)) := by
          apply Real.sqrt_le_sqrt
          rw [hrel, mul_assoc]
          apply mul_le_mul_of_nonneg_left _ hκ
          exact mul_le_mul_of_nonneg_right hexp hq₁.le
        _ = A * Real.sqrt (q (γ t₀)) := by
          rw [Real.sqrt_mul (mul_nonneg hκ (Real.exp_pos _).le)]
    have hcont : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) 1 γ (Icc a b) := fun σ hσ =>
      (hsmooth σ (hJab hσ)).contMDiffWithinAt
    refine (riemannianEDistOf_le_of_speed_le g hab hcont hC).trans_lt ?_
    rw [ENNReal.ofReal_lt_ofReal_iff (mul_pos hc₀ hsq)]
    have : A * (b - a) < c₀ := by
      calc A * (b - a) ≤ A * τ := mul_le_mul_of_nonneg_left hba.le hA0
        _ < c₀ := hAτ
    nlinarith
  have hup : ¬ BddAbove J := by
    intro hbdd
    have hlub := isLUB_csSup ⟨0, h0⟩ hbdd
    obtain ⟨a, ha, hb0, hsub⟩ := exists_Ioo_subset_maximalIntegralCurveInterval_of_isLUB h0 hlub
    set S := sSup J
    set t₀ := max ((a + S) / 2) (S - τ / 2)
    have ht₀a : a < t₀ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have ht₀S : t₀ < S := max_lt (by linarith) (by linarith)
    have ht₀S' : S - τ / 2 ≤ t₀ := le_max_right _ _
    have ht₀J : t₀ ∈ J := hsub ⟨ht₀a, ht₀S⟩
    have hev1 : ∀ᶠ s in 𝓝[<] S, s ∈ Ioo t₀ S := Ioo_mem_nhdsLT ht₀S
    have hev2 := eventually_notMem_nhdsLT_maximalIntegralCurve hv1 h0 hlub
      (hball (γ t₀) (hqpos t₀ ht₀J))
    obtain ⟨s, hs1, hs2⟩ := (hev1.and hev2).exists
    apply hs2
    apply subset_closure
    have hJs : Icc t₀ s ⊆ J := fun σ hσ =>
      hsub ⟨lt_of_lt_of_le ht₀a hσ.1, lt_of_le_of_lt hσ.2 hs1.2⟩
    exact hstay t₀ s t₀ hs1.1.le (by linarith [hs1.2]) hJs ⟨le_rfl, hs1.1.le⟩
  have hlow : ¬ BddBelow J := by
    intro hbdd
    have hglb := isGLB_csInf ⟨0, h0⟩ hbdd
    obtain ⟨b, hb, ha0, hsub⟩ := exists_Ioo_subset_maximalIntegralCurveInterval_of_isGLB h0 hglb
    set S := sInf J
    set t₀ := min ((b + S) / 2) (S + τ / 2)
    have ht₀b : t₀ < b := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have ht₀S : S < t₀ := lt_min (by linarith) (by linarith)
    have ht₀S' : t₀ ≤ S + τ / 2 := min_le_right _ _
    have ht₀J : t₀ ∈ J := hsub ⟨ht₀S, ht₀b⟩
    have hev1 : ∀ᶠ s in 𝓝[>] S, s ∈ Ioo S t₀ := Ioo_mem_nhdsGT ht₀S
    have hev2 := eventually_notMem_nhdsGT_maximalIntegralCurve hv1 h0 hglb
      (hball (γ t₀) (hqpos t₀ ht₀J))
    obtain ⟨s, hs1, hs2⟩ := (hev1.and hev2).exists
    apply hs2
    apply subset_closure
    have hJs : Icc s t₀ ⊆ J := fun σ hσ =>
      hsub ⟨lt_of_lt_of_le hs1.1 hσ.1, lt_of_le_of_lt hσ.2 ht₀b⟩
    change riemannianEDistOf (I := 𝓡 n) g (γ t₀) (γ s) < _
    rw [DifferentialGeometry.riemannianEDistOf_comm]
    exact hstay s t₀ t₀ hs1.2.le (by linarith [hs1.1]) hJs ⟨hs1.2.le, le_rfl⟩
  have hJu : J = univ :=
    maximalIntegralCurveInterval_eq_univ_of_not_bddAbove_not_bddBelow h0 hup hlow
  have hJs : ∀ s, s ∈ J := fun s => by rw [hJu]; exact mem_univ s
  exact ⟨γ, hγ0, fun s => hder s (hJs s)⟩

end RicciFlow.Bamler.Structure.GradientFlowBall

namespace RicciFlow.Bamler.Structure

open GradientFlowBall SplitRadialCone DifferentialGeometry.Tensor0SBundle

/-- **`GradientFlowCompleteOfBallBoundStatement n`** (line 5838): the integral curves of
`∇q∞` and of each `∇y∞_j` through points of `{q∞ > 0}` are complete. -/
theorem gradientFlowCompleteOfBallBound (n : ℕ) :
    GradientFlowCompleteOfBallBoundStatement.{u} n := by
  intro N _ _ _ _ _ g yinf q hys hqs hON hHy hGq hHq hball0 z hz
  obtain ⟨c₀, hc₀, hball⟩ := hball0
  have hd : ∀ (f : N → ℝ) (w : N) (v : TangentSpace (𝓡 n) w),
      mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f w v = g.inner w (gradientFun g f w) v :=
    fun f w v => (inner_gradientFun g f w v).symm
  -- `dq(∇y_j) = 0`, from `d|∇q|² = 2∇²q(·, ∇q)` and `|∇q|² = 4q`
  have hqy : ∀ j w, mfderiv (𝓡 n) 𝓘(ℝ, ℝ) q w (gradientFun g (yinf j) w) = 0 := by
    intro j w
    have hP := (gradientPairingDeriv n N g q q hqs hqs w).2 (gradientFun g (yinf j) w)
    have hfun : (fun w' => g.inner w' (gradientFun g q w') (gradientFun g q w')) =
        (4 : ℝ) • q := funext fun w' => by
      rw [hGq w']
      rfl
    have hm : mfderiv (𝓡 n) 𝓘(ℝ, ℝ) ((4 : ℝ) • q) w =
        (4 : ℝ) • mfderiv (𝓡 n) 𝓘(ℝ, ℝ) q w :=
      (((hqs w).mdifferentiableAt (by simp)).hasMFDerivAt.const_smul (4 : ℝ)).mfderiv
    rw [hfun, hm] at hP
    have hH : hessTensorAt g q w (vec2 (gradientFun g (yinf j) w) (gradientFun g q w)) = 0 := by
      rw [hHq]
      have hs : ∑ i, g.inner w (gradientFun g (yinf i) w) (gradientFun g (yinf j) w) *
          g.inner w (gradientFun g (yinf i) w) (gradientFun g q w) =
          g.inner w (gradientFun g (yinf j) w) (gradientFun g q w) := by
        simp only [hON, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
          ite_true]
      rw [hs]
      ring
    rw [hH, add_zero] at hP
    have h4 : (4 : ℝ) • mfderiv (𝓡 n) 𝓘(ℝ, ℝ) q w (gradientFun g (yinf j) w) = 0 := hP
    exact (smul_eq_zero.mp h4).resolve_left (by norm_num)
  refine ⟨?_, fun j => ?_⟩
  · exact exists_isMIntegralCurve_of_ballBound g hqs (gradientFun_smooth g hqs) (c := 4)
      (κ := 4) (by norm_num) hc₀ hz (fun w => by rw [hd, hGq]) (fun w _ => (hGq w).le) hball
  · refine exists_isMIntegralCurve_of_ballBound g hqs (gradientFun_smooth g (hys j)) (c := 0)
      (κ := (q z)⁻¹) (inv_nonneg.mpr hz.le) hc₀ hz (fun w => by rw [hqy, zero_mul]; rfl) ?_ hball
    rintro w ⟨s, hs⟩
    rw [hON, hs, zero_mul, Real.exp_zero, one_mul, inv_mul_cancel₀ hz.ne']
    simp

/-- **The regular slice cone data at one age over the Claim alone**: the gradient-flow child of
`codimTwoRegularSliceConeDataAtAge_of_children` is discharged by
`gradientFlowCompleteOfBallBound`. -/
theorem codimTwoRegularSliceConeDataAtAge_of_tdrrm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
    (hA : CodimTwoRegularSliceTdrrmAtAgeStatementGen.{u} E n) :
    CodimTwoRegularSliceConeDataAtAgeStatementGen.{u} E n :=
  codimTwoRegularSliceConeDataAtAge_of_children hA (gradientFlowCompleteOfBallBound n)

end RicciFlow.Bamler.Structure
