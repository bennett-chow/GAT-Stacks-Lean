/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitFlatTranslationSliceGenSplit
import RicciFlow.Bamler.Structure.ParallelGradientTranslationProof
import RicciFlow.Bamler.Structure.ParallelLevelTubeFiberProof

/-! # Children (α2b-Gen) and (αL-Gen): translations and the Lipschitz bound with `k` gradients

Proofs of the frozen `ParallelGradientTranslationStatementGen` and
`OrthonormalGradientLipschitzStatementGen` (`CentredLimitFlatTranslationSliceGenSplit.lean`),
generic Riemannian geometry (Bamler III, arXiv:2009.03243v2, line 7131, the splitting
`ℛ' × ℝ^{n-2}`).

* (α2b-Gen) `parallelGradientTranslationGen`: the proof of the `k = 2` case
  `parallelGradientTranslation` (`ParallelGradientTranslationProof.lean`) with `Fin 2 ↦ Fin k`.
  The parallel gradients commute (torsion free), `commutingFlowAction` (Lee Thm 9.42, any finite
  index type) gives the action, `ȳ` moves at unit rate along it, the time-`v` maps are
  isometries (`radial_isometry`) and the curve `t ↦ Φ(x, t v)` has speed `|v|`.
* (αL-Gen) `orthonormalGradientLipschitzGen`: for `δ = ȳ(x') - ȳ(x)` put `h = ∑ₐ δₐ yₐ`; then
  `h(x') - h(x) = |δ|²` and `|dh(v)| ≤ |δ| |v|_g` (Cauchy–Schwarz, orthonormality), so the mean
  value bound along a `C¹` path (`ParallelLevelTube.ofReal_abs_sub_le_mul_pathELength'`) gives
  `|δ|² ≤ |δ| L(γ)`; take the infimum over paths. This is `ParallelLevelTube.ofReal_normF_le`
  with a general base point.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry Bundle
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator (gradientFun inner_gradientFun gradientFun_contMDiffAt)
open scoped Manifold ContDiff ENNReal Topology

namespace RicciFlow.Bamler.Structure

universe u

/-- **Child (α2b-Gen), proved**: complete parallel orthonormal gradients `∇y₁, …, ∇yₖ`
generate the `ℝᵏ`-translations. -/
theorem parallelGradientTranslationGen : ParallelGradientTranslationStatementGen.{u} := by
  intro d k _ M _ _ _ _ g yS hyS horth hpar hcomp
  set X : Fin k → (x : M) → TangentSpace (𝓡 d) x := fun a x => gradientFun g (yS a) x with hX
  have hXs : ∀ a, ContMDiff (𝓡 d) (𝓡 d).tangent ∞
      (fun x => (⟨x, X a x⟩ : TangentBundle (𝓡 d) M)) :=
    fun a x => gradientFun_contMDiffAt g ((hyS a).contMDiffAt)
  have hLC : ∀ a (y : M) (v : TangentSpace (𝓡 d) y),
      (LeviCivita (I := 𝓡 d) g) (X a) y v = 0 :=
    fun a y v => ParallelRadialGen.leviCivita_gradient_eq_zero g (hyS a) (hpar a y) v
  have hbr : ∀ a b (x : M), VectorField.mlieBracket (𝓡 d) (X a) (X b) x = 0 := by
    intro a b x
    have hA : MDiffAt (T% (X a)) x := ((hXs a) x).mdifferentiableAt (by simp)
    have hB : MDiffAt (T% (X b)) x := ((hXs b) x).mdifferentiableAt (by simp)
    rw [← (CovariantDerivative.torsion_eq_zero_iff (LeviCivita (I := 𝓡 d) g)).mp
      (LeviCivita_torsion_eq_zero (I := 𝓡 d) g) hA hB, hLC, hLC, sub_zero]
  obtain ⟨Φ₀, h0, -, hadd, hsm, hderiv⟩ :=
    RicciFlow.Analysis.Manifold.FlowPreservesFieldProof.commutingFlowAction
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) (𝓡 d) M (Fin k) X univ isOpen_univ
      hXs (fun a b x _ => hbr a b x)
      (fun a x _ => by
        obtain ⟨γ, hγ0, hγ⟩ := hcomp a x
        exact ⟨γ, hγ0, hγ, fun _ => trivial⟩)
  set e : EuclideanSpace ℝ (Fin k) ≃L[ℝ] (Fin k → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ) with he
  have hea : ∀ (v : EuclideanSpace ℝ (Fin k)) a, e v a = v a := fun _ _ => rfl
  have hΦ₀s : ContMDiff ((𝓡 d).prod 𝓘(ℝ, Fin k → ℝ)) (𝓡 d) ∞
      (fun p : M × (Fin k → ℝ) => Φ₀ p.1 p.2) := by
    rw [← contMDiffOn_univ, ← univ_prod_univ]
    exact hsm
  have hΦs : ContMDiff ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k))) (𝓡 d) ∞
      (fun p : M × EuclideanSpace ℝ (Fin k) => Φ₀ p.1 (e p.2)) :=
    hΦ₀s.comp (contMDiff_fst.prodMk (e.contDiff.contMDiff.comp contMDiff_snd))
  have hslice : ∀ w : Fin k → ℝ, ContMDiff (𝓡 d) (𝓡 d) ∞ fun q => Φ₀ q w :=
    fun w => hΦ₀s.comp (contMDiff_id.prodMk (contMDiff_const (c := w)))
  -- the coordinates along the gradients
  have hinS : ∀ (p : M) b (c : EuclideanSpace ℝ (Fin k)),
      g.inner p (X b p) (∑ a, c a • X a p) = c b := by
    intro p b c
    simp only [map_sum, map_smul, smul_eq_mul, hX, horth, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hdy : ∀ a (p : M) (w : TangentSpace (𝓡 d) p),
      mfderiv (𝓡 d) 𝓘(ℝ, ℝ) (yS a) p w = g.inner p (X a p) w :=
    fun a p w => (inner_gradientFun g (yS a) p w).symm
  have hnormS : ∀ (p : M) (c : EuclideanSpace ℝ (Fin k)),
      g.inner p (∑ a, c a • X a p) (∑ a, c a • X a p) = ‖c‖ ^ 2 := by
    intro p c
    have hlin : ∀ w : TangentSpace (𝓡 d) p,
        g.inner p w (∑ a, c a • X a p) = ∑ a, c a * g.inner p w (X a p) := fun w => by
      simp only [map_sum, map_smul, smul_eq_mul]
    rw [hlin, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [g.symm, hinS, Real.norm_eq_abs, sq_abs, sq]
  -- the radial curves `τ ↦ Φ(x, τ v)`
  have hrad : ∀ (x : M) (v : EuclideanSpace ℝ (Fin k)) (τ : ℝ),
      HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) (fun τ : ℝ => Φ₀ x (e (τ • v))) τ
        ((1 : ℝ →L[ℝ] ℝ).smulRight (∑ a, v a • X a (Φ₀ x (e (τ • v))))) := by
    intro x v τ
    have hc : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin k → ℝ) (fun τ : ℝ => e (τ • v)) τ
        ((1 : ℝ →L[ℝ] ℝ).smulRight (e v)) := by
      refine hasMFDerivAt_iff_hasFDerivAt.2 ((e.hasFDerivAt.comp τ
        ((hasDerivAt_id' τ).smul_const v).hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext_ring ?_))
      simp only [one_smul, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearEquiv.coe_coe]
      exact (one_smul ℝ (e v)).symm
    have hΦx : MDifferentiableAt 𝓘(ℝ, Fin k → ℝ) (𝓡 d) (Φ₀ x) (e (τ • v)) :=
      ((hΦ₀s.comp (contMDiff_const.prodMk contMDiff_id)) (e (τ • v))).mdifferentiableAt
        (by simp)
    refine (hΦx.hasMFDerivAt.comp τ hc).congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
    change mfderiv 𝓘(ℝ, Fin k → ℝ) (𝓡 d) (Φ₀ x) (e (τ • v)) ((1 : ℝ) • e v) =
      (1 : ℝ) • ∑ a, v a • X a (Φ₀ x (e (τ • v)))
    rw [one_smul, one_smul, hderiv x (mem_univ x)]
    exact Finset.sum_congr rfl fun i _ => by rw [hea]
  -- `ȳ(Φ(x, v)) = ȳ(x) + v`
  have hshift : ∀ x (v : EuclideanSpace ℝ (Fin k)) a, yS a (Φ₀ x (e v)) = yS a x + v a := by
    intro x v a
    have hf : ∀ t, HasDerivAt (fun t : ℝ => yS a (Φ₀ x (e (t • v)))) (v a) t := by
      intro t
      have hya := (((hyS a) (Φ₀ x (e (t • v)))).mdifferentiableAt (by simp)).hasMFDerivAt
      have h := hya.comp t (hrad x v t)
      refine (hasMFDerivAt_iff_hasFDerivAt.1 h).congr_fderiv (ContinuousLinearMap.ext_ring ?_)
      change mfderiv (𝓡 d) 𝓘(ℝ, ℝ) (yS a) (Φ₀ x (e (t • v)))
        ((1 : ℝ) • ∑ b, v b • X b (Φ₀ x (e (t • v)))) = (1 : ℝ) • v a
      rw [one_smul, one_smul, hdy, hinS]
    have hk : ∀ t, HasDerivAt (fun t : ℝ => yS a (Φ₀ x (e (t • v))) - t * v a) 0 t := by
      intro t
      have h := (hf t).sub ((hasDerivAt_id' t).mul_const (v a))
      rwa [one_mul, sub_self] at h
    have h10 := is_const_of_deriv_eq_zero (fun t => (hk t).differentiableAt)
      (fun t => (hk t).deriv) 1 0
    simp only [one_smul, zero_smul, map_zero, h0 x (mem_univ x), one_mul, zero_mul,
      sub_zero] at h10
    linarith
  refine ⟨fun p => Φ₀ p.1 (e p.2), hΦs.continuous, fun x => ?_, fun x v w => ?_,
    fun x v => ?_, fun x x' v => ?_, fun x v => ?_⟩
  · change Φ₀ x (e 0) = x
    rw [map_zero]
    exact h0 x (mem_univ x)
  · change Φ₀ (Φ₀ x (e v)) (e w) = Φ₀ x (e (v + w))
    rw [hadd x (mem_univ x), map_add]
  · change windowVecGen yS (Φ₀ x (e v)) = windowVecGen yS x + v
    ext a
    simp [windowVecGen, hshift]
  · -- `Φ(·, v)` is an isometric diffeomorphism
    let ψ : M ≃ₘ⟮𝓡 d, 𝓡 d⟯ M :=
      { toFun := fun q => Φ₀ q (e v)
        invFun := fun q => Φ₀ q (e (-v))
        left_inv := fun q => by
          change Φ₀ (Φ₀ q (e v)) (e (-v)) = q
          rw [hadd q (mem_univ q), ← map_add, add_neg_cancel, map_zero, h0 q (mem_univ q)]
        right_inv := fun q => by
          change Φ₀ (Φ₀ q (e (-v))) (e v) = q
          rw [hadd q (mem_univ q), ← map_add, neg_add_cancel, map_zero, h0 q (mem_univ q)]
        contMDiff_toFun := hslice (e v)
        contMDiff_invFun := hslice (e (-v)) }
    have hiso : ∀ (p : M) (w₁ w₂ : TangentSpace (𝓡 d) p),
        g.inner (Φ₀ p (e v)) (mfderiv (𝓡 d) (𝓡 d) (fun q => Φ₀ q (e v)) p w₁)
          (mfderiv (𝓡 d) (𝓡 d) (fun q => Φ₀ q (e v)) p w₂) = g.inner p w₁ w₂ :=
      fun p w₁ w₂ => ParallelRadialGen.radial_isometry g X (fun a => (hXs a).of_le (by simp))
        hLC isOpen_univ (ε := ‖v‖ + 1) (by positivity) (fun q s => Φ₀ q (e s))
        hΦs.contMDiffOn (fun q _ => by
          rw [map_zero]
          exact h0 q (mem_univ q))
        (fun q _ s _ τ _ => hrad q s τ) (mem_univ p) (mem_ball_zero_iff.2 (lt_add_one _))
        w₁ w₂
    have hpull : Diffeomorph.pullbackMetricCross g ψ = g := by
      refine SmoothRiemannianMetric.ext_inner fun p w₁ w₂ => ?_
      rw [Diffeomorph.pullbackMetricCross_inner]
      exact hiso p w₁ w₂
    calc riemannianEDistOf g (Φ₀ x (e v)) (Φ₀ x' (e v)) = riemannianEDistOf g (ψ x) (ψ x') :=
          rfl
      _ = riemannianEDistOf (Diffeomorph.pullbackMetricCross g ψ) x x' :=
          (DifferentialGeometry.riemannianEDistOf_pullbackMetricCross g ψ x x').symm
      _ = riemannianEDistOf g x x' := by rw [hpull]
  · -- `d(x, Φ(x, v)) ≤ |v|` along the curve `t ↦ Φ(x, t v)` of speed `|v|`
    have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 d) ∞ (fun t : ℝ => Φ₀ x (e (t • v))) :=
      hΦs.comp (contMDiff_const.prodMk (contDiff_id.smul (contDiff_const (c := v))).contMDiff)
    have hspeed : ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 d) (fun t : ℝ => Φ₀ x (e (t • v))) t 1 =
        ∑ a, v a • X a (Φ₀ x (e (t • v))) := by
      intro t
      rw [(hrad x v t).mfderiv]
      exact one_smul ℝ _
    have hle := GradientFlowBall.riemannianEDistOf_le_of_speed_le g zero_le_one
      (hγ.contMDiffOn.of_le (by simp)) (C := ‖v‖) (fun t _ => by
        beta_reduce
        rw [hspeed, hnormS, Real.sqrt_sq (norm_nonneg v)])
    simpa [h0 x (mem_univ x)] using hle

/-- **Child (αL-Gen), proved**: orthonormal gradients make `ȳ = (y₁, …, yₖ)` `1`-Lipschitz for
the Riemannian distance. -/
theorem orthonormalGradientLipschitzGen : OrthonormalGradientLipschitzStatementGen.{u} := by
  intro d k _ M _ _ _ _ g yS hyS horth x x'
  set δ : Fin k → ℝ := fun a => yS a x' - yS a x with hδ
  set N : ℝ := Real.sqrt (∑ a, δ a ^ 2) with hN
  have hedist : edist (windowVecGen yS x) (windowVecGen yS x') = ENNReal.ofReal N := by
    rw [edist_comm, edist_dist, dist_eq_norm]
    congr 1
    simp [EuclideanSpace.norm_eq, windowVecGen, δ, N]
  rw [hedist]
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  rcases hN0.eq_or_lt with hNz | hNpos
  · rw [← hNz, ENNReal.ofReal_zero]
    exact zero_le
  refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
  obtain ⟨c, hc0, hc1, hc, hlen⟩ := exists_lt_of_edistOf_lt g hr
  let h : M → ℝ := ∑ a, δ a • yS a
  have hh : ∀ y, h y = ∑ a, δ a * yS a y := fun y => by
    simp only [h, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hfa : ∀ a y, HasMFDerivAt (𝓡 d) 𝓘(ℝ, ℝ) (yS a) y (mvfderiv (𝓡 d) (yS a) y) :=
    fun a y => (((hyS a) y).mdifferentiableAt (by simp)).hasMFDerivAt
  have hhd : ∀ y, HasMFDerivAt (𝓡 d) 𝓘(ℝ, ℝ) h y
      (∑ a, δ a • mvfderiv (𝓡 d) (yS a) y) := fun y =>
    HasMFDerivAt.sum fun a _ => (hfa a y).const_smul (δ a)
  have hval : ∀ y (v : TangentSpace (𝓡 d) y), mfderiv (𝓡 d) 𝓘(ℝ, ℝ) h y v =
      g.inner y (ParallelLevelTube.gradComb g yS δ y) v := by
    intro y v
    have e1 : mfderiv (𝓡 d) 𝓘(ℝ, ℝ) h y v =
        (∑ a, δ a • mvfderiv (𝓡 d) (yS a) y : TangentSpace (𝓡 d) y →L[ℝ] ℝ) v :=
      congrArg (fun L => L v) (hhd y).mfderiv
    rw [e1, ParallelLevelTube.inner_gradComb_left, _root_.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [_root_.smul_apply, inner_gradientFun]
    rfl
  have hbound : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v : TangentSpace (𝓡 d) (c t),
      |mvfderiv (𝓡 d) h (c t) v| ≤ N * Real.sqrt (g.inner (c t) v v) := by
    intro t _ v
    have e : mvfderiv (𝓡 d) h (c t) v =
        g.inner (c t) (ParallelLevelTube.gradComb g yS δ (c t)) v := hval (c t) v
    rw [e]
    refine (DifferentialGeometry.Geometry.Riemannian.abs_inner_le_sqrt_mul_sqrt g (c t) _
      v).trans_eq ?_
    rw [ParallelLevelTube.inner_gradComb_self horth]
  have hmain := ParallelLevelTube.ofReal_abs_sub_le_mul_pathELength' g hc
    (fun t _ => (hhd (c t)).mdifferentiableAt) hNpos hbound
  have hmain' : ENNReal.ofReal |h (c 1) - h (c 0)| ≤
      ENNReal.ofReal N * metricPathELength (I := 𝓡 d) g c 0 1 := hmain
  have hval1 : h (c 1) - h (c 0) = N * N := by
    rw [hc1, hc0, hh, hh, ← Finset.sum_sub_distrib, ← sq, hN,
      Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg (δ a))]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [δ]
    ring
  rw [hval1, abs_of_nonneg (mul_nonneg hN0 hN0), ENNReal.ofReal_mul hN0] at hmain'
  have hne : ENNReal.ofReal N ≠ 0 := (ENNReal.ofReal_pos.mpr hNpos).ne'
  exact ((ENNReal.mul_le_mul_iff_right hne ENNReal.ofReal_ne_top).mp hmain').trans hlen.le

end RicciFlow.Bamler.Structure
