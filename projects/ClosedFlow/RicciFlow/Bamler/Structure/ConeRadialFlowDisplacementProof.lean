/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeRadialHalfDilationSplit
import DifferentialGeometry.Topology.Manifold.IntegralCurve.ScalarRate
import DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.NormDiamond
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity

/-! # Box 2.18, (HD-1): displacement of a flow line of the homothety field

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 2.18, behind l.770 (route J457/J468).

`ConeRadialFlowDisplacementStatement` ((HD-1), `ConeRadialHalfDilationSplit.lean`, frozen) is
PROVED here (`coneRadialFlowDisplacement`, J477): it is closed
(`coneRadialFlowDisplacement_of_children`) over the generic `IntegralCurveIccContMDiffStatement`
(an integral curve on `[a, b]` of a `C¹` vector field is `C¹` on `[a, b]`, one-sided at the
endpoints), which is proved too (`integralCurveIccContMDiff`).

*Proof.* Write `F = f - c = |∇f|² ≥ 0` and `W = -2∇f`. Along `γ`, `(F ∘ γ)' = dF(W) = -2F ∘ γ`
(`hasDerivWithinAt_scalar_comp_integralCurve`), so `e^{2t} F(γ t)` has zero derivative on
`[0, log 2]` and `F(γ t) = e^{-2t} F(γ 0)`. On `(0, log 2)` the velocity is `W(γ t)`, of speed
`2√F(γ t) = 2e^{-t}√F(γ 0)`, so `d_g(γ 0, γ (log 2)) ≤ ∫₀^{log 2} 2e^{-t}√F(γ 0) dt = √F(γ 0)`
(`riemannianEDist_le_pathELength`, which needs `γ` to be `C¹` on the closed interval: the child).
-/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Topology DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

/-- **Child: integral curves of a `C¹` field are `C¹` on closed intervals.** On an
`n`-manifold, an integral curve `γ` on `[a, b]` of a vector field `v` whose section
`x ↦ (x, v x)` is `C¹` is `C¹` on `[a, b]` (one-sided derivatives at the endpoints).
*Why true:* in the chart at `γ t`, `extChartAt ∘ γ` has derivative within `[a, b]` equal to
the chart expression `τ ↦ tangentCoordChange (γ τ) (γ t) (γ τ) (v (γ τ))` of `v` along `γ`
(`IsMIntegralCurveOn.hasDerivWithinAt`), which is continuous within `[a, b]` near `t` (the
trivialization of `TM` at `γ t` is continuous on its source, `γ` is continuous on `[a, b]`);
`contDiffWithinAt_succ_iff_hasDerivWithinAt` then gives `C¹` within `[a, b]` at `t`.
*Size:* 60–100 lines. -/
def IntegralCurveIccContMDiffStatement : Prop :=
  ∀ {n : ℕ} (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] (v : (x : M) → TangentSpace (𝓡 n) x),
    ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) 1
      (fun x => (⟨x, v x⟩ : TangentBundle (𝓡 n) M)) →
    ∀ (γ : ℝ → M) (a b : ℝ), IsMIntegralCurveOn (I := 𝓡 n) γ v (Icc a b) →
      ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) 1 γ (Icc a b)

/-- **The child holds.** In the chart at `γ t`, `extChartAt ∘ γ` has derivative within `[a, b]`
the chart expression of `v` along `γ`, which is continuous (the trivialization of `TM` at `γ t` is
continuous on its source), so `extChartAt ∘ γ` is `C¹` within `[a, b]` at `t`. -/
theorem integralCurveIccContMDiff : IntegralCurveIccContMDiffStatement := by
  intro n M _ _ _ v hv γ a b hγ t ht
  have hcont : ContinuousWithinAt γ (Icc a b) t := hγ.continuousWithinAt ht
  have hsrc : γ ⁻¹' (extChartAt (𝓡 n) (γ t)).source ∈ 𝓝[Icc a b] t :=
    hcont.preimage_mem_nhdsWithin (extChartAt_source_mem_nhds (I := 𝓡 n) (γ t))
  rw [contMDiffWithinAt_iff_target_of_mem_source (mem_chart_source _ (γ t))]
  refine ⟨hcont, ?_⟩
  rw [contMDiffWithinAt_iff_contDiffWithinAt, ← contDiffWithinAt_inter' hsrc]
  set u := Icc a b ∩ γ ⁻¹' (extChartAt (𝓡 n) (γ t)).source with hu
  have htu : t ∈ u := ⟨ht, mem_extChartAt_source (I := 𝓡 n) (γ t)⟩
  let f' : ℝ → EuclideanSpace ℝ (Fin n) := fun τ =>
    tangentCoordChange (𝓡 n) (γ τ) (γ t) (γ τ) (v (γ τ))
  have hD : ∀ τ ∈ u, HasFDerivWithinAt (extChartAt (𝓡 n) (γ t) ∘ γ)
      ((1 : ℝ →L[ℝ] ℝ).smulRight (f' τ)) u τ := fun τ hτ =>
    ((hγ.hasDerivWithinAt (t₀ := t) hτ.1 hτ.2).mono inter_subset_left).hasFDerivWithinAt
  -- the chart expression of `v` along `γ` is continuous
  have hf' : ContinuousOn f' u := by
    have hσ : ContinuousOn (fun τ => (⟨γ τ, v (γ τ)⟩ : TangentBundle (𝓡 n) M)) u :=
      hv.continuous.comp_continuousOn (hγ.continuousOn.mono inter_subset_left)
    have he := (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n))
      (γ t)).continuousOn
    have hmaps : MapsTo (fun τ => (⟨γ τ, v (γ τ)⟩ : TangentBundle (𝓡 n) M)) u
        (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) (γ t)).source := by
      intro τ hτ
      have h2 : γ τ ∈ (extChartAt (𝓡 n) (γ t)).source := hτ.2
      rw [extChartAt_source] at h2
      exact h2
    exact continuous_snd.comp_continuousOn (he.comp hσ hmaps)
  have hf'' : ContinuousOn (fun τ => (1 : ℝ →L[ℝ] ℝ).smulRight (f' τ)) u := by
    refine ((ContinuousLinearMap.smulRightL ℝ ℝ (EuclideanSpace ℝ (Fin n))
      1).continuous.comp_continuousOn hf').congr fun τ _ => ?_
    ext
    simp
  rw [← zero_add (1 : ℕ∞ω)]
  refine (contDiffWithinAt_succ_iff_hasFDerivWithinAt (by simp)).mpr
    ⟨u, ?_, by simp, fun τ => (1 : ℝ →L[ℝ] ℝ).smulRight (f' τ), hD, ?_⟩
  · rw [insert_eq_of_mem htu]
    exact self_mem_nhdsWithin
  · exact (contDiffOn_zero.mpr hf'') t htu

open Bundle in
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
/-- A `C¹` curve on `[a, b]` whose speed on `(a, b)` is at most a continuous `speed ≥ 0` has
`d_g(γ a, γ b) ≤ ∫_a^b speed`. -/
theorem riemannianEDistOf_le_intervalIntegral_speed_Ioo {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b))
    {speed : ℝ → ℝ} (hspeed : ContinuousOn speed (Icc a b))
    (hspeed_nonneg : ∀ t ∈ Icc a b, 0 ≤ speed t)
    (hvel : ∀ t ∈ Ioo a b,
      Real.sqrt (g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1)
        (mfderiv 𝓘(ℝ, ℝ) I γ t 1)) ≤ speed t) :
    riemannianEDistOf (I := I) g (γ a) (γ b) ≤ ENNReal.ofReal (∫ t in a..b, speed t) := by
  let cg : Bundle.ContinuousRiemannianMetric E (fun x : M => TangentSpace I x) :=
    g.toContinuousRiemannianMetric
  let : Bundle.RiemannianBundle (fun x : M => TangentSpace I x) := ⟨cg.toRiemannianMetric⟩
  have hpath : Manifold.riemannianEDist I (γ a) (γ b) ≤ Manifold.pathELength I γ a b :=
    Manifold.riemannianEDist_le_pathELength hγ rfl rfl hab
  change Manifold.riemannianEDist I (γ a) (γ b) ≤ _
  refine hpath.trans ?_
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
  have hpoint : ∀ t ∈ Ioo a b,
      ‖mfderiv 𝓘(ℝ, ℝ) I γ t 1‖ₑ ≤ ENNReal.ofReal (speed t) := by
    intro t ht
    rw [DifferentialGeometry.Geometry.Riemannian.tensor0SBundle_enorm_eq_riemannianBundle_enorm
      (I := I) g]
    exact ENNReal.ofReal_le_ofReal (hvel t ht)
  refine (setLIntegral_mono' measurableSet_Ioo hpoint).trans_eq ?_
  have hint : IntegrableOn speed (Ioo a b) :=
    hspeed.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioo a b)] speed :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun t ht =>
      hspeed_nonneg t (Ioo_subset_Icc_self ht)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg,
    intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

/-- **(HD-1) over its child.** A flow line of `W = -2∇f` on `[0, log 2]`, where
`|∇f|² = f - c`, moves its start point by at most `√(f(γ 0) - c)` in `d_g`. -/
theorem coneRadialFlowDisplacement_of_children (hC1 : IntegralCurveIccContMDiffStatement) :
    ConeRadialFlowDisplacementStatement := by
  intro n M _ _ _ _ g f c hE γ hγ
  set L := Real.log 2 with hL
  have hLpos : 0 < L := Real.log_pos one_lt_two
  have hF0 : ∀ x, 0 ≤ f x - c := fun x => by
    rw [← hE x]
    rcases eq_or_ne (gradientFun (I := 𝓡 n) g f x) 0 with hv | hv
    · rw [hv]
      simp
    · exact (g.pos x _ hv).le
  -- the rate `dF(W) = -2F`
  have hrate : ∀ x : M,
      mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x (coneRadialHomothetyField g f x) = -2 * (f x - c) := by
    intro x
    have h1 : mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x (coneRadialHomothetyField g f x) =
        g.inner x (gradientFun (I := 𝓡 n) g f x) (coneRadialHomothetyField g f x) :=
      (inner_gradientFun (I := 𝓡 n) g f x _).symm
    rw [h1, coneRadialHomothetyField, map_smul, smul_eq_mul, hE x]
    rfl
  have hderiv : ∀ t ∈ Icc 0 L,
      HasDerivWithinAt (fun s => f (γ s)) (-2 * (f (γ t) - c)) (Icc 0 L) t := by
    intro t ht
    have h := DifferentialGeometry.Manifold.hasDerivWithinAt_scalar_comp_integralCurve hγ ht
      ((f.contMDiff.mdifferentiable (by simp)) (γ t))
    rw [hrate] at h
    exact h
  -- `F(γ t) = e^{-2t} F(γ 0)`
  have hexp : ∀ t ∈ Icc 0 L, f (γ t) - c = Real.exp (-2 * t) * (f (γ 0) - c) := by
    have hD : ∀ t ∈ Icc 0 L,
        HasDerivWithinAt (fun s => Real.exp (2 * s) * (f (γ s) - c)) 0 (Icc 0 L) t := by
      intro t ht
      have h1 : HasDerivAt (fun s => Real.exp (2 * s)) (Real.exp (2 * t) * (2 * 1)) t :=
        ((hasDerivAt_id' t).const_mul 2).exp
      have h2 := h1.hasDerivWithinAt.mul ((hderiv t ht).sub_const c)
      convert h2 using 1
      ring
    intro t ht
    have hn := (convex_Icc 0 L).norm_image_sub_le_of_norm_hasDerivWithin_le hD
      (C := 0) (fun _ _ => by simp) (left_mem_Icc.mpr hLpos.le) ht
    have he : Real.exp (2 * t) * (f (γ t) - c) - Real.exp (2 * 0) * (f (γ 0) - c) = 0 :=
      norm_le_zero_iff.mp (by simpa only [zero_mul] using hn)
    rw [mul_zero, Real.exp_zero, one_mul] at he
    have hinv : Real.exp (-2 * t) * Real.exp (2 * t) = 1 := by
      rw [← Real.exp_add]
      simp
    calc f (γ t) - c = Real.exp (-2 * t) * (Real.exp (2 * t) * (f (γ t) - c)) := by
          rw [← mul_assoc, hinv, one_mul]
      _ = Real.exp (-2 * t) * (f (γ 0) - c) := by rw [sub_eq_zero.mp he]
  -- the velocity on the open interval
  have hmf : ∀ t ∈ Ioo 0 L,
      mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1 = coneRadialHomothetyField g f (γ t) := by
    intro t ht
    have h := (hγ t (Ioo_subset_Icc_self ht)).hasMFDerivAt (Icc_mem_nhds ht.1 ht.2)
    rw [h.mfderiv]
    exact one_smul ℝ _
  -- the speed `2√F(γ t) = 2e^{-t}√F(γ 0)`
  have hspeed_eq : ∀ t ∈ Icc 0 L,
      Real.sqrt (g.inner (γ t) (coneRadialHomothetyField g f (γ t))
        (coneRadialHomothetyField g f (γ t))) =
        2 * Real.exp (-t) * Real.sqrt (f (γ 0) - c) := by
    intro t ht
    have hsq : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    have hin : g.inner (γ t) (coneRadialHomothetyField g f (γ t))
        (coneRadialHomothetyField g f (γ t)) =
        (2 * Real.exp (-t) * Real.sqrt (f (γ 0) - c)) ^ 2 := by
      simp only [coneRadialHomothetyField, map_smul, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul]
      rw [hE, hexp t ht, mul_pow, mul_pow, Real.sq_sqrt (hF0 _), hsq]
      ring
    rw [hin, Real.sqrt_sq (by positivity)]
  -- `∫₀^{log 2} 2e^{-t}√F(γ 0) dt = √F(γ 0)`
  have hint : ∫ t in (0 : ℝ)..L, 2 * Real.exp (-t) * Real.sqrt (f (γ 0) - c) =
      Real.sqrt (f (γ 0) - c) := by
    have hG : ∀ t ∈ uIcc 0 L,
        HasDerivAt (fun s => -2 * Real.exp (-s) * Real.sqrt (f (γ 0) - c))
          (2 * Real.exp (-t) * Real.sqrt (f (γ 0) - c)) t := by
      intro t _
      have h := (((hasDerivAt_neg' t).exp).const_mul (-2)).mul_const
        (Real.sqrt (f (γ 0) - c))
      convert h using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hL2 : Real.exp (-L) = 1 / 2 := by
      rw [Real.exp_neg, hL, Real.exp_log two_pos]
      norm_num
    simp only [hL2, neg_zero, Real.exp_zero]
    ring
  -- the section `W` is smooth, so `γ` is `C¹` on `[0, log 2]`
  have hsec : ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) 1
      (fun x => (⟨x, coneRadialHomothetyField g f x⟩ : TangentBundle (𝓡 n) M)) :=
    ((gradientFun_smooth (I := 𝓡 n) g f.contMDiff).const_smul_section
      (a := -(2 : ℝ))).of_le (by simp)
  have hC1γ := hC1 M (coneRadialHomothetyField g f) hsec γ 0 L hγ
  have hmain := riemannianEDistOf_le_intervalIntegral_speed_Ioo g hLpos.le hC1γ
    (speed := fun t => 2 * Real.exp (-t) * Real.sqrt (f (γ 0) - c)) (by fun_prop)
    (fun t _ => by positivity)
    (fun t ht => le_of_eq (by rw [hmf t ht, hspeed_eq t (Ioo_subset_Icc_self ht)]))
  rwa [hint] at hmain

/-- **(HD-1) proved.** -/
theorem coneRadialFlowDisplacement : ConeRadialFlowDisplacementStatement :=
  coneRadialFlowDisplacement_of_children integralCurveIccContMDiff

end RicciFlow.Bamler.Structure
