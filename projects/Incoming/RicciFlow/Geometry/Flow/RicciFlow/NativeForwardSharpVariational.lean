/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeForwardSharpDuality
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! # Variational forward sharp evolution by testing in reversed time -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}


/-- Finite-domain forward existence with arbitrary L² initial data at physical time c − b.
Tests vanish at physical time c. The derivative acts on the test, in elapsed time. -/
def nativeForwardSharpVariationalContract (S : SolutionOn (I := I) (M := M) D)
    {c T : ℝ} (hT : 0 < T) (F : NativeSlabEvolution (c := c) S hT) : Prop :=
  ∀ {b : ℝ} (hb0 : 0 < b) (hbT : b ≤ T),
  let q := S.family.metric c
  let g := fun r => S.family.metric (c - r)
  let hb := fun r (hr : r ∈ Icc (0 : ℝ) b) =>
    F.metricBound (c - r) ⟨sub_le_sub_left (hr.2.trans hbT) c, sub_le_self c hr.1⟩
  let hA := fun r (hr : r ∈ Icc (0 : ℝ) b) =>
    F.connectionBound (c - r) ⟨sub_le_sub_left (hr.2.trans hbT) c, sub_le_self c hr.1⟩
  let hR := fun r (hr : r ∈ Icc (0 : ℝ) b) =>
    F.ricciBound (c - r) ⟨sub_le_sub_left (hr.2.trans hbT) c, sub_le_self c hr.1⟩
  let hSc := fun r (hr : r ∈ Icc (0 : ℝ) b) =>
    F.scalarBound (c - r) ⟨sub_le_sub_left (hr.2.trans hbT) c, sub_le_self c hr.1⟩
  let X := TensorH1Compl q 1 0
  let pt := projIcc 0 b hb0.le
  let J := vectorL2FamilyMass q g hb
  let j := TensorH1ComplToTensorL2 q 1 0
  let A := vectorMetricFamilyAdjoint q g hb hA hR hSc
  let e : Icc (0 : ℝ) b := ⟨b, hb0.le, le_rfl⟩
  ∀ f : TensorL2 1 0 q, ∃ V : timeL2 X b,
    ∀ η : ℝ → X, ContDiff ℝ 1 η → η 0 = 0 →
      let B := fun r => A (pt r) (V r) (η r) + J (pt r) (j (V r)) (j (deriv η r))
      Integrable B (timeMeasure b) ∧
        (∫ r, B r ∂timeMeasure b) = J e f (j (η b))

section Testing
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

private abbrev Form (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  X →L[ℝ] X →L[ℝ] ℝ

private def joint (J : ℝ → Form X) : Prop :=
  Continuous (fun p : ℝ × X × X => J p.1 p.2.1 p.2.2)

omit [CompleteSpace X] in
private lemma along {J : ℝ → Form X} (hc : joint J) {a b : ℝ → X}
    (ha : Continuous a) (hb : Continuous b) : Continuous (fun r => J r (a r) (b r)) :=
  Continuous.comp hc (continuous_id.prodMk (ha.prodMk hb))

omit [CompleteSpace X] in
private lemma moving_diag {J : ℝ → Form X} (hc : joint J)
    (t : ℝ) (x : ℝ → X) (dx : X) (r : ℝ) (hx : HasDerivAt x dx t)
    (hr : HasDerivAt (fun s => J s (x t) (x t)) r t)
    (hs : J t dx (x t) = J t (x t) dx) :
    HasDerivAt (fun s => J s (x s) (x s)) (r + 2 * J t (x t) dx) t := by
  have ht : Tendsto (fun h => t + h) (𝓝[≠] (0 : ℝ)) (𝓝 t) :=
    by simpa using ((tendsto_const_nhds (x := t)).add
      (tendsto_id.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ) (a := (0 : ℝ)))))
  have hv := hx.continuousAt.tendsto.comp ht
  unfold joint at hc
  have hl := (hc.tendsto (t, dx, x t)).comp (ht.prodMk_nhds (hx.tendsto_slope_zero.prodMk_nhds hv))
  have hh := (hc.tendsto (t, x t, dx)).comp
    (ht.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hx.tendsto_slope_zero))
  have h := (hr.tendsto_slope_zero.add hl).add hh
  dsimp only [Function.comp_def] at h
  rw [hs, add_assoc, ← two_mul] at h
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  refine h.congr' (Eventually.of_forall ?_)
  intro s
  simp only [map_smul, map_sub, smul_apply, sub_apply,
    smul_eq_mul]
  ring

private lemma solve_pairing {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (B : Z →ₗ[ℝ] X) (e : Z →ₗ[ℝ] ℝ) (C : ℝ) (h : ∀ z, |e z| ≤ C * ‖B z‖) :
    ∃ v : X, ∀ z, ⟪B z, v⟫_ℝ = e z := by
  obtain ⟨g, hg⟩ := B.rangeRestrict.exists_rightInverse_of_surjective B.range_rangeRestrict
  have hB (x : LinearMap.range B) : B (g x) = x :=
    congrArg Subtype.val (DFunLike.congr_fun hg x)
  let l := (e.comp g).mkContinuous C (fun x => by
    simpa only [LinearMap.comp_apply, Real.norm_eq_abs, hB, Submodule.norm_coe] using h (g x))
  obtain ⟨L, hL, _⟩ := exists_extension_norm_eq (LinearMap.range B) l
  refine ⟨(InnerProductSpace.toDual ℝ X).symm L, ?_⟩
  intro z
  rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  let x := B.rangeRestrict z
  have hzero : e (g x - z) = 0 := by
    have hh := h (g x - z)
    rw [map_sub B, hB, show (x : X) = B z from rfl, sub_self, norm_zero, mul_zero] at hh
    exact abs_nonpos_iff.mp hh
  rw [map_sub] at hzero
  exact (hL x).trans (sub_eq_zero.mp hzero)

omit [CompleteSpace X] in
private lemma test_estimate {b K σ : ℝ} (hb : 0 < b) (hK : 0 < K) (hσ : 0 ≤ σ)
    (J A R : ℝ → Form X) (hc : joint J) (hr : joint R)
    (hs : ∀ t x y, J t x y = J t y x)
    (hd : ∀ t ∈ Ioo (0 : ℝ) b, ∀ x, HasDerivAt (fun r => J r x x) (R t x x) t)
    (hco : ∀ t x, ‖x‖ ^ 2 ≤ K * (2 * A t x x - R t x x + σ * J t x x))
    (η : ℝ → X) (hη : ContDiff ℝ 1 η) (h0 : η 0 = 0)
    (w : timeL2 X b)
    (hw : ∀ᵐ t ∂timeMeasure b, ∀ v, ⟪w t, v⟫_ℝ = A t (η t) v + J t (deriv η t) v) :
    Real.exp (-(σ * b)) * J b (η b) (η b) ≤ K * ‖w‖ ^ 2 := by
  let wt := fun t => Real.exp (-(σ * t))
  let m := fun t => J t (η t) (η t)
  let d := fun t => R t (η t) (η t) + 2 * J t (η t) (deriv η t) - σ * m t
  have hwt : Continuous wt := by unfold wt; fun_prop
  have hm : Continuous m := along hc hη.continuous hη.continuous
  have hd' : Continuous d :=
    ((along hr hη.continuous hη.continuous).add (continuous_const.mul
      (along hc hη.continuous (hη.continuous_deriv le_rfl)))).sub (continuous_const.mul hm)
  have hdwt (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) b) :
      HasDerivAt (fun r => wt r * m r) (wt t * d t) t := by
    have h1 := moving_diag hc t η (deriv η t) _ ((hη.differentiable one_ne_zero t).hasDerivAt)
      (hd t ht (η t)) (hs t _ _)
    have h2 := (((hasDerivAt_id' t).const_mul σ).neg.exp).mul h1
    convert h2 using 1
    simp only [wt, m, d, Pi.neg_apply]
    ring
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb.le
    (hwt.mul hm).continuousOn hdwt ((hwt.mul hd').intervalIntegrable 0 b)
  have hm0 : m 0 = 0 := by simp [m, h0]
  simp only [Pi.mul_apply] at hh
  rw [hm0, mul_zero, sub_zero, intervalIntegral.integral_of_le hb.le,
    setIntegral_congr_set Ioc_ae_eq_Icc] at hh
  have hi : Integrable (fun t => ‖w t‖ ^ 2) (timeMeasure b) := by
    simpa only [real_inner_self_eq_norm_sq] using (L2.integrable_inner (𝕜 := ℝ) w w)
  have he : (∫ t, ‖w t‖ ^ 2 ∂timeMeasure b) = ‖w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  change wt b * m b ≤ _
  rw [← hh, ← he, ← integral_const_mul]
  refine integral_mono_ae ((hwt.mul hd').continuousOn.integrableOn_Icc)
    (hi.const_mul _) ?_
  filter_upwards [hw, ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht htb
  have hwt : wt t ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hσ htb.1))
  have hL : d t ≤ K * ‖w t‖ ^ 2 := by
    have hp := real_inner_le_norm (w t) (η t)
    rw [ht, hs t (deriv η t) (η t)] at hp
    apply le_of_mul_le_mul_left _ hK
    dsimp only [d, m]
    nlinarith only [hco t (η t), mul_le_mul_of_nonneg_left hp hK.le,
      sq_nonneg (K * ‖w t‖ - ‖η t‖)]
  exact (mul_le_mul_of_nonneg_left hL (Real.exp_pos _).le).trans
    (mul_le_of_le_one_left (mul_nonneg hK.le (sq_nonneg _)) hwt)

private def probes (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    Submodule ℝ (ℝ → X) where
  carrier := {η | ContDiff ℝ 1 η ∧ η 0 = 0}
  zero_mem' := ⟨contDiff_const, rfl⟩
  add_mem' := fun {_ _} hx hy =>
    ⟨hx.1.add hy.1, (congrArg₂ (· + ·) hx.2 hy.2).trans (zero_add _)⟩
  smul_mem' := fun c _ hx =>
    ⟨contDiff_const.smul hx.1, (congrArg (c • ·) hx.2).trans (smul_zero c)⟩

private lemma represent_tests [TopologicalSpace.SeparableSpace X]
    {b N : ℝ} (hN : 0 ≤ N)
    (J A : ℝ → Form X) (hc : joint J) (ha : joint A)
    (hn : ∀ t x y, |J t x y| ≤ N * ‖x‖ * ‖y‖ ∧ |A t x y| ≤ N * ‖x‖ * ‖y‖) :
    ∃ B : probes X →ₗ[ℝ] timeL2 X b,
      ∀ η : probes X, ∀ᵐ t ∂timeMeasure b, ∀ v,
        ⟪B η t, v⟫_ℝ = A t (η.val t) v + J t (deriv η.val t) v := by
  have rep (η : probes X) : ∃ w : timeL2 X b, ∀ᵐ t ∂timeMeasure b, ∀ v,
      ⟪w t, v⟫_ℝ = A t (η.val t) v + J t (deriv η.val t) v := by
    let G := fun t => A t (η.val t) + J t (deriv η.val t)
    have he : ContDiff ℝ 1 η.val := η.property.1
    have hv := he.continuous
    have hd := he.continuous_deriv le_rfl
    have hb (x : X) : ContinuousOn (fun t => G t x) (Icc (0 : ℝ) b) :=
      ((along ha hv continuous_const).add (along hc hd continuous_const)).continuousOn
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (0 : ℝ) b) ((hv.norm.add hd.norm).continuousOn)
    have hB (t : ℝ) (ht : t ∈ Icc (0 : ℝ) b) : ‖G t‖ ≤ N * |C| := by
      have hh : ‖η.val t‖ + ‖deriv η.val t‖ ≤ |C| :=
        (le_abs_self _).trans ((hC t ht).trans (le_abs_self _))
      apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hN (abs_nonneg _))
      intro x
      change |A t (η.val t) x + J t (deriv η.val t) x| ≤ _
      refine (abs_add_le _ _).trans ?_
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hN) (norm_nonneg x)
      linarith only [h, (hn t (η.val t) x).2, (hn t (deriv η.val t) x).1]
    have h := dualRepresentative_memLp_of_apply_continuousOn_of_bound G hb hB
    refine ⟨h.toLp _, ?_⟩
    filter_upwards [h.coeFn_toLp] with t ht
    intro v
    rw [ht, InnerProductSpace.toDual_symm_apply]
    rfl
  choose w hw using rep
  have hadd (η ξ : probes X) : w (η + ξ) = w η + w ξ := by
    apply Lp.ext
    filter_upwards [hw (η + ξ), hw η, hw ξ, Lp.coeFn_add (w η) (w ξ)] with t h hη hξ he
    apply ext_inner_right ℝ
    intro v
    have d : deriv (η + ξ).val t = deriv η.val t + deriv ξ.val t :=
      deriv_add (η.property.1.differentiable one_ne_zero t)
        (ξ.property.1.differentiable one_ne_zero t)
    rw [he, Pi.add_apply, inner_add_left, h, hη, hξ, d]
    change A t (η.val t + ξ.val t) v + _ = _
    rw [map_add, add_apply, map_add, add_apply]
    ring
  have hsmul (a : ℝ) (η : probes X) : w (a • η) = a • w η := by
    apply Lp.ext
    filter_upwards [hw (a • η), hw η, Lp.coeFn_smul a (w η)] with t h hη he
    apply ext_inner_right ℝ
    intro v
    have d : deriv (a • η).val t = a • deriv η.val t :=
      deriv_const_smul a (η.property.1.differentiable one_ne_zero t)
    rw [he, Pi.smul_apply, real_inner_smul_left, h, hη, d]
    change A t (a • η.val t) v + _ = _
    simp only [map_smul, smul_apply, smul_eq_mul, mul_add]
  exact ⟨⟨⟨w, hadd⟩, hsmul⟩, hw⟩

private lemma variational [TopologicalSpace.SeparableSpace X]
    {b K σ N : ℝ} (hb : 0 < b) (hK : 0 < K) (hσ : 0 ≤ σ) (hN : 0 ≤ N)
    (J A R : ℝ → Form X) (hc : joint J) (ha : joint A) (hr : joint R)
    (hn : ∀ t x y, |J t x y| ≤ N * ‖x‖ * ‖y‖ ∧ |A t x y| ≤ N * ‖x‖ * ‖y‖)
    (hs : ∀ t x y, J t x y = J t y x) (hsA : ∀ t x y, A t x y = A t y x)
    (hd : ∀ t ∈ Ioo (0 : ℝ) b, ∀ x, HasDerivAt (fun r => J r x x) (R t x x) t)
    (hco : ∀ t x, ‖x‖ ^ 2 ≤ K * (2 * A t x x - R t x x + σ * J t x x))
    (e : X →L[ℝ] ℝ) {D : ℝ} (hD : 0 ≤ D) (he : ∀ x, (e x) ^ 2 ≤ D * J b x x) :
    ∃ V : timeL2 X b, ∀ η : ℝ → X, ContDiff ℝ 1 η → η 0 = 0 →
      let F := fun t => A t (V t) (η t) + J t (V t) (deriv η t)
      Integrable F (timeMeasure b) ∧ (∫ t, F t ∂timeMeasure b) = e (η b) := by
  obtain ⟨B, hB⟩ := represent_tests (b := b) hN J A hc ha hn
  let E : probes X →ₗ[ℝ] ℝ := {
    toFun := fun η => e (η.val b)
    map_add' := fun η ξ => e.map_add (η.val b) (ξ.val b)
    map_smul' := fun c η => e.map_smul c (η.val b) }
  let m := Real.exp (-(σ * b))
  have hm : 0 < m := Real.exp_pos _
  have hbound (η : probes X) : |E η| ≤ Real.sqrt (D * K / m) * ‖B η‖ := by
    have htest := test_estimate hb hK hσ J A R hc hr hs hd hco η.val η.property.1
      η.property.2 (B η) (hB η)
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    rw [sq_abs, mul_pow, Real.sq_sqrt (div_nonneg (mul_nonneg hD hK.le) hm.le)]
    refine (he (η.val b)).trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hm]
    change m * J b (η.val b) (η.val b) ≤ _ at htest
    linarith only [mul_le_mul_of_nonneg_left htest hD]
  obtain ⟨V, hV⟩ := solve_pairing B E _ hbound
  refine ⟨V, ?_⟩
  intro η hη h0 F
  let z : probes X := ⟨η, hη, h0⟩
  have hF : (fun t => ⟪B z t, V t⟫_ℝ) =ᵐ[timeMeasure b] F := by
    filter_upwards [hB z] with t ht
    exact (ht (V t)).trans (congrArg₂ (· + ·) (hsA t (η t) (V t))
      (hs t (deriv η t) (V t)))
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) (B z) V).congr hF, ?_⟩
  exact (integral_congr_ae hF.symm).trans ((L2.inner_def (B z) V).symm.trans (hV z))

end Testing

private lemma sharp_coercive (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} {C B κ : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hA : ∀ t ∈ K, VectorConnectionBound q (g t) B)
    (hR : ∀ t ∈ K, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (g t) x v v| ≤ κ * (g t).inner x v v)
    (hSc : ∀ t ∈ K, ∀ x : M, |metricScalarAt (g t) x| ≤ κ) (hC : 0 ≤ C) :
    let j := TensorH1ComplToTensorL2 q 1 0
    let A := vectorMetricFamilyAdjoint q g hb hA hR hSc
    let R := vectorL2FamilyMassRate q g hb hR hSc
    let J := vectorL2FamilyMass q g hb
    ∃ L : ℝ, 0 < L ∧ ∀ t x, ‖x‖ ^ 2 ≤ L *
      (2 * A t x x - R t (j x) (j x) + (2 + κ) * J t (j x) (j x)) := by
  intro j A R J
  let Q := Real.sqrt (C ^ Module.finrank ℝ E) *
    (C + 2 * (Module.finrank ℝ E : ℝ) * C ^ 2 * (1 + B ^ 2))
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  refine ⟨Q + 1, by positivity, ?_⟩
  intro t x
  let F := vectorH1MetricEquiv q (g t) (hb t t.property) (hA t t.property)
  let L := vectorL2MetricEquiv q (g t) (hb t t.property)
  let v := TensorH1ComplToTensorL2 (g t) 1 0 (F x)
  have he : v = L (j x) := DFunLike.congr_fun
    (vectorH1MetricEquiv_toL2 q (g t) (hb t t.property) (hA t t.property)) x
  have hj : J t (j x) (j x) = ‖v‖ ^ 2 := by
    change ⟪L (j x), L (j x)⟫_ℝ = _
    rw [← he, real_inner_self_eq_norm_sq]
  have hr : R t (j x) (j x) = 2 * vectorL2RicciForm (g t) (hR t t.property) v v +
      vectorL2ScalarForm (g t) (hSc t t.property) v v := by
    rw [he]
    simp [R, vectorL2FamilyMassRate, L, two_smul, two_mul]
  have ha : A t x x = ‖F x‖ ^ 2 - ‖v‖ ^ 2 + vectorL2RicciForm (g t) (hR t t.property) v v +
      vectorL2ScalarForm (g t) (hSc t t.property) v v := by
    change vectorH1AdjointForm (g t) (hR t t.property) (hSc t t.property) (F x) (F x) = _
    rw [vectorH1AdjointForm_apply, (vectorH1Energy_self _ _).2]
  have hv : ‖F.symm (F x)‖ ^ 2 ≤ Q * ‖F x‖ ^ 2 :=
    (vectorH1MetricEquiv_norm_sq_le q (g t) (hb t t.property) (hA t t.property)).2 (F x)
  rw [ContinuousLinearEquiv.symm_apply_apply] at hv
  refine hv.trans ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (sq_nonneg _)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  rw [ha, hr, hj]
  linarith only [sq_nonneg ‖F x‖,
    (abs_le.mp (vectorL2ScalarForm_bound (g t) (hSc t t.property) v v)).1]

private lemma end_bound (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {b C : ℝ} (hb0 : 0 < b)
    (hb : ∀ t ∈ Icc (0 : ℝ) b, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (f : TensorL2 1 0 q) :
    let J := vectorL2FamilyMass q g hb
    let e : Icc (0 : ℝ) b := ⟨b, hb0.le, le_rfl⟩
    let pt := projIcc 0 b hb0.le
    let j := TensorH1ComplToTensorL2 q 1 0
    ∃ d : ℝ, 0 ≤ d ∧ ∀ x, ((J e f).comp j x) ^ 2 ≤ d * J (pt b) (j x) (j x) := by
  intro J e pt j
  let L := vectorL2MetricEquiv q (g e) (hb e e.property)
  refine ⟨‖L f‖ ^ 2, sq_nonneg _, ?_⟩
  intro x
  have heq : pt b = e := projIcc_of_mem hb0.le e.property
  rw [heq]
  change ⟪L f, L (j x)⟫_ℝ ^ 2 ≤ ‖L f‖ ^ 2 * ⟪L (j x), L (j x)⟫_ℝ
  rw [real_inner_self_eq_norm_sq, ← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (L f) (L (j x))) 2

private lemma joint_pull {P X Y : Type*} [TopologicalSpace P]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (j : X →L[ℝ] Y) (pt : ℝ → P) (hp : Continuous pt) (G : P → Form Y)
    (hc : Continuous (fun p : P × Y × Y => G p.1 p.2.1 p.2.2)) :
    joint (fun r => (G (pt r)).bilinearComp j j) := by
  have hmap : Continuous (fun p : ℝ × X × X => (pt p.1, j p.2.1, j p.2.2)) :=
    (hp.comp continuous_fst).prodMk
      ((j.continuous.comp continuous_snd.fst).prodMk (j.continuous.comp continuous_snd.snd))
  exact hc.comp hmap

private lemma joint_proj {P X : Type*} [TopologicalSpace P]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (pt : ℝ → P) (hp : Continuous pt) (G : P → Form X)
    (hc : Continuous (fun p : P × X × X => G p.1 p.2.1 p.2.2)) :
    joint (fun r => G (pt r)) :=
  hc.comp ((hp.comp continuous_fst).prodMk continuous_snd)

private lemma sharp_regular (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {b C B κ : ℝ} (hb0 : 0 < b)
    (hg : MetricFamilySmoothOn D g) (hsub : Icc (0 : ℝ) b ⊆ D.regular) (hK : 0 ≤ κ)
    (hb : ∀ t ∈ Icc (0 : ℝ) b, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hA : ∀ t ∈ Icc (0 : ℝ) b, VectorConnectionBound q (g t) B)
    (hR : ∀ t ∈ Icc (0 : ℝ) b, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (g t) x v v| ≤ κ * (g t).inner x v v)
    (hSc : ∀ t ∈ Icc (0 : ℝ) b, ∀ x : M, |metricScalarAt (g t) x| ≤ κ) :
    let pt := projIcc 0 b hb0.le
    let j := TensorH1ComplToTensorL2 q 1 0
    joint (fun t => (vectorL2FamilyMass q g hb (pt t)).bilinearComp j j) ∧
    joint (fun t => vectorMetricFamilyAdjoint q g hb hA hR hSc (pt t)) ∧
    joint (fun t => (vectorL2FamilyMassRate q g hb hR hSc (pt t)).bilinearComp j j) := by
  intro pt j
  have hc := vectorL2FamilyMass_continuous q g hb hR hSc hg hsub hK hK
  have hp : Continuous pt := continuous_projIcc
  have ha := vectorMetricFamilyForms_continuous q g hb hA hR hSc hg hsub hK hK
  exact ⟨joint_pull j pt hp (vectorL2FamilyMass q g hb) hc.1,
    joint_proj pt hp (vectorMetricFamilyAdjoint q g hb hA hR hSc) ha.2.2,
    joint_pull j pt hp (vectorL2FamilyMassRate q g hb hR hSc) hc.2⟩

/-- Existence in the Dirichlet energy space with the prescribed earlier metric datum. -/
theorem native_forward_sharp_variational (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {c T : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (F : NativeSlabEvolution (c := c) S hT) :
    nativeForwardSharpVariationalContract S hT F := by
  intro b hb0 hbT q g hb hA hR hSc X pt J j A e f
  let m : ℝ → Form X := fun r => (J (pt r)).bilinearComp j j
  let a : ℝ → Form X := fun r => A (pt r)
  let R := vectorL2FamilyMassRate q g hb hR hSc
  let ρ : ℝ → Form X := fun r => (R (pt r)).bilinearComp j j
  have hsub (t) (ht : t ∈ Icc (0 : ℝ) b) := hreg t (Icc_subset_Icc le_rfl hbT ht)
  have hK := zero_le_one.trans F.curvatureConstant_ge_one
  let Drev : RealTimeInterval := {
    carrier := {t : ℝ | c - t ∈ D.carrier}
    regular := {t : ℝ | c - t ∈ D.regular}
    initial := c - D.initial
    initial_mem := by
      change c - (c - D.initial) ∈ D.carrier
      simpa only [sub_sub_cancel] using D.initial_mem
    regular_subset := fun _ ht => D.regular_subset ht
    regular_isOpen := D.regular_isOpen.preimage (continuous_const.sub continuous_id)
    regular_mem_nhds := by
      intro t ht
      exact (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds
        (D.regular_mem_nhds ht) }
  have hg : MetricFamilySmoothOn Drev g :=
    hS.smoothMetric.comp_time (contDiff_const.sub contDiff_id).contDiffOn
      (continuous_const.sub continuous_id).continuousOn (fun _ ht => ht) (fun _ ht => ht)
  obtain ⟨hm, ha, hr⟩ := sharp_regular q g hb0 hg (fun {_} h => hsub _ h) hK hb hA hR hSc
  obtain ⟨N, hN, hbound⟩ := vectorMetricFamilyForms_bound q g hb hA hR hSc hK hK
  have hn (t : ℝ) (x y : X) :
      |m t x y| ≤ N * ‖x‖ * ‖y‖ ∧ |a t x y| ≤ N * ‖x‖ * ‖y‖ := by
    change |J (pt t) (j x) (j y)| ≤ _ ∧ _
    rw [show J (pt t) (j x) (j y) = vectorMetricFamilyMass q g hb hA (pt t) x y from
      vectorL2FamilyMass_h1 q g hb hA (pt t) x y]
    exact ⟨(hbound (pt t) x y).1, (hbound (pt t) x y).2.2⟩
  have hs (t : ℝ) (x y : X) : m t x y = m t y x :=
    (vectorL2FamilyMass_bounds q g hb hR hSc hK hK).choose_spec.2 (pt t) (j x) (j y) |>.2.2.2.1
  have hsA (t : ℝ) (x y : X) : a t x y = a t y x :=
    vectorH1AdjointForm_symm (g (pt t)) (hR _ (pt t).property) (hSc _ (pt t).property) _ _
  have hd (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) b) (x : X) :
      HasDerivAt (fun r => m r x x) (ρ t x x) t := by
    have h := (reversed_vectorL2FamilyMass_variation S hS hb0 hK hK hsub hb hR hSc).2.1
      (j x) (j x) t (Ioo_subset_Icc_self ht)
    change HasDerivAt (fun r => J (pt r) (j x) (j x)) (R (pt t) (j x) (j x)) t
    rw [show pt t = ⟨t, Ioo_subset_Icc_self ht⟩ from projIcc_of_mem hb0.le _]
    exact h.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  obtain ⟨K, hpos, hco⟩ := sharp_coercive q g hb hA hR hSc
    (zero_le_one.trans F.metricConstant_ge_one)
  obtain ⟨d, hD, he⟩ := end_bound q g hb0 hb f
  exact variational hb0 hpos (add_nonneg (by norm_num : (0 : ℝ) ≤ 2) hK)
    (zero_le_one.trans hN) m a ρ hm ha hr hn hs hsA hd (fun t x => hco (pt t) x)
    ((J e f).comp j) hD he

end DifferentialGeometry.PDE.RicciFlow
end
