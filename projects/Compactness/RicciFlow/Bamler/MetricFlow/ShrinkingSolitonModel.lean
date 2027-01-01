/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ShrinkingSolitonPotential

/-!
# The explicit metric soliton model of a compact gradient shrinking soliton

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Example 3.44
(p. 1158), last sentence. The metric measure space `(X, d, μ)` of Definition 3.42 is the length
metric of `(M, g)` with `dμ = (4π)^{-n/2} e^{-f} dg`. The measures `ν'` correspond to the conjugate
heat kernel measures of `(M, (g_t)_{t<0})` through Property (2) of Definition 3.42.

`ShrinkingSolitonPotential` proves that `(𝒳, μ)` is a metric soliton, where
`𝒳 = shrinkerMetricFlow hK` and `μ = shrinkerPotential hK hnorm`. That proof goes through the
reverse direction of Proposition 3.43, whose model is a normalized slice. This file builds the
journal's model directly.

## The explicit model

`shrinkerSolitonModel` is a `SolitonModel` of `(shrinkerMetricFlow hK, shrinkerPotential hK hnorm)`
with the following data.
- The carrier is `RiemannianSlice g₀`: `M` with the length distance `d_g` of `g = g₀`.
- The slice isometries are `φ_t = Φ_{-log|t|} : (M, d_{g_t}) → (M, √|t| d_g)`, the journal's `φ_t`
  (`shrinkerSolitonModel_phi`). Here `Φ` is the flow of `∇f`. Since `g_{-1} = g`
  (`shrinkerFlow_neg_one`), `φ_{-1} = id`.
- The potential is `(4π)^{-n/2} e^{-f} dg` (`coe_shrinkerSolitonModel_potential`).
- The model measures are `ν'_{y;σ} = (φ_{-e^σ})_* ν_{(y,-1); -e^σ}`
  (`coe_shrinkerSolitonModel_measure`): conjugate heat kernel measures based at time `-1`,
  transported by `φ_{-e^σ} = Φ_{-σ}`. For `σ > 0` their density is `K(y, -1; ·, -e^σ)`
  (`shrinkerSolitonModel_measure_apply`).

The kernel law `(φ_s)_* ν_{x;s} = ν'_{φ_t(x); log(s/t)}` uses the transformation law of the
conjugate heat kernels under every `Φ_b`, `b ∈ ℝ` (`map_potentialFlow_kernel_shrinkerMetricFlow`).
That law is derived from the heat-kernel contract, not assumed. The model gives a direct proof
that `(𝒳, μ)` is a metric soliton (`isMetricSoliton_shrinkerPotential_of_shrinkerSolitonModel`),
independent of `H_n`-concentration and of Proposition 3.43.

## Uniqueness of the model metric measure space

`SolitonModel.isometryEquiv` (`Soliton`) identifies the model spaces of two models of the same
metric soliton.
It carries potential to potential (`SolitonModel.map_potential_isometryEquiv`). Hence every model
of the shrinker soliton is isometric to `(M, d_g)` by an isometry carrying its potential to
`(4π)^{-n/2} e^{-f} dg` (`exists_isometryEquiv_shrinkerModel`). This includes the model behind
`shrinkerFlow_isMetricSoliton_shrinkerPotential`. The model measures `ν'` are not compared: they
depend on the choice of the slice maps.
-/

open Set Function MeasureTheory ProbabilityTheory
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry
open DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.Geometry (gradientRicciSoliton)
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

/-! ### The soliton flow under the gradient flow -/

namespace Bamler.SmoothFlow

universe u v

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {K : KernelFunction M}

attribute [local instance] borelOf

section Flow

variable (g₀ : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
  (hsol : gradientRicciSoliton (I := I) g₀ f 1)

omit [NeZero (Module.finrank ℝ E)] in
/-- `Φ_0 = id` for the flow `Φ` of `∇f` (journal Example 3.44). -/
theorem potentialFlow_zero_apply (x : M) : potentialFlow g₀ f hsol 0 x = x := by
  rw [potentialFlow, canonicalFlowDiffeomorph_zero]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
/-- `Φ_{-b} ∘ Φ_b = id` (journal Example 3.44). -/
theorem potentialFlow_neg_apply_apply (b : ℝ) (x : M) :
    potentialFlow g₀ f hsol (-b) (potentialFlow g₀ f hsol b x) = x := by
  rw [potentialFlow_apply_apply, add_neg_cancel, potentialFlow_zero_apply]

omit [NeZero (Module.finrank ℝ E)] in
/-- `Φ_b ∘ Φ_{-b} = id` (journal Example 3.44). -/
theorem potentialFlow_apply_neg_apply (b : ℝ) (x : M) :
    potentialFlow g₀ f hsol b (potentialFlow g₀ f hsol (-b) x) = x := by
  rw [potentialFlow_apply_apply, neg_add_cancel, potentialFlow_zero_apply]

omit [NeZero (Module.finrank ℝ E)] in
/-- **Bamler's normalization** `g_{-1} = g` of the soliton flow `g_t = |t| Φ_{-log|t|}^* g`
(journal Example 3.44, where `φ_{-1} = id`). -/
theorem shrinkerFlow_neg_one : shrinkerFlow g₀ f hsol (-1) = g₀ := by
  refine SmoothRiemannianMetric.ext_inner fun x v w => ?_
  rw [shrinkerFlow_inner g₀ f hsol (by norm_num : (-1 : ℝ) < 0)]
  have h0 : ((potentialFlow g₀ f hsol (-Real.log (-(-1 : ℝ))) : M ≃ₘ⟮I, I⟯ M) : M → M) = id := by
    rw [neg_neg, Real.log_one, neg_zero]
    exact funext (potentialFlow_zero_apply g₀ f hsol)
  have hd (u : TangentSpace I x) :
      mfderiv I I (potentialFlow g₀ f hsol (-Real.log (-(-1 : ℝ)))) x u = u := by
    rw [h0, mfderiv_id]
    rfl
  rw [hd v, hd w, show (potentialFlow g₀ f hsol (-Real.log (-(-1 : ℝ)))) x = x from
    congrFun h0 x]
  ring

omit [NeZero (Module.finrank ℝ E)] in
/-- **Parabolic scaling of the soliton flow by every `Φ_b`, `b ∈ ℝ`** (journal Example 3.44):
`Φ_b^* g_{e^b r} = e^b g_r` for `r < 0`. For `b = 2 log λ ≤ 0` this is the self-similarity `ψ_λ`
of `isParabolicSelfSimilarity_shrinkerFlow`. -/
theorem shrinkerFlow_inner_potentialFlow (b : ℝ) {r : ℝ} (hr : r < 0) (x : M)
    (v w : TangentSpace I x) :
    (shrinkerFlow g₀ f hsol (Real.exp b * r)).inner (potentialFlow g₀ f hsol b x)
        (mfderiv I I (potentialFlow g₀ f hsol b) x v)
        (mfderiv I I (potentialFlow g₀ f hsol b) x w) =
      Real.exp b * (shrinkerFlow g₀ f hsol r).inner x v w := by
  have hbr : Real.exp b * r < 0 := mul_neg_of_pos_of_neg (Real.exp_pos b) hr
  have hexp : b + -Real.log (-(Real.exp b * r)) = -Real.log (-r) := by
    rw [show -(Real.exp b * r) = Real.exp b * -r by ring,
      Real.log_mul (Real.exp_pos b).ne' (neg_pos.mpr hr).ne', Real.log_exp]
    ring
  have hcomp : (potentialFlow g₀ f hsol (-Real.log (-(Real.exp b * r))) : M → M) ∘
      potentialFlow g₀ f hsol b = potentialFlow g₀ f hsol (-Real.log (-r)) := by
    funext y
    rw [comp_apply, potentialFlow_apply_apply, hexp]
  have hd (u : TangentSpace I x) :
      mfderiv I I (potentialFlow g₀ f hsol (-Real.log (-(Real.exp b * r))))
        (potentialFlow g₀ f hsol b x) (mfderiv I I (potentialFlow g₀ f hsol b) x u) =
      mfderiv I I (potentialFlow g₀ f hsol (-Real.log (-r))) x u := by
    rw [← mfderiv_comp_apply x
      ((potentialFlow g₀ f hsol _).contMDiff.mdifferentiableAt (by simp))
      ((potentialFlow g₀ f hsol b).contMDiff.mdifferentiableAt (by simp)), hcomp]
  have hpt : potentialFlow g₀ f hsol (-Real.log (-(Real.exp b * r)))
      (potentialFlow g₀ f hsol b x) = potentialFlow g₀ f hsol (-Real.log (-r)) x :=
    congrFun hcomp x
  rw [shrinkerFlow_inner g₀ f hsol hbr, shrinkerFlow_inner g₀ f hsol hr, hd v, hd w, hpt]
  ring

omit [NeZero (Module.finrank ℝ E)] in
/-- **The slice distances of the soliton flow** (journal Example 3.44):
`d_{g_t}(x, y) = √|t| d_g(φ_t x, φ_t y)` with `φ_t = Φ_{-log|t|}`, for `t < 0`. -/
theorem riemannianEDistOf_shrinkerFlow {t : ℝ} (ht : t < 0) (x y : M) :
    riemannianEDistOf (I := I) (shrinkerFlow g₀ f hsol t) x y =
      (MetricFlow.solitonScale t : ℝ≥0∞) * riemannianEDistOf (I := I) g₀
        (potentialFlow g₀ f hsol (-Real.log (-t)) x)
        (potentialFlow g₀ f hsol (-Real.log (-t)) y) := by
  have hτ : 0 < -t := neg_pos.mpr ht
  have hc : (0 : ℝ) < MetricFlow.solitonScale t := MetricFlow.solitonScale_pos ht
  have hsq : (MetricFlow.solitonScale t : ℝ) ^ 2 = -t := by
    rw [← NNReal.coe_pow, MetricFlow.solitonScale, NNReal.sq_sqrt, Real.coe_toNNReal _ hτ.le]
  have hψ : ∀ z (v w : TangentSpace I z),
      (shrinkerFlow g₀ f hsol t).inner (potentialFlow g₀ f hsol (Real.log (-t)) z)
        (mfderiv I I (potentialFlow g₀ f hsol (Real.log (-t))) z v)
        (mfderiv I I (potentialFlow g₀ f hsol (Real.log (-t))) z w) =
      (MetricFlow.solitonScale t : ℝ) ^ 2 * g₀.inner z v w := by
    intro z v w
    have h := shrinkerFlow_inner_potentialFlow g₀ f hsol (Real.log (-t))
      (by norm_num : (-1 : ℝ) < 0) z v w
    rw [Real.exp_log hτ, show -t * -1 = t by ring, shrinkerFlow_neg_one] at h
    rw [h, hsq]
  have h := riemannianEDistOf_apply_of_inner_eq (potentialFlow g₀ f hsol (Real.log (-t))) hc g₀
    (shrinkerFlow g₀ f hsol t) hψ (potentialFlow g₀ f hsol (-Real.log (-t)) x)
    (potentialFlow g₀ f hsol (-Real.log (-t)) y)
  rwa [potentialFlow_apply_neg_apply, potentialFlow_apply_neg_apply,
    ENNReal.ofReal_coe_nnreal] at h

end Flow

/-! ### The explicit model -/

/-- The base time `-1` of the explicit model of journal Example 3.44. -/
def shrinkerBaseTime : Iio (0 : ℝ) := ⟨-1, by norm_num⟩

/-- The time `-e^σ` at which the model measure `ν'_{·;σ}` of journal Example 3.44 is read off. -/
def shrinkerModelTime (σ : ℝ) : Iio (0 : ℝ) := ⟨-Real.exp σ, neg_lt_zero.mpr (Real.exp_pos σ)⟩

/-- The base time of the explicit model of journal Example 3.44 is `-1`. -/
@[simp] theorem coe_shrinkerBaseTime : (shrinkerBaseTime : ℝ) = -1 := rfl

/-- The model time of the parameter `σ` in journal Example 3.44 is `-e^σ`. -/
@[simp] theorem coe_shrinkerModelTime (σ : ℝ) : (shrinkerModelTime σ : ℝ) = -Real.exp σ := rfl

/-- `-e^σ ≤ -1` for `σ ≥ 0` (journal Example 3.44). -/
theorem shrinkerModelTime_le {σ : ℝ} (hσ : 0 ≤ σ) : shrinkerModelTime σ ≤ shrinkerBaseTime :=
  Subtype.coe_le_coe.mp (neg_le_neg (Real.one_le_exp hσ))

section Model

variable {g₀ : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
  {hsol : gradientRicciSoliton (I := I) g₀ f 1}
  (hK : ∀ s ∈ Iio (0 : ℝ), ∀ t ∈ Iio (0 : ℝ), s < t →
    IsEvolvingHeatKernel (shrinkerFlow g₀ f hsol) s t K)
  (hnorm : ∫ x, (4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-f x)
    ∂DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I M g₀ = 1)

/-- **The conjugate heat kernels of the soliton flow transform under every `Φ_b`, `b ∈ ℝ`**
(journal Example 3.44): `(Φ_b)_* ν_{x;s} = ν_{Φ_b(x); e^b s}`, for `x` at time `t` and `Φ_b(x)` at
time `e^b t`. For `b ≤ 0` these are the self-similarities `ψ_λ`. The law is derived from the
heat-kernel contract (`map_kernel_evolvingMetricFlowOfSuperRicciFlowOn_of_inner_eq`). -/
theorem map_potentialFlow_kernel_shrinkerMetricFlow (b : ℝ) {s t s' t' : Iio (0 : ℝ)}
    (hst : s ≤ t) (hst' : s' ≤ t') (hs' : (s' : ℝ) = Real.exp b * s)
    (ht' : (t' : ℝ) = Real.exp b * t) (x : (shrinkerMetricFlow hK).Slice t) :
    ((shrinkerMetricFlow hK).kernel s t hst x).map (β := (shrinkerMetricFlow hK).Slice s')
        (fun y : (shrinkerMetricFlow hK).Slice s => potentialFlow g₀ f hsol b y) =
      (shrinkerMetricFlow hK).kernel s' t' hst' (potentialFlow g₀ f hsol b x) := by
  rcases hst.lt_or_eq with hlt | heq
  · exact map_kernel_evolvingMetricFlowOfSuperRicciFlowOn_of_inner_eq ordConnected_Iio _ _ _
      (potentialFlow g₀ f hsol b) (Real.exp_pos b) hlt hs' ht'
      (fun r hr z v w =>
        shrinkerFlow_inner_potentialFlow g₀ f hsol b (hr.2.trans (mem_Iio.mp t.2)) z v w) x
  · subst heq
    have hts : s' = t' := Subtype.ext (hs'.trans ht'.symm)
    subst hts
    have := borelSpace_borelOf M
    have hm : Measurable (β := (shrinkerMetricFlow hK).Slice s')
        (fun y : (shrinkerMetricFlow hK).Slice s => potentialFlow g₀ f hsol b y) :=
      (potentialFlow g₀ f hsol b).continuous.measurable
    have h1 : (shrinkerMetricFlow hK).kernel _ _ hst x = Measure.dirac x := by
      rw [(shrinkerMetricFlow hK).kernel_refl, Kernel.id_apply]
    have h2 (z : (shrinkerMetricFlow hK).Slice s') :
        (shrinkerMetricFlow hK).kernel _ _ hst' z = Measure.dirac z := by
      rw [(shrinkerMetricFlow hK).kernel_refl, Kernel.id_apply]
    exact (congrArg (Measure.map _) h1).trans ((Measure.map_dirac' hm x).trans (h2 _).symm)

/-- **The slice isometries of journal Example 3.44**: `φ_t = Φ_{-log|t|}` maps the time-`t` slice
`(M, d_{g_t})` isometrically onto `(M, √|t| d_g)`. -/
def shrinkerModelSlice (t : Iio (0 : ℝ)) :
    (shrinkerMetricFlow hK).Slice t ≃ᵢ
      ScaledMetric (MetricFlow.solitonScale t) (RiemannianSlice g₀) where
  toFun x := ScaledMetric.mk
    (RiemannianSlice.ofManifold g₀ (potentialFlow g₀ f hsol (-Real.log (-t)) x))
  invFun y := potentialFlow g₀ f hsol (Real.log (-t)) ((RiemannianSlice.ofManifold g₀).symm y.val)
  left_inv x := potentialFlow_apply_neg_apply g₀ f hsol (Real.log (-t)) x
  right_inv y := ScaledMetric.ext (potentialFlow_neg_apply_apply g₀ f hsol (Real.log (-t)) y.val)
  isometry_toFun := by
    rintro (x : M) (y : M)
    change (MetricFlow.solitonScale t : ℝ≥0∞) * riemannianEDistOf (I := I) g₀
        (potentialFlow g₀ f hsol (-Real.log (-t)) x) (potentialFlow g₀ f hsol (-Real.log (-t)) y) =
      riemannianEDistOf (I := I) (shrinkerFlow g₀ f hsol t) x y
    rw [riemannianEDistOf_shrinkerFlow g₀ f hsol t.2]

/-- **The model measures of journal Example 3.44**: `ν'_{y;σ} = (φ_{-e^σ})_* ν_{(y,-1); -e^σ}`.
This is the conjugate heat kernel measure based at `(y, -1)` at the earlier time `-e^σ`,
transported to `(M, d_g)` by `φ_{-e^σ} = Φ_{-σ}`. -/
def shrinkerModelMeasure (σ : ℝ) (hσ : 0 ≤ σ) (y : RiemannianSlice g₀) :
    ProbabilityMeasure (RiemannianSlice g₀) :=
  ((shrinkerMetricFlow hK).kernelProbability (shrinkerModelTime σ) shrinkerBaseTime
      (shrinkerModelTime_le hσ) ((RiemannianSlice.ofManifold g₀).symm y)).map
    fun z : (shrinkerMetricFlow hK).Slice (shrinkerModelTime σ) =>
      RiemannianSlice.ofManifold g₀ (potentialFlow g₀ f hsol (-σ) z)

/-- **The kernel law of the explicit model** (journal Definition 3.42 (2) for Example 3.44):
`(φ_s)_* ν_{x;s} = ν'_{φ_t(x); log(s/t)}` for `s ≤ t < 0`. -/
theorem map_shrinkerModelSlice_kernel (s t : Iio (0 : ℝ)) (hst : s ≤ t)
    (x : (shrinkerMetricFlow hK).Slice t) :
    ((shrinkerMetricFlow hK).kernel s t hst x).map (fun y => (shrinkerModelSlice hK s y).val) =
      (shrinkerModelMeasure hK (Real.log ((s : ℝ) / t))
        (Real.log_div_nonneg_of_le_of_neg hst t.2) (shrinkerModelSlice hK t x).val :
        Measure (RiemannianSlice g₀)) := by
  have := borelSpace_borelOf M
  have hs0 : (s : ℝ) < 0 := s.2
  have ht0 : (t : ℝ) < 0 := t.2
  set σ := Real.log ((s : ℝ) / t) with hσdef
  have hσ : 0 ≤ σ := Real.log_div_nonneg_of_le_of_neg hst t.2
  set b := -Real.log (-(t : ℝ)) with hbdef
  have hσexp : Real.exp σ = s / t := Real.exp_log (div_pos_of_neg_of_neg hs0 ht0)
  have hbexp : Real.exp b = (-(t : ℝ))⁻¹ := by
    rw [hbdef, Real.exp_neg, Real.exp_log (neg_pos.mpr ht0)]
  have hs' : ((shrinkerModelTime σ : Iio (0 : ℝ)) : ℝ) = Real.exp b * s := by
    rw [coe_shrinkerModelTime, hσexp, hbexp, inv_mul_eq_div, div_neg]
  have ht' : ((shrinkerBaseTime : Iio (0 : ℝ)) : ℝ) = Real.exp b * t := by
    rw [coe_shrinkerBaseTime, hbexp, inv_mul_eq_div, div_neg, div_self ht0.ne]
  have hexp : b + -σ = -Real.log (-(s : ℝ)) := by
    rw [hbdef, hσdef, ← neg_div_neg_eq,
      Real.log_div (neg_ne_zero.mpr hs0.ne) (neg_ne_zero.mpr ht0.ne)]
    ring
  have hm₁ : Measurable (β := (shrinkerMetricFlow hK).Slice (shrinkerModelTime σ))
      (fun y : (shrinkerMetricFlow hK).Slice s => potentialFlow g₀ f hsol b y) :=
    (potentialFlow g₀ f hsol b).continuous.measurable
  have hm₂ : Measurable (fun z : (shrinkerMetricFlow hK).Slice (shrinkerModelTime σ) =>
      RiemannianSlice.ofManifold g₀ (potentialFlow g₀ f hsol (-σ) z)) :=
    (potentialFlow g₀ f hsol (-σ)).continuous.measurable
  have hfun : (fun y : (shrinkerMetricFlow hK).Slice s => (shrinkerModelSlice hK s y).val) =
      (fun z : (shrinkerMetricFlow hK).Slice (shrinkerModelTime σ) =>
        RiemannianSlice.ofManifold g₀ (potentialFlow g₀ f hsol (-σ) z)) ∘
        (fun y : (shrinkerMetricFlow hK).Slice s => potentialFlow g₀ f hsol b y) := by
    funext y
    exact congrArg (RiemannianSlice.ofManifold g₀)
      ((congrArg (fun a => potentialFlow g₀ f hsol a y) hexp).symm.trans
        (potentialFlow_apply_apply g₀ f hsol b (-σ) y).symm)
  have key := map_potentialFlow_kernel_shrinkerMetricFlow hK b hst (shrinkerModelTime_le hσ) hs'
    ht' x
  exact (congrArg (fun φ => Measure.map φ ((shrinkerMetricFlow hK).kernel s t hst x)) hfun).trans
    ((Measure.map_map hm₂ hm₁).symm.trans (congrArg (Measure.map _) key))

/-- **The explicit metric soliton model of journal Example 3.44.** The flow
`(shrinkerMetricFlow hK, shrinkerPotential hK hnorm)` is modelled on `(M, d_g)`
(`RiemannianSlice g₀`). Its slice maps are `φ_t = Φ_{-log|t|}`, its potential is
`(4π)^{-n/2} e^{-f} dg`, and its model measures are `ν'_{y;σ} = (φ_{-e^σ})_* ν_{(y,-1); -e^σ}`. -/
def shrinkerSolitonModel :
    MetricFlow.SolitonModel isSolitonTimes_Iio (shrinkerMetricFlow hK) (shrinkerPotential hK hnorm)
      (RiemannianSlice g₀) where
  slice := shrinkerModelSlice hK
  potential :=
    haveI := isProbabilityMeasure_shrinkerModel g₀ f hnorm
    ⟨(shrinkerModel g₀ f).map (RiemannianSlice.ofManifold g₀), inferInstance⟩
  map_probability t := by
    have := borelSpace_borelOf M
    have hm₁ : Measurable (potentialFlow g₀ f hsol (Real.log (-(t : ℝ)))) :=
      (potentialFlow g₀ f hsol _).continuous.measurable
    have hm₂ : Measurable (fun x : M =>
        RiemannianSlice.ofManifold g₀ (potentialFlow g₀ f hsol (-Real.log (-(t : ℝ))) x)) :=
      (potentialFlow g₀ f hsol _).continuous.measurable
    have hid : (fun x : M =>
        RiemannianSlice.ofManifold g₀ (potentialFlow g₀ f hsol (-Real.log (-(t : ℝ))) x)) ∘
          potentialFlow g₀ f hsol (Real.log (-(t : ℝ))) = RiemannianSlice.ofManifold g₀ :=
      funext fun x => congrArg (RiemannianSlice.ofManifold g₀)
        (potentialFlow_neg_apply_apply g₀ f hsol _ x)
    have h := congrArg (Measure.map (fun x : M =>
        RiemannianSlice.ofManifold g₀ (potentialFlow g₀ f hsol (-Real.log (-(t : ℝ))) x)))
      (shrinkerPotential_eq_map hK hnorm t)
    rw [Measure.map_map hm₂ hm₁, hid] at h
    exact h
  measure := shrinkerModelMeasure hK
  map_kernel := map_shrinkerModelSlice_kernel hK

/-- The slice maps of the explicit model are `φ_t = Φ_{-log|t|}` (journal Example 3.44). -/
theorem shrinkerSolitonModel_phi (t : Iio (0 : ℝ)) (x : (shrinkerMetricFlow hK).Slice t) :
    (shrinkerSolitonModel hK hnorm).phi t x =
      RiemannianSlice.ofManifold g₀ (potentialFlow g₀ f hsol (-Real.log (-(t : ℝ))) x) :=
  rfl

/-- At the base time `-1` the slice map of the explicit model is the identity of `M`
(journal Example 3.44: `φ_{-1} = id`). -/
theorem shrinkerSolitonModel_phi_base (x : M) :
    (shrinkerSolitonModel hK hnorm).phi shrinkerBaseTime x = RiemannianSlice.ofManifold g₀ x := by
  have h : potentialFlow g₀ f hsol (-Real.log (-(shrinkerBaseTime : ℝ))) x = x := by
    rw [coe_shrinkerBaseTime, neg_neg, Real.log_one, neg_zero, potentialFlow_zero_apply]
  exact congrArg (RiemannianSlice.ofManifold g₀) h

/-- The potential of the explicit model is `(4π)^{-n/2} e^{-f} dg` on `(M, d_g)` (journal
Example 3.44). -/
theorem coe_shrinkerSolitonModel_potential :
    ((shrinkerSolitonModel hK hnorm).potential : Measure (RiemannianSlice g₀)) =
      (shrinkerModel g₀ f).map (RiemannianSlice.ofManifold g₀) :=
  rfl

/-- The model measures of the explicit model are `ν'_{y;σ} = (φ_{-e^σ})_* ν_{(y,-1); -e^σ}`
(journal Example 3.44). -/
theorem coe_shrinkerSolitonModel_measure (σ : ℝ) (hσ : 0 ≤ σ) (y : M) :
    ((shrinkerSolitonModel hK hnorm).measure σ hσ (RiemannianSlice.ofManifold g₀ y) :
      Measure (RiemannianSlice g₀)) =
      ((shrinkerMetricFlow hK).kernel (shrinkerModelTime σ) shrinkerBaseTime
        (shrinkerModelTime_le hσ) y).map
        fun z : (shrinkerMetricFlow hK).Slice (shrinkerModelTime σ) =>
          RiemannianSlice.ofManifold g₀ (potentialFlow g₀ f hsol (-σ) z) :=
  rfl

/-- **The model measures are conjugate heat kernel measures** (journal Example 3.44): for `σ > 0`,
`ν'_{y;σ}(A) = ∫_{Φ_{-σ}⁻¹(A)} K(y, -1; z, -e^σ) dg_{-e^σ}(z)`. -/
theorem shrinkerSolitonModel_measure_apply {σ : ℝ} (hσ : 0 < σ) (y : M)
    {A : Set (RiemannianSlice g₀)} (hA : MeasurableSet A) :
    ((shrinkerSolitonModel hK hnorm).measure σ hσ.le (RiemannianSlice.ofManifold g₀ y) :
      Measure (RiemannianSlice g₀)) A =
      ∫⁻ z in (fun z : M => RiemannianSlice.ofManifold g₀ (potentialFlow g₀ f hsol (-σ) z)) ⁻¹' A,
        ENNReal.ofReal (K y (-1) z (-Real.exp σ))
          ∂(sliceVolume (shrinkerFlow g₀ f hsol) (-Real.exp σ)) := by
  have := borelSpace_borelOf M
  have hm : Measurable (fun z : (shrinkerMetricFlow hK).Slice (shrinkerModelTime σ) =>
      RiemannianSlice.ofManifold g₀ (potentialFlow g₀ f hsol (-σ) z)) :=
    (potentialFlow g₀ f hsol (-σ)).continuous.measurable
  have hlt : shrinkerModelTime σ < shrinkerBaseTime :=
    Subtype.coe_lt_coe.mp (neg_lt_neg (Real.one_lt_exp_iff.mpr hσ))
  exact (Measure.map_apply hm hA).trans
    (evolvingMetricFlowOfSuperRicciFlowOn_kernel_apply _ _ _ _ hlt y _)

/-- **Journal Example 3.44 with the explicit model.** Let `(M, g, f)` be a compact gradient
shrinking soliton normalized by `∫ (4π)^{-n/2} e^{-f} dg = 1`, and assume the heat-kernel
contract for `g_t` on every slab of `(-∞, 0)`. The metric soliton
`(shrinkerMetricFlow hK, shrinkerPotential hK hnorm)` has a model with the following data:
- the carrier is `(M, d_g)` (`RiemannianSlice g₀`);
- the potential is `(4π)^{-n/2} e^{-f} dg`;
- the slice maps are `φ_t = Φ_{-log|t|}`, with `φ_{-1} = id`;
- the model measures are `ν'_{y;σ} = (φ_{-e^σ})_* ν_{(y,-1); -e^σ}`. -/
theorem exists_shrinkerSolitonModel :
    ∃ S : MetricFlow.SolitonModel isSolitonTimes_Iio (shrinkerMetricFlow hK)
        (shrinkerPotential hK hnorm) (RiemannianSlice g₀),
      (S.potential : Measure (RiemannianSlice g₀)) =
        (shrinkerModel g₀ f).map (RiemannianSlice.ofManifold g₀) ∧
      (∀ (t : Iio (0 : ℝ)) (x : (shrinkerMetricFlow hK).Slice t),
        S.phi t x =
          RiemannianSlice.ofManifold g₀ (potentialFlow g₀ f hsol (-Real.log (-(t : ℝ))) x)) ∧
      (∀ x : M, S.phi shrinkerBaseTime x = RiemannianSlice.ofManifold g₀ x) ∧
      ∀ (σ : ℝ) (hσ : 0 ≤ σ) (y : M),
        (S.measure σ hσ (RiemannianSlice.ofManifold g₀ y) : Measure (RiemannianSlice g₀)) =
          ((shrinkerMetricFlow hK).kernel (shrinkerModelTime σ) shrinkerBaseTime
            (shrinkerModelTime_le hσ) y).map
            fun z : (shrinkerMetricFlow hK).Slice (shrinkerModelTime σ) =>
              RiemannianSlice.ofManifold g₀ (potentialFlow g₀ f hsol (-σ) z) :=
  ⟨shrinkerSolitonModel hK hnorm, coe_shrinkerSolitonModel_potential hK hnorm,
    shrinkerSolitonModel_phi hK hnorm, shrinkerSolitonModel_phi_base hK hnorm,
    coe_shrinkerSolitonModel_measure hK hnorm⟩

/-- **Journal Example 3.44, direct proof.** The explicit model shows that
`(shrinkerMetricFlow hK, shrinkerPotential hK hnorm)` is a metric soliton. This proof does not
use `H_n`-concentration or Proposition 3.43. -/
theorem isMetricSoliton_shrinkerPotential_of_shrinkerSolitonModel :
    MetricFlow.IsMetricSoliton (shrinkerMetricFlow hK) (shrinkerPotential hK hnorm) :=
  ⟨isSolitonTimes_Iio, RiemannianSlice g₀, inferInstance, inferInstance, inferInstance,
    ⟨shrinkerSolitonModel hK hnorm⟩⟩

/-- **Journal Example 3.44, the model metric measure space.** Let `S` be any model of the metric
soliton `(shrinkerMetricFlow hK, shrinkerPotential hK hnorm)`, e.g. one behind
`shrinkerFlow_isMetricSoliton_shrinkerPotential`. Then its model space is isometric to `(M, d_g)`
by an isometry carrying its potential to `(4π)^{-n/2} e^{-f} dg`. The isometry is induced by the
identity of `M` on the time-`-1` slice: it maps `φ_{-1}(x)` to `x`. -/
theorem exists_isometryEquiv_shrinkerModel {X : Type v} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (S : MetricFlow.SolitonModel isSolitonTimes_Iio (shrinkerMetricFlow hK)
      (shrinkerPotential hK hnorm) X) :
    ∃ e : X ≃ᵢ RiemannianSlice g₀,
      (∀ x : M, e (S.phi shrinkerBaseTime x) = RiemannianSlice.ofManifold g₀ x) ∧
        (S.potential : Measure X).map e =
          (shrinkerModel g₀ f).map (RiemannianSlice.ofManifold g₀) :=
  ⟨S.isometryEquiv (shrinkerSolitonModel hK hnorm) shrinkerBaseTime,
    fun x => (S.isometryEquiv_phi _ _ x).trans (shrinkerSolitonModel_phi_base hK hnorm x),
    S.map_potential_isometryEquiv (shrinkerSolitonModel hK hnorm) shrinkerBaseTime⟩

end Model

end Bamler.SmoothFlow

end
