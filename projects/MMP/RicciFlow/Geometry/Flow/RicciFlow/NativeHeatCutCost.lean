/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeBoundedComparison
import RicciFlow.Geometry.Flow.RicciFlow.NativeForwardGluing

/-! # Comparing bounded heat paths by a compact Laplacian cost -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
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
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

open DifferentialGeometry.Integral.DivergenceTheorem

open DifferentialGeometry.Geometry.Connection


/-- The comparison solution only needs continuity at the initial trace.
Neither path needs a spatial boundary condition on the test support. -/
def nativeHeatComparisonPath {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (c T B : ℝ) (v : ℝ → M → ℝ) : Prop :=
  let g := fun t => S.family.metric (c - T + t)
  ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (fun p : ℝ × M => v p.1 p.2)
    (Ioo 0 T ×ˢ univ) ∧
    ∀ t ∈ Ioo 0 T, ContMDiff I 𝓘(ℝ) ∞ (v t) ∧
      ∀ x, |v t x| ≤ B ∧ HasDerivAt (fun r => v r x)
        (laplacian (LeviCivita (g t)) (g t) (v t) x) t

/-- Local square comparison in elapsed time using the reference L² trace
of the first path and the continuous initial value of the second. -/
def nativeHeatCutCostContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (c T : ℝ) (hT : 0 < T), Icc (c - T) c ⊆ D.regular →
    ∀ (B K A : ℝ) (w v : ℝ → M → ℝ) (χ : C^∞⟮I, M; ℝ⟯),
    let g := fun t => S.family.metric (c - T + t)
    let m := fun t => riemannianVolumeMeasure I M (g t)
    let μ := riemannianVolumeMeasure I M (S.family.metric c)
    0 ≤ K → 0 ≤ A → HasCompactSupport χ → (∀ x, χ x ∈ Icc (0 : ℝ) 1) →
    nativeHeatComparisonPath S c T B w → nativeHeatComparisonPath S c T B v →
    ContinuousOn (fun p : ℝ × M => v p.1 p.2) (Ico 0 T ×ˢ univ) →
    (∃ u : Icc (0 : ℝ) T → Lp ℝ 2 μ, Continuous u ∧
      (u ⟨0, le_rfl, hT.le⟩ : M → ℝ) =ᵐ[μ] v 0 ∧
      ∀ t ∈ Ioo 0 T, w t =ᵐ[μ] u (projIcc 0 T hT.le t)) →
    (∀ t ∈ Ioo 0 T, (∀ x, -K ≤ metricScalarAt (g t) x) ∧
      (∫ x, |ΔG (g t) χ x| ∂m t) ≤ A) →
    ∀ b ∈ Ioo 0 T,
      Real.exp (-K * b) * (∫ x, χ x * (w b x - v b x) ^ 2 ∂m b) ≤ b * ((2 * B) ^ 2 * A)

open private cutRate from RicciFlow.Geometry.Flow.RicciFlow.NativeSlabComparison
open private cut_upper from RicciFlow.Geometry.Flow.RicciFlow.NativeBoundedComparison
open private energy_ftc from RicciFlow.Geometry.Flow.RicciFlow.NativeScalarAction
open private scalar_square from RicciFlow.Geometry.Flow.RicciFlow.NativeRowDissipation

omit [I.Boundaryless] in
private lemma trace_cost {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {s b K C : ℝ} (hsb : s < b) (hk : 0 ≤ K) (hc : 0 ≤ C)
    {J : Set ℝ} (ho : IsOpen J) (hj : J ⊆ D.regular)
    (hm : Ioc s b ⊆ J) (V : ℝ → C^∞⟮I, M; ℝ⟯)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => V p.1 p.2) (J ×ˢ (univ : Set M)))
    (χ : C^∞⟮I, M; ℝ⟯) (hs : HasCompactSupport χ) :
    let μ := fun t => riemannianVolumeMeasure I M (S.family.metric t)
    Tendsto (fun t => ∫ x, χ x * V t x ∂μ t) (𝓝[>] s) (𝓝 0) →
    (∀ t ∈ Ioc s b, (∫ x, cutRate (S.family.metric t) V χ K t x ∂μ t) ≤ C) →
    Real.exp (-K * (b - s)) * (∫ x, χ x * V b x ∂μ b) ≤ (b - s) * C := by
  intro μ hf h
  let F := fun t => ∫ x, χ x * V t x ∂μ t
  have ht : Tendsto (fun a => b - a) (𝓝[>] s) (𝓝 (b - s)) :=
    tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)
  have hl := ((ht.const_mul (-K)).rexp.mul_const (F b)).sub hf
  rw [sub_zero] at hl
  apply le_of_tendsto_of_tendsto hl (ht.mul_const C)
  filter_upwards [Ioo_mem_nhdsGT hsb] with a ha
  have hr (r : ℝ) (h' : r ∈ Icc 0 (b - a)) : a + r ∈ Ioc s b :=
    ⟨ha.1.trans_le (le_add_of_nonneg_right h'.1), by linarith [h'.2]⟩
  obtain ⟨hi, heq⟩ := energy_ftc S hS ho hj V hu K (a := a) (sub_pos.mpr ha.2)
    (fun r h' => hm (hr r h')) χ hs
  have hh := integral_mono_ae hi (integrable_const C) (by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := b - a))]
      with r h'
    refine le_trans (mul_le_mul_of_nonneg_left (h _ (hr r h')) (Real.exp_pos _).le) ?_
    exact mul_le_of_le_one_left hc (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) h'.1)))
  rw [heq, integral_const, timeMeasure_real_univ (sub_pos.mpr ha.2).le, smul_eq_mul] at hh
  simpa only [add_sub_cancel, add_zero] using hh

omit [I.Boundaryless] in
private lemma trace_majorant (q g : SmoothRiemannianMetric I M)
    (χ : C^∞⟮I, M; ℝ⟯) (hs : HasCompactSupport χ) (hp : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    {C : ℝ} (hc : 0 ≤ C) (hd : ∀ x ∈ tsupport (χ : M → ℝ), riemannianVolumeDensity q g x ≤ C)
    {w v z : M → ℝ} (hw : Continuous w) (hv : Continuous v) (hz : Continuous z)
    (p : Lp ℝ 2 (riemannianVolumeMeasure I M q))
    (he : (fun x => w x - z x) =ᵐ[riemannianVolumeMeasure I M q] p) :
    (∫ x, χ x * (w x - v x) ^ 2 ∂riemannianVolumeMeasure I M g) ≤
      2 * C * ‖p‖ ^ 2 + 2 * ∫ x, χ x * (z x - v x) ^ 2 ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M q
  have hi (f : M → ℝ) (h : Continuous f) :
      Integrable (fun x => riemannianVolumeDensity q g x • (χ x * f x)) μ :=
    (integrable_riemannianVolumeMeasure_iff q g _).mp
      (Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
        (χ.contMDiff.continuous.mul h) hs.mul_right)
  have h₁ := hi (fun x => (w x - v x) ^ 2) ((hw.sub hv).pow 2)
  have h₂ := hi (fun x => (z x - v x) ^ 2) ((hz.sub hv).pow 2)
  have h₃ := (memLp_two_iff_integrable_sq_norm (Lp.memLp p).aestronglyMeasurable).mp
    (Lp.memLp p)
  have hn : ‖p‖ ^ 2 = ∫ x, ‖p x‖ ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun x => real_inner_self_eq_norm_sq (p x))
  rw [integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul q g,
    integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul q g, hn,
    ← integral_const_mul, ← integral_const_mul,
    ← integral_add (h₃.const_mul _) (h₂.const_mul _)]
  refine integral_mono_ae h₁ ((h₃.const_mul _).add (h₂.const_mul _)) ?_
  filter_upwards [he] with x hx
  simp only [smul_eq_mul, ← hx, Real.norm_eq_abs, sq_abs]
  let r := riemannianVolumeDensity q g x
  have hr : 0 ≤ r := (riemannianVolumeDensity_pos q g x).le
  have hb : r * χ x ≤ C := by
    by_cases hx' : x ∈ tsupport (χ : M → ℝ)
    · exact (mul_le_of_le_one_right hr (hp x).2).trans (hd x hx')
    · rw [image_eq_zero_of_notMem_tsupport hx', mul_zero]
      exact hc
  have ha : (w x - v x) ^ 2 ≤ 2 * (w x - z x) ^ 2 + 2 * (z x - v x) ^ 2 := by
    nlinarith only [sq_nonneg (w x - 2 * z x + v x)]
  have h₄ := mul_le_mul_of_nonneg_left ha (mul_nonneg hr (hp x).1)
  have h₅ := mul_le_mul_of_nonneg_right hb (sq_nonneg (w x - z x))
  unfold r at h₄ h₅
  linarith only [h₄, h₅]

omit [I.Boundaryless] in
private lemma local_trace {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {s c T : ℝ} (hT : 0 < T) (hsT : s + T = c)
    (hr : Icc s c ⊆ D.regular) {w v : ℝ → M → ℝ}
    (hw : ∀ t ∈ Ioo 0 T, Continuous (w t))
    (hv : ContinuousOn (fun p : ℝ × M => v p.1 p.2) (Ico 0 T ×ˢ univ))
    (χ : C^∞⟮I, M; ℝ⟯) (hs : HasCompactSupport χ) (hp : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (u : Icc (0 : ℝ) T → Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric c)))
    (hu : Continuous u) (hz : (u ⟨0, le_rfl, hT.le⟩ : M → ℝ)
      =ᵐ[riemannianVolumeMeasure I M (S.family.metric c)] v 0)
    (he : ∀ t ∈ Ioo 0 T, w t =ᵐ[riemannianVolumeMeasure I M (S.family.metric c)]
      u (projIcc 0 T hT.le t)) :
    let m := fun t => riemannianVolumeMeasure I M (S.family.metric t)
    Tendsto (fun r => ∫ x, χ x * (w (r - s) x - v (r - s) x) ^ 2 ∂m r) (𝓝[>] s) (𝓝 0) := by
  intro m
  let q := S.family.metric c
  let b := s + T / 2
  have hsb : s < b := lt_add_of_pos_right _ (half_pos hT)
  have hbc : b < c := by unfold b; linarith
  have hd : ContinuousOn (fun p : ℝ × M => riemannianVolumeDensity q (S.family.metric p.1) p.2)
      (Icc s c ×ˢ tsupport (χ : M → ℝ)) :=
    (riemannianVolumeDensity_family_continuousOn q S.family.metric fun α i j =>
      (hS.smoothMetric.chartGramMatrix_contDiffOn (G := S.family) hr α i j).continuousOn).mono
      (prod_mono Subset.rfl (subset_univ _))
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hs).exists_bound_of_continuousOn hd
  have hv' (t : ℝ) (ht : t ∈ Ico 0 T) : Continuous (v t) :=
    hv.comp_continuous (f := fun x => (t, x)) (continuous_const.prodMk continuous_id)
      (fun x => ⟨ht, mem_univ x⟩)
  have h₀ := hv' 0 ⟨le_rfl, hT⟩
  let Y := fun r => ∫ x, χ x * (v 0 x - v (r - s) x) ^ 2 ∂m r
  have hc : ContinuousOn Y (Icc s b) := by
    have ha : ContinuousOn (fun p : ℝ × M => v (p.1 - s) p.2) (Icc s b ×ˢ univ) := by
      refine hv.comp (f := fun p : ℝ × M => (p.1 - s, p.2))
        (((continuous_fst.sub continuous_const).prodMk continuous_snd).continuousOn) ?_
      exact fun p h => ⟨⟨sub_nonneg.mpr h.1.1, by linarith [h.1.2]⟩, h.2⟩
    refine continuousOn_integral_riemannianVolumeMeasure_of_compact_support S.family.metric
      (fun α i j => (hS.smoothMetric.chartGramMatrix_contDiffOn (G := S.family)
        (Icc_subset_Icc_right hbc.le |>.trans hr) α i j).continuousOn)
      (fun r x => χ x * (v 0 x - v (r - s) x) ^ 2) ?_ (K := tsupport χ) hs ?_
    · exact (χ.contMDiff.continuous.comp continuous_snd).continuousOn.mul
        (((h₀.comp continuous_snd).continuousOn.sub ha).pow 2)
    · exact fun _ _ x hx => by rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have hy : Tendsto Y (𝓝[>] s) (𝓝 0) := by
    have h := (hc s (left_mem_Icc.mpr hsb.le)).mono Ioo_subset_Icc_self
    rw [← nhdsWithin_Ioo_eq_nhdsGT hsb, ← show Y s = 0 by simp [Y]]
    exact h
  let p := fun r => u (projIcc 0 T hT.le (r - s)) - u ⟨0, le_rfl, hT.le⟩
  have hc' : Continuous p :=
    (hu.comp (continuous_projIcc.comp (continuous_id.sub continuous_const))).sub continuous_const
  have hl := ((hc'.norm.pow 2).continuousWithinAt (x := s) (s := Ioi s)).tendsto
  have he' : p s = 0 := by
    simp only [p, sub_self, projIcc_of_mem hT.le (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT.le⟩)]
  have hlim := (hl.const_mul (2 * |C|)).add (hy.const_mul 2)
  simp only [Pi.pow_apply, he', norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    mul_zero, add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · exact Eventually.of_forall fun r =>
      integral_nonneg fun x => mul_nonneg (hp x).1 (sq_nonneg _)
  filter_upwards [Ioo_mem_nhdsGT hsb] with r h
  have ht : r - s ∈ Ioo 0 T := ⟨sub_pos.mpr h.1, by linarith [h.2]⟩
  refine trace_majorant q _ χ hs hp (abs_nonneg C) ?_ (hw _ ht)
    (hv' _ ⟨ht.1.le, ht.2⟩) h₀ (p r) ?_
  · intro x hx
    exact (le_abs_self _).trans ((hC (r, x)
      ⟨⟨h.1.le, h.2.le.trans hbc.le⟩, hx⟩).trans (le_abs_self C))
  · filter_upwards [he _ ht, hz, Lp.coeFn_sub (u (projIcc 0 T hT.le (r - s)))
      (u ⟨0, le_rfl, hT.le⟩)] with x hx hz' hd'
    exact (congrArg₂ (· - ·) hx hz'.symm).trans hd'.symm

omit [SigmaCompactSpace M] in
private lemma difference_field {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) {c T B : ℝ} {w v : ℝ → M → ℝ}
    (hw : nativeHeatComparisonPath S c T B w) (hv : nativeHeatComparisonPath S c T B v) :
    let s := c - T
    let J := Ioo s c
    ∃ d : ℝ → C^∞⟮I, M; ℝ⟯,
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (fun p : ℝ × M => d p.1 p.2) (J ×ˢ univ) ∧
      ∀ t ∈ J, ∀ x, d t x = w (t - s) x - v (t - s) x ∧ |d t x| ≤ 2 * B ∧
        HasDerivAt (fun r => d r x) (ΔG (S.family.metric t) (d t) x) t := by
  classical
  intro s J
  have ht (t) (h : t ∈ J) : t - s ∈ Ioo 0 T :=
    ⟨sub_pos.mpr h.1, by unfold s; linarith [h.2]⟩
  let d : ℝ → C^∞⟮I, M; ℝ⟯ := fun t =>
    if h : t ∈ J then
      ⟨fun x => w (t - s) x - v (t - s) x,
        (hw.2 _ (ht t h)).1.sub (hv.2 _ (ht t h)).1⟩
    else 0
  have he (t) (h : t ∈ J) : ⇑(d t) = fun x => w (t - s) x - v (t - s) x := by
    have e : d t = ⟨fun x => w (t - s) x - v (t - s) x,
        (hw.2 _ (ht t h)).1.sub (hv.2 _ (ht t h)).1⟩ := dite_eq_left h
    rw [e]
    rfl
  refine ⟨d, ?_, fun t h x => ⟨congrFun (he t h) x, ?_, ?_⟩⟩
  · have hr : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
        (fun p : ℝ × M => (p.1 - s, p.2)) :=
      (contMDiff_fst.sub contMDiff_const).prodMk contMDiff_snd
    have hm : MapsTo (fun p : ℝ × M => (p.1 - s, p.2)) (J ×ˢ univ) (Ioo 0 T ×ˢ univ) :=
      fun _ h => ⟨ht _ h.1, h.2⟩
    exact ((hw.1.sub hv.1).comp hr.contMDiffOn hm).congr fun p h => congrFun (he _ h.1) _
  · rw [he t h, two_mul]
    exact (abs_sub _ _).trans
      (add_le_add ((hw.2 _ (ht t h)).2 x).1 ((hv.2 _ (ht t h)).2 x).1)
  · have h₁ := ((hw.2 _ (ht t h)).2 x).2
    have h₂ := ((hv.2 _ (ht t h)).2 x).2
    have h₃ := (h₁.sub h₂).scomp t ((hasDerivAt_id' t).sub_const s)
    have hg : S.family.metric (c - T + (t - s)) = S.family.metric t := by
      change S.family.metric (s + (t - s)) = _
      rw [add_sub_cancel]
    have hl : laplacian (LeviCivita (S.family.metric t)) (S.family.metric t) (d t) x =
        ΔG (S.family.metric t) (d t) x := laplacian_levi_eq _ (d t).contMDiff x
    rw [← hl, he t h, laplacian_sub_at_of_contMDiffAt _ _
      ((hw.2 _ (ht t h)).1 x) ((hv.2 _ (ht t h)).1 x)]
    apply HasDerivAt.congr_of_eventuallyEq _ (show (fun r => d r x) =ᶠ[𝓝 t]
      (fun r => w (r - s) x - v (r - s) x) from
      (isOpen_Ioo.eventually_mem h).mono fun r hr => congrFun (he r hr) _)
    simp only [Function.comp_def, one_smul, hg, Pi.sub_apply] at h₃
    exact h₃

omit [T2Space M] [SigmaCompactSpace M] in
private lemma square_rate (g : SmoothRiemannianMetric I M)
    (d : ℝ → C^∞⟮I, M; ℝ⟯) {t : ℝ} {x : M}
    (h : HasDerivAt (fun r => d r x) (ΔG g (d t) x) t) :
    deriv (fun r => (d r * d r : C^∞⟮I, M; ℝ⟯) x) t ≤ ΔG g (d t * d t) x := by
  change deriv ((fun r => d r x) * fun r => d r x) t ≤ _
  rw [(h.mul h).deriv, scalar_square]
  linarith only [metric_inner_self_nonneg g x (gradFun g (d t) x)]

/-- The heat equation is used only after the common initial clock.
The cutoff is fixed while the lower integration endpoint tends to zero. -/
theorem native_heat_cut_cost {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) :
    nativeHeatCutCostContract S := by
  intro hS c T hT hr B K A w v χ g m μ hk ha hs hp hw hv hvc h₀ hc b hb
  obtain ⟨u, hu, hz, he⟩ := h₀
  obtain ⟨d, hd, hh⟩ := difference_field S hw hv
  let s := c - T
  have hsb : s < s + b := lt_add_of_pos_right _ hb.1
  have hbc : s + b < c := by unfold s; linarith [hb.2]
  have hj : Ioc s (s + b) ⊆ Ioo s c := Ioc_subset_Ioo_right hbc
  let F := fun t => d t * d t
  have hF (t) (ht : t ∈ Ioo s c) (x) :
      F t x = (w (t - s) x - v (t - s) x) ^ 2 := by
    change d t x * d t x = _
    rw [(hh t ht x).1, sq]
  have ht₀ := local_trace S hS hT (sub_add_cancel c T) hr
    (w := w) (fun t ht => (hw.2 t ht).1.continuous) hvc χ hs hp u hu hz he
  have H : Real.exp (-K * (s + b - s)) *
      (∫ x, χ x * F (s + b) x ∂m b) ≤ (s + b - s) * ((2 * B) ^ 2 * A) := by
    refine trace_cost S hS hsb hk (mul_nonneg (sq_nonneg _) ha) isOpen_Ioo
      (Ioo_subset_Icc_self.trans hr) hj F (hd.mul hd) χ hs ?_ ?_
    · apply ht₀.congr'
      filter_upwards [Ioo_mem_nhdsGT (hsb.trans hbc)] with t ht
      exact integral_congr_ae (ae_of_all _ fun x => (congrArg (χ x * ·) (hF t ht x)).symm)
    intro t ht
    have hi : t - s ∈ Ioo 0 T :=
      ⟨sub_pos.mpr ht.1, by have h := ht.2.trans_lt hbc; unfold s; linarith⟩
    have hg : g (t - s) = S.family.metric t :=
      congrArg S.family.metric (add_sub_cancel s t)
    obtain ⟨hk', ha'⟩ := hc _ hi
    unfold m at ha'
    rw [hg] at hk' ha'
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ha' (sq_nonneg (2 * B)))
    refine cut_upper S hS isOpen_Ioo (Ioo_subset_Icc_self.trans hr) F (hd.mul hd) χ hs
      (fun x => (hp x).1) (hj ht) hk' (fun x => mul_self_nonneg _) ?_ ?_
    · intro x
      change d t x * d t x ≤ _
      rw [← sq]
      exact sq_le_sq.mpr ((hh t (hj ht) x).2.1.trans (le_abs_self _))
    exact fun x => square_rate _ d (hh t (hj ht) x).2.2
  have hFb : ⇑(F (s + b)) = (fun x => (w b x - v b x) ^ 2) := by
    funext x
    simpa only [add_sub_cancel_left] using hF _ ⟨hsb, hbc⟩ x
  simp only [add_sub_cancel_left, hFb] at H
  exact H

end DifferentialGeometry.PDE.RicciFlow
end
