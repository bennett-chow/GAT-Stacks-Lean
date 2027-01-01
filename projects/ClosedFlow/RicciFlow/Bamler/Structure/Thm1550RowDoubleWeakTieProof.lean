/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550KernelWeakTranslationChildren
import RicciFlow.Bamler.Structure.ParallelFieldIntegrationByPartsProof
import RicciFlow.Bamler.Structure.LimitRowGlueTransitionTime
import RicciFlow.Geometry.Operator.Gradient.Support

/-! # Theorem 15.50 (iv): the doubly tested pairing with the row kernels converges

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.50
(`Thm_limit_from_strong_splitting`, TeX line 5331), proof, TeX lines 5352–5383. Proof of the
frozen child `Thm1550RowDoubleWeakTieStatement E` (`Thm1550KernelWeakTranslationChildren.lean`).

* `thm1550DWT_continuous_mul`, `thm1550DWT_tendsto_integral_integral`: generic. A continuous
  coefficient `a(q, p)` vanishing off a compact product `Sx × Sy`, kernels continuous at the
  points of `Sx × Sy` and converging uniformly there: the double integrals converge.
* `thm1550RowDoubleWeakTie`: the leaf. The coefficient
  `⟨∇y₁, ∇w⟩(q) v(p) + w(q) ⟨∇y₀, ∇v⟩(p)` vanishes off `supp w × supp v`
  (`tsupport_gradientFun_subset`); the limit kernel is jointly continuous at interior chart times
  (`contMDiffOn_regularPartHeatKernel_chartProd`); for large `k` the row kernels read through the
  slice maps are continuous near the compact (`exhausts`, `slice_smooth` and the smoothness of the
  row heat kernel), and they converge uniformly on it (the kernel tie, on the compact
  `{(c₁(q, s₁), c₀(p, s₀))}` of `ℛ* × ℛ*`, `ℛ_{(a,0)} ⊆ ℛ*` by `limitRowRegularStar`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

/-! ## Generic facts -/

/-- A continuous function vanishing off a closed set `S`, times a function continuous at the
points of `S`, is continuous. -/
theorem thm1550DWT_continuous_mul {X : Type*} [TopologicalSpace X] {a G : X → ℝ} {S : Set X}
    (ha : Continuous a) (ha0 : ∀ x ∉ S, a x = 0) (hS : IsClosed S)
    (hG : ∀ x ∈ S, ContinuousAt G x) : Continuous fun x => a x * G x := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ S
  · exact ha.continuousAt.mul (hG x hx)
  · have hz : (fun y => a y * G y) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hS.isOpen_compl.mem_nhds hx] with y hy
      rw [ha0 y hy, zero_mul]
    exact continuousAt_const.congr hz.symm

/-- **Double integrals against uniformly converging kernels.** Let `a(q, p)` be continuous and
vanish off the compact product `Sx × Sy` of closed sets, and let the kernels `G j` (eventually)
and `G'` be continuous at the points of `Sx × Sy`, with `G j → G'` uniformly there. Then
`∫∫ a G j → ∫∫ a G'`. -/
theorem thm1550DWT_tendsto_integral_integral {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (μ : Measure X) (ν : Measure Y) [IsFiniteMeasureOnCompacts μ]
    [IsFiniteMeasureOnCompacts ν] {a : X → Y → ℝ} (ha : Continuous (Function.uncurry a))
    {Sx : Set X} {Sy : Set Y} (hSx : IsCompact Sx) (hSy : IsCompact Sy) (hSxc : IsClosed Sx)
    (hSyc : IsClosed Sy) (ha0 : ∀ q p, (q, p) ∉ Sx ×ˢ Sy → a q p = 0)
    {G : ℕ → X → Y → ℝ} {G' : X → Y → ℝ}
    (hG : ∀ᶠ j in atTop, ∀ z ∈ Sx ×ˢ Sy, ContinuousAt (Function.uncurry (G j)) z)
    (hG' : ∀ z ∈ Sx ×ˢ Sy, ContinuousAt (Function.uncurry G') z)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ z ∈ Sx ×ˢ Sy, |G j z.1 z.2 - G' z.1 z.2| < ε) :
    Tendsto (fun j => ∫ q, ∫ p, a q p * G j q p ∂ν ∂μ) atTop
      (𝓝 (∫ q, ∫ p, a q p * G' q p ∂ν ∂μ)) := by
  have key : ∀ H : X → Y → ℝ, (∀ z ∈ Sx ×ˢ Sy, ContinuousAt (Function.uncurry H) z) →
      (∀ q, Integrable (fun p => a q p * H q p) ν) ∧
      Integrable (fun q => ∫ p, a q p * H q p ∂ν) μ := by
    intro H hH
    have hc : Continuous fun z : X × Y => a z.1 z.2 * H z.1 z.2 :=
      thm1550DWT_continuous_mul (G := Function.uncurry H) ha (fun z hz => ha0 z.1 z.2 hz)
        (hSxc.prod hSyc) hH
    refine ⟨fun q => ?_, ?_⟩
    · refine (hc.comp (Continuous.prodMk_right q)).integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.intro' hSy hSyc fun p hp => ?_
      simp only [Function.comp_apply]
      rw [ha0 q p fun h => hp h.2, zero_mul]
    · have hI : Continuous fun q => ∫ p, a q p * H q p ∂ν := by
        rw [← continuousOn_univ]
        exact continuousOn_integral_of_compact_support (f := fun q p => a q p * H q p) hSy
          hc.continuousOn fun q p _ hp => by rw [ha0 q p fun h => hp h.2, zero_mul]
      refine hI.integrable_of_hasCompactSupport
        (HasCompactSupport.intro' hSx hSxc fun q hq => ?_)
      simp only [ha0 q _ fun h => hq h.1, zero_mul, integral_zero]
  obtain ⟨B, hB⟩ := (hSx.prod hSy).exists_bound_of_continuousOn ha.continuousOn
  set my : ℝ := ν.real Sy with hmy
  set mx : ℝ := μ.real Sx with hmx
  have hmy0 : 0 ≤ my := measureReal_nonneg
  have hmx0 : 0 ≤ mx := measureReal_nonneg
  rw [Metric.tendsto_nhds]
  intro ε hε
  set P : ℝ := (my + 1) * (mx + 1) with hPdef
  have hP : 0 < P := by positivity
  have hPle : my * mx ≤ P := by nlinarith
  set δ : ℝ := ε / ((|B| + 1) * P) with hδdef
  have hδ : 0 < δ := div_pos hε (by positivity)
  filter_upwards [hG, hu δ hδ] with j hGj huj
  obtain ⟨hi1, hI1⟩ := key _ hGj
  obtain ⟨hi2, hI2⟩ := key _ hG'
  rw [Real.dist_eq, ← integral_sub hI1 hI2]
  have hinner : ∀ q ∈ Sx, ‖(∫ p, a q p * G j q p ∂ν) - ∫ p, a q p * G' q p ∂ν‖ ≤
      |B| * δ * my := by
    intro q hq
    rw [← integral_sub (hi1 q) (hi2 q)]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Sy) fun p hp => by
      simp only [ha0 q p fun h => hp h.2, zero_mul, sub_self]]
    refine norm_setIntegral_le_of_norm_le_const hSy.measure_lt_top fun p hp => ?_
    have h1 : ‖a q p‖ ≤ |B| := (hB (q, p) ⟨hq, hp⟩).trans (le_abs_self B)
    have h2 : ‖G j q p - G' q p‖ ≤ δ := by
      rw [Real.norm_eq_abs]
      exact (huj (q, p) ⟨hq, hp⟩).le
    rw [← mul_sub, norm_mul]
    exact mul_le_mul h1 h2 (norm_nonneg _) (abs_nonneg _)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Sx) fun q hq => by
    simp only [ha0 q _ fun h => hq h.1, zero_mul, integral_zero, sub_self]]
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const hSx.measure_lt_top hinner).trans_lt ?_
  rw [← hmx]
  have hB0 : 0 ≤ |B| := abs_nonneg B
  have hlt : |B| * (my * mx) < (|B| + 1) * P := by nlinarith
  calc |B| * δ * my * mx = δ * (|B| * (my * mx)) := by ring
    _ < δ * ((|B| + 1) * P) := mul_lt_mul_of_pos_left hlt hδ
    _ = ε := by rw [hδdef]; field_simp

/-- `⟨∇y, ∇f⟩` is continuous for smooth `y`, `f`. -/
theorem thm1550DWT_continuous_inner_grad {d : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
    (g : SmoothRiemannianMetric (𝓡 d) N) {y f : N → ℝ}
    (hy : ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ y) (hf : ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ f) :
    Continuous fun p => g.inner p (gradientFun g y p) (gradientFun g f p) := by
  let gy : Cₛ^∞⟮𝓡 d; EuclideanSpace ℝ (Fin d), (TangentSpace (𝓡 d) : N → Type _)⟯ :=
    gradG (I := 𝓡 d) g ⟨y, hy⟩
  refine (tangentSectionAction_contMDiff (I := 𝓡 d) gy hf).continuous.congr fun p => ?_
  exact tangentSectionAction_eq_inner_grad_g (I := 𝓡 d) g ⟨f, hf⟩ gy p

/-- `⟨∇y, ∇f⟩` vanishes off `tsupport f`. -/
theorem thm1550DWT_inner_grad_eq_zero {d : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
    (g : SmoothRiemannianMetric (𝓡 d) N) (y f : N → ℝ) {p : N} (hp : p ∉ tsupport f) :
    g.inner p (gradientFun g y p) (gradientFun g f p) = 0 := by
  rw [RicciFlow.Geometry.Operator.gradientFun_eq_zero_of_notMem_tsupport g hp, map_zero]

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The leaf -/

/-- **`Thm1550RowDoubleWeakTieStatement` holds.** -/
theorem thm1550RowDoubleWeakTie : Thm1550RowDoubleWeakTieStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat D ξ hξ htie c₁ c₀ s₁ s₀ h₁ h₀ h01
    hpts₁ hpts₀ y₁ w y₀ v hy₁ hy₀ hw hwc hv hvc
  have : BorelSpace c₀.Carrier := ⟨rfl⟩
  have : BorelSpace c₁.Carrier := ⟨rfl⟩
  have : IsFiniteMeasureOnCompacts
      (riemannianVolumeMeasure (𝓡 c₀.dim) c₀.Carrier (c₀.metric s₀)) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  have : IsFiniteMeasureOnCompacts
      (riemannianVolumeMeasure (𝓡 c₁.dim) c₁.Carrier (c₁.metric s₁)) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  have hRt : R.times = Iic 0 := hZ.2.1
  have hRo : R.times.OrdConnected := by rw [hRt]; exact ordConnected_Iic
  have hRl : ∀ t ∈ R.times, ∃ s ∈ R.times, s < t := by
    rw [hRt]
    exact fun t ht => ⟨t - 1, by simp only [mem_Iic] at ht ⊢; linarith, by linarith⟩
  have h0 : (0 : ℝ) ∈ R.times := by rw [hRt]; exact mem_Iic.2 le_rfl
  have hstar := thm1550Reg_subset_limitRowStar (limitRowRegularStar E) hlim hZ hS hI hIn hcompat
  have hxc : Continuous fun q : c₁.Carrier => c₁.toSpaceTime (q, ⟨s₁, h₁⟩) :=
    c₁.isOpenEmbedding_toSpaceTime.continuous.comp (Continuous.prodMk_left _)
  have hyc : Continuous fun p : c₀.Carrier => c₀.toSpaceTime (p, ⟨s₀, h₀⟩) :=
    c₀.isOpenEmbedding_toSpaceTime.continuous.comp (Continuous.prodMk_left _)
  -- the coefficient
  set A₁ : c₁.Carrier → ℝ := fun q => (c₁.metric s₁).inner q
    (gradientFun (c₁.metric s₁) y₁ q) (gradientFun (c₁.metric s₁) w q) with hA₁
  set B₀ : c₀.Carrier → ℝ := fun p => (c₀.metric s₀).inner p
    (gradientFun (c₀.metric s₀) y₀ p) (gradientFun (c₀.metric s₀) v p) with hB₀
  have hA₁c : Continuous A₁ := thm1550DWT_continuous_inner_grad _ hy₁ hw
  have hB₀c : Continuous B₀ := thm1550DWT_continuous_inner_grad _ hy₀ hv
  set co : c₁.Carrier → c₀.Carrier → ℝ := fun q p => A₁ q * v p + w q * B₀ p with hco
  have hcoc : Continuous (Function.uncurry co) :=
    ((hA₁c.comp continuous_fst).mul (hv.continuous.comp continuous_snd)).add
      ((hw.continuous.comp continuous_fst).mul (hB₀c.comp continuous_snd))
  have hco0 : ∀ q p, (q, p) ∉ tsupport w ×ˢ tsupport v → co q p = 0 := by
    intro q p hqp
    simp only [mem_prod, not_and_or] at hqp
    rcases hqp with hq | hp
    · simp only [hco, hA₁, thm1550DWT_inner_grad_eq_zero _ y₁ w hq,
        image_eq_zero_of_notMem_tsupport hq, zero_mul, add_zero]
    · simp only [hco, hB₀, thm1550DWT_inner_grad_eq_zero _ y₀ v hp,
        image_eq_zero_of_notMem_tsupport hp, mul_zero, add_zero]
  -- the compact of pairs
  let Kc : Set (R.flow.SpaceTime × R.flow.SpaceTime) :=
    (fun z : c₁.Carrier × c₀.Carrier =>
      (c₁.toSpaceTime (z.1, ⟨s₁, h₁⟩), c₀.toSpaceTime (z.2, ⟨s₀, h₀⟩))) ''
      (tsupport w ×ˢ tsupport v)
  have hKc : IsCompact Kc :=
    (hwc.isCompact.prod hvc.isCompact).image ((hxc.comp continuous_fst).prodMk
      (hyc.comp continuous_snd))
  have hKs : ∀ z ∈ Kc, z.1 ∈ limitRowStar Z φ R C M a hI hIn hcompat ∧
      z.2 ∈ limitRowStar Z φ R C M a hI hIn hcompat ∧ (z.2.time : ℝ) < z.1.time := by
    rintro _ ⟨⟨q, p⟩, -, rfl⟩
    exact ⟨hstar (hpts₁ q), hstar (hpts₀ p), h01⟩
  -- the slices of the two supports lie eventually in the domains
  have hW₁ : ∀ᶠ j in atTop, (fun q => c₁.toSpaceTime (q, ⟨s₁, h₁⟩)) '' tsupport w ⊆
      D.domain (ξ j) :=
    hξ.tendsto_atTop.eventually (D.exhausts _ (hwc.isCompact.image hxc)
      (by rintro _ ⟨q, -, rfl⟩; exact hstar (hpts₁ q)))
  have hW₀ : ∀ᶠ j in atTop, (fun p => c₀.toSpaceTime (p, ⟨s₀, h₀⟩)) '' tsupport v ⊆
      D.domain (ξ j) :=
    hξ.tendsto_atTop.eventually (D.exhausts _ (hvc.isCompact.image hyc)
      (by rintro _ ⟨p, -, rfl⟩; exact hstar (hpts₀ p)))
  -- the row kernels are eventually continuous at the compact
  have hGrow : ∀ᶠ j in atTop, ∀ z ∈ tsupport w ×ˢ tsupport v,
      ContinuousAt (Function.uncurry (thm1550RowChartKernel D (ξ j) h₁ h₀)) z := by
    filter_upwards [hW₁, hW₀, lrgt_eventually_shiftStart_lt hlt hξ] with j hj₁ hj₀ hk z hz
    set Zk := Z (φ (ξ j))
    rw [LimitRow.shiftStart_eq] at hk
    have has₀ : a < s₀ := (hpts₀ z.2).2.1
    have hs₁0 : s₁ < 0 := (hpts₁ z.1).2.2
    have e1 : splittingStart Zk.T Zk.tolerance 1 ≤ Zk.T + s₀ := by linarith
    have e2 : Zk.T + s₀ < Zk.T + s₁ := by linarith
    have e3 : Zk.T + s₁ ≤ Zk.T := by linarith
    have hKcont : Continuous fun xy : Zk.M × Zk.M => Zk.K xy.1 (Zk.T + s₁) xy.2 (Zk.T + s₀) :=
      Zk.heatKernel.smooth.continuousOn.comp_continuous
        (f := fun xy : Zk.M × Zk.M => ((Zk.T + s₁, xy.1), (Zk.T + s₀, xy.2)))
        (by fun_prop) (fun _ => ⟨e1, e2, e3⟩)
    have hU₁ : IsOpen {q | c₁.toSpaceTime (q, ⟨s₁, h₁⟩) ∈ D.domain (ξ j)} :=
      (D.domain_open _).preimage hxc
    have hU₀ : IsOpen {p | c₀.toSpaceTime (p, ⟨s₀, h₀⟩) ∈ D.domain (ξ j)} :=
      (D.domain_open _).preimage hyc
    have hm₁ : ContinuousAt (thm1550SliceMap D (ξ j) c₁ h₁) z.1 :=
      (D.slice_smooth c₁ (ξ j) s₁ h₁).continuousOn.continuousAt
        (hU₁.mem_nhds (hj₁ ⟨z.1, hz.1, rfl⟩))
    have hm₀ : ContinuousAt (thm1550SliceMap D (ξ j) c₀ h₀) z.2 :=
      (D.slice_smooth c₀ (ξ j) s₀ h₀).continuousOn.continuousAt
        (hU₀.mem_nhds (hj₀ ⟨z.2, hz.2, rfl⟩))
    exact hKcont.continuousAt.comp
      ((hm₁.comp continuousAt_fst).prodMk (hm₀.comp continuousAt_snd))
  -- the limit kernel is continuous at the compact
  have hGlim : ∀ z ∈ tsupport w ×ˢ tsupport v, ContinuousAt (Function.uncurry
      (fun q p => R.flow.regularPartHeatKernel (c₁.toSpaceTime (q, ⟨s₁, h₁⟩))
        (c₀.toSpaceTime (p, ⟨s₀, h₀⟩)))) z := by
    intro z _
    have hi₁ := thm1550Reg_mem_interior_times hRt c₁ h₁ z.1 (hpts₁ z.1)
    have hi₀ := thm1550Reg_mem_interior_times hRt c₀ h₀ z.2 (hpts₀ z.2)
    have hO₁ : s₁ ∈ c₁.openTimes :=
      ⟨h₁, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hi₁)⟩
    have hO₀ : s₀ ∈ c₀.openTimes :=
      ⟨h₀, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hi₀)⟩
    have hs₁0 : s₁ < 0 := (hpts₁ z.1).2.2
    have hj := contMDiffOn_regularPartHeatKernel_chartProd hRo hRl c₁ c₀ h0
    have hι : Continuous fun z : c₁.Carrier × c₀.Carrier => ((s₁, z.1), (s₀, z.2)) :=
      (continuous_const.prodMk continuous_fst).prodMk (continuous_const.prodMk continuous_snd)
    have hΨ := hj.continuousOn.comp_continuous hι fun _ => ⟨hO₁, hO₀, h01, hs₁0⟩
    simp only [Function.comp_def, c₁.chartValue_of_mem _ h₁, c₀.chartValue_of_mem _ h₀] at hΨ
    exact hΨ.continuousAt
  -- uniform convergence on the compact (the kernel tie)
  have hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ z ∈ tsupport w ×ˢ tsupport v,
      |thm1550RowChartKernel D (ξ j) h₁ h₀ z.1 z.2 -
        R.flow.regularPartHeatKernel (c₁.toSpaceTime (z.1, ⟨s₁, h₁⟩))
          (c₀.toSpaceTime (z.2, ⟨s₀, h₀⟩))| < ε := by
    intro ε hε
    filter_upwards [hξ.tendsto_atTop.eventually (htie Kc hKc hKs ε hε)] with j hj z hz
    exact hj _ ⟨z, hz, rfl⟩
  exact thm1550DWT_tendsto_integral_integral _ _ (a := co) hcoc hwc.isCompact hvc.isCompact
    (isClosed_tsupport _) (isClosed_tsupport _) hco0 hGrow hGlim hu

end RicciFlow.Bamler.Structure
