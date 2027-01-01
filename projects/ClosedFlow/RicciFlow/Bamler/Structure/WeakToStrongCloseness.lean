/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakToStrongClosenessStatement
import RicciFlow.Bamler.Structure.WeakToStrongClosenessEstimate
import RicciFlow.Bamler.Structure.StrongSplittingUnitParameters
import RicciFlow.Bamler.Structure.StrongSplittingMonotonicity
import RicciFlow.Analysis.Calculus.SmoothTruncation

/-! # Weak-to-strong splitting with spacetime closeness

Bamler III, arXiv:2009.03243v2, `Prop_weak_splitting_map_to_splitting_map`, with
the closeness display `eq_yi_prime_yi_closeness` in its spacetime form
(`Prop121ClosenessStatement`). The strong map is the truncate-and-evolve
construction of `exists_strongSplittingMap_of_weak_of_truncation_budget`; its
closeness is `weakToStrong_construction_closeness`. The threshold is chosen so
that the truncation error is small against the band length, not only against
the strongness budget.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

universe uE uH uM

section Construction

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] in
/-- A nonnegative continuous spacetime integrand: its extended integral over a
subwindow is at most the real integral over the band. -/
private theorem lintegral_window_le_ofReal
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b) (p : M)
    {W : Set ℝ} (hW : W ⊆ Icc s d) (F : ℝ → M → ℝ)
    (hF : ContinuousOn (Function.uncurry F) (Icc s d ×ˢ univ)) (hF0 : ∀ t x, 0 ≤ F t x) :
    (∫⁻ t in W, ∫⁻ x, ENNReal.ofReal (F t x) ∂conjugateKernelMeasure g K T p t) ≤
      ENNReal.ofReal (∫ t in s..d, ∫ x, F t x ∂conjugateKernelMeasure g K T p t) := by
  have hJ : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hFi (t : ℝ) (ht : t ∈ Icc s d) :
      Integrable (F t) (conjugateKernelMeasure g K T p t) := by
    let := hK.isProbabilityMeasure_conjugate (hJ ht).1 (hJ ht).2 hTb p
    have hc : Continuous (F t) := continuousOn_univ.mp (ContinuousOn.uncurry_left t ht hF)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi := (hK.continuousOn_conjugate_moving_integral hg
    (has.trans_lt (hsd.trans_lt hdT)) hTb p hJ F hF).integrableOn_Icc (μ := volume)
  calc
    _ ≤ ∫⁻ t in Icc s d, ∫⁻ x, ENNReal.ofReal (F t x) ∂conjugateKernelMeasure g K T p t :=
      lintegral_mono_set hW
    _ = ∫⁻ t in Icc s d,
        ENNReal.ofReal (∫ x, F t x ∂conjugateKernelMeasure g K T p t) := by
      apply setLIntegral_congr_fun measurableSet_Icc
      intro t ht
      exact (ofReal_integral_eq_lintegral_ofReal (hFi t ht)
        (Filter.Eventually.of_forall (hF0 t))).symm
    _ = ENNReal.ofReal (∫ t in Icc s d, ∫ x, F t x ∂conjugateKernelMeasure g K T p t) :=
      (ofReal_integral_eq_lintegral_ofReal hi
        (Filter.Eventually.of_forall (fun t => integral_nonneg (hF0 t)))).symm
    _ = _ := by
      rw [intervalIntegral.integral_of_le hsd, integral_Icc_eq_integral_Ioc]

/-- The closeness display for the construction, in the extended-integral form of
`Prop121ClosenessStatement`, on the window of any `ε' ≥ ε`, after any constant
translation `c` of the strong coordinates. -/
theorem weakToStrong_construction_lintegral_closeness
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b T ε ε' δ Z C r : ℝ} {k : ℕ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hε : 0 < ε) (hεhalf : ε < 1 / 2) (hεε' : ε ≤ ε') (hδ : 0 < δ)
    (hδε : δ ≤ ε / 2) (hδhalf : δ ≤ 1 / 2) (hr : 0 < r)
    (hSR : ∀ q ∈ Ioo (splittingStart T δ r) T, ∀ (x : M) (V : TangentSpace I x),
      -2 * ricciTensor (g q) x V V ≤ deriv (fun t => (g t).inner x V V) q)
    {p : M} {y : Fin k → ℝ → M → ℝ} (hy : IsWeakSplittingMap g K T δ r p y)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hZ : 0 < Z) (hC : 0 ≤ C)
    (hbound : ∀ x, |φ x| ≤ Z * r) (hd : ∀ x, deriv φ x ∈ Icc (0 : ℝ) 1)
    (hinner : ∀ x, |x| < (Z * r) / 2 → deriv φ x = 1)
    (hsecond : ∀ x, |deriv (deriv φ) x| ≤ C / (Z * r))
    (hsecond_inner : ∀ x, |x| < (Z * r) / 2 → deriv (deriv φ) x = 0)
    (c : Fin k → ℝ) (i : Fin k) :
    let s := T - (2 / ε) * r ^ 2
    let m := fun i => ∫ x, y i s x ∂conjugateKernelMeasure g K T p s
    let y' := fun i t x => kernelEvolution g K s (fun z => φ (y i s z - m i)) t x - c i
    let L := 2 / ε - ε
    let B := (4 / ε) * (L + 1) + L
    let η := 4 * Z * δ + (4 * C + 2) * (δ + (4 / Z ^ 2) * B)
    ∃ a' : ℝ,
      ENNReal.ofReal (r⁻¹ ^ 4) *
          (∫⁻ t in Icc (splittingStart T ε' r) (splittingEnd T ε' r), ∫⁻ x,
            ENNReal.ofReal ((y' i t x + a' - y i t x) ^ 2)
            ∂conjugateKernelMeasure g K T p t) +
        ENNReal.ofReal (r⁻¹ ^ 2) *
          (∫⁻ t in Icc (splittingStart T ε' r) (splittingEnd T ε' r), ∫⁻ x,
            ENNReal.ofReal (normGradSqFun (g t) (fun w => y' i t w - y i t w) x)
            ∂conjugateKernelMeasure g K T p t) ≤
        ENNReal.ofReal ((4 / ε) * η + L * δ ^ 2 + η) := by
  intro s m y' L B η
  obtain ⟨hsq, hgr⟩ := weakToStrong_construction_closeness hK hg ha hTb hε hεhalf hδ hδε
    hδhalf hr hSR hy hφ hZ hC hbound hd hinner hsecond hsecond_inner i
  let ν := fun t => conjugateKernelMeasure g K T p t
  let d := T - ε * r ^ 2
  let e := fun t x => kernelEvolution g K s (fun z => φ (y i s z - m i)) t x - (y i t x - m i)
  let e₀ := ∫ x, e s x ∂ν s
  refine ⟨c i + m i - e₀, ?_⟩
  have hδone : δ < 1 := by linarith only [hδhalf]
  have hinv : 2 / ε ≤ δ⁻¹ := by
    rw [← one_div δ]
    exact (div_le_div_iff₀ hε hδ).mpr (by linarith only [hδε])
  have hsq2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hsd : s ≤ d := by
    have hquot : 1 ≤ 2 / ε := (le_div_iff₀ hε).mpr (by linarith only [hεhalf])
    have h' : ε ≤ 2 / ε := by linarith only [hquot, hεhalf]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right h' hsq2.le) T
  have hstart : splittingStart T δ r ≤ s :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hinv hsq2.le) T
  have hend : d ≤ splittingEnd T δ r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (by linarith only [hδε, hε]) hsq2.le) T
  have hdT : d < T := sub_lt_self T (mul_pos hε hsq2)
  have has : a ≤ s := ha.trans hstart
  have hsb : s < b := (hsd.trans_lt hdT).trans_le hTb
  have hdb : d ≤ b := hdT.le.trans hTb
  have hε'pos : 0 < ε' := hε.trans_le hεε'
  have hW : Icc (splittingStart T ε' r) (splittingEnd T ε' r) ⊆ Icc s d := by
    apply Icc_subset_Icc
    · have h₁ : ε'⁻¹ ≤ ε⁻¹ := inv_anti₀ hε hεε'
      have h₂ : ε⁻¹ ≤ 2 / ε := by
        rw [div_eq_mul_inv]
        linarith only [inv_pos.mpr hε]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_right (h₁.trans h₂) hsq2.le) T
    · exact sub_le_sub_left (mul_le_mul_of_nonneg_right hεε' hsq2.le) T
  have hband := prod_mono (Icc_subset_Icc hstart hend) (Subset.rfl : univ ⊆ (univ : Set M))
  have hus : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry (fun t x => y i t x - m i))
      (Icc s d ×ˢ univ) := ((hy.smooth i).mono hband).sub contMDiffOn_const
  have hslice (f : ℝ → M → ℝ)
      (hf : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry f) (Icc s d ×ˢ univ))
      (t : ℝ) (ht : t ∈ Icc s d) : ContMDiff I 𝓘(ℝ) ∞ (f t) :=
    contMDiffOn_univ.mp (hf.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun _ _ => ⟨ht, mem_univ _⟩))
  have hφ₀ : ContMDiff I 𝓘(ℝ) ∞ (fun z => φ (y i s z - m i)) :=
    hφ.contMDiff.comp (hslice _ hus s ⟨le_rfl, hsd⟩)
  have hvs : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (kernelEvolution g K s (fun z => φ (y i s z - m i))))
      (Icc s d ×ˢ univ) :=
    (hK.smoothInitial s ⟨has, hsb⟩ _ hφ₀).mono
      (prod_mono (Icc_subset_Icc le_rfl hdb) Subset.rfl)
  have hes : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry e) (Icc s d ×ˢ univ) :=
    hvs.sub hus
  have htime : Icc s d ⊆ Icc a b := fun t ht => ⟨has.trans ht.1, ht.2.trans hdb⟩
  have hmetric := hg.contMDiffOn.mono (prod_mono htime Subset.rfl)
  -- the square term
  have h1 : ∀ t x, y' i t x + (c i + m i - e₀) - y i t x = e t x - e₀ := by
    intro t x
    simp only [y', e]
    ring
  have hsqc : ContinuousOn (Function.uncurry fun t x => (e t x - e₀) ^ 2)
      (Icc s d ×ˢ univ) := (hes.continuousOn.sub continuousOn_const).pow 2
  have hA := lintegral_window_le_ofReal hK hg has hsd hdT hTb p hW
    (fun t x => (e t x - e₀) ^ 2) hsqc (fun _ _ => sq_nonneg _)
  -- the gradient term
  have h2 : ∀ t ∈ Icc (splittingStart T ε' r) (splittingEnd T ε' r),
      (∫⁻ x, ENNReal.ofReal (normGradSqFun (g t) (fun w => y' i t w - y i t w) x) ∂ν t) =
        ∫⁻ x, ENNReal.ofReal (normGradSqFun (g t) (e t) x) ∂ν t := by
    intro t ht
    have hf : (fun w => y' i t w - y i t w) = fun w => e t w - (m i + c i) := by
      funext w
      simp only [y', e]
      ring
    congr 1
    funext x
    rw [hf, normGradSqFun_sub_const (g t) ((hslice e hes t (hW ht)).mdifferentiableAt
      (by simp)) (m i + c i)]
  have hG := lintegral_window_le_ofReal hK hg has hsd hdT hTb p hW
    (fun t x => normGradSqFun (g t) (e t) x) (gradient_norm_sq_continuousOn_family g hmetric e hes)
    (fun t x => normGradSqFun_nonneg (g t) (e t) x)
  have hquot : 1 ≤ 2 / ε := (le_div_iff₀ hε).mpr (by linarith only [hεhalf])
  have hL0 : 0 ≤ L := by simp only [L]; linarith only [hquot, hεhalf]
  have hB0 : 0 ≤ B := add_nonneg (mul_nonneg (by positivity) (by linarith only [hL0])) hL0
  have hη0 : 0 ≤ η := add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hZ.le) hδ.le)
    (mul_nonneg (by linarith only [hC]) (add_nonneg hδ.le (mul_nonneg (by positivity) hB0)))
  have hQ0 : 0 ≤ (4 / ε) * η + L * δ ^ 2 :=
    add_nonneg (mul_nonneg (by positivity) hη0) (mul_nonneg hL0 (sq_nonneg δ))
  simp only [h1]
  rw [setLIntegral_congr_fun measurableSet_Icc h2]
  calc
    _ ≤ ENNReal.ofReal (r⁻¹ ^ 4) * ENNReal.ofReal (r ^ 4 * ((4 / ε) * η + L * δ ^ 2)) +
        ENNReal.ofReal (r⁻¹ ^ 2) * ENNReal.ofReal (r ^ 2 * η) := by
      gcongr
      · exact hA.trans (ENNReal.ofReal_le_ofReal hsq)
      · exact hG.trans (ENNReal.ofReal_le_ofReal hgr)
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity)
          (mul_nonneg (by positivity) hη0))]
      congr 1
      field_simp

end Construction

/-- The scalar closeness budget: the truncation error is small against the band
length `2 / ε₁`, and the input tolerance is small against `ε ε₁`. -/
private theorem closeness_budget_le {ε ε₁ η δ L : ℝ} (hε₁ : 0 < ε₁) (hε₁ε : ε₁ ≤ ε)
    (hε₁q : ε₁ ≤ 1 / 4) (hη : η ≤ ε * ε₁ / 10) (hδ0 : 0 ≤ δ) (hδ : δ ≤ ε * ε₁ / 4)
    (hδh : δ ≤ 1 / 2) (hL : L ≤ 2 / ε₁) :
    (4 / ε₁) * η + L * δ ^ 2 + η ≤ ε := by
  have hε : 0 < ε := hε₁.trans_le hε₁ε
  have a1 : (4 / ε₁) * η ≤ (4 / ε₁) * (ε * ε₁ / 10) :=
    mul_le_mul_of_nonneg_left hη (by positivity)
  have a1' : (4 / ε₁) * (ε * ε₁ / 10) = 2 * ε / 5 := by field_simp; ring
  have hδδ := mul_le_mul hδ hδh hδ0 (by positivity : 0 ≤ ε * ε₁ / 4)
  have hδ2 : δ ^ 2 ≤ ε * ε₁ / 8 := by nlinarith only [hδδ]
  have a2 : L * δ ^ 2 ≤ (2 / ε₁) * δ ^ 2 := mul_le_mul_of_nonneg_right hL (sq_nonneg _)
  have a3 : (2 / ε₁) * δ ^ 2 ≤ (2 / ε₁) * (ε * ε₁ / 8) :=
    mul_le_mul_of_nonneg_left hδ2 (by positivity)
  have a3' : (2 / ε₁) * (ε * ε₁ / 8) = ε / 4 := by field_simp; ring
  have a4 : η ≤ ε / 40 := hη.trans (by nlinarith only [hε, hε₁q])
  linarith only [hε, a1, a1', a2, a3, a3', a4]

/-- Bamler III, `Prop_weak_splitting_map_to_splitting_map`, with spacetime `L²`
closeness: existence of the strong map together with `eq_yi_prime_yi_closeness`
in the form of `Prop121ClosenessStatement`. -/
theorem prop121Closeness : Prop121ClosenessStatement.{uE, uH, uM} := by
  intro ε hε
  let ε₁ := min ε (1 / 4)
  have hε₁ : 0 < ε₁ := lt_min hε (by norm_num)
  have hε₁q : ε₁ ≤ 1 / 4 := min_le_right _ _
  have hε₁half : ε₁ < 1 / 2 := hε₁q.trans_lt (by norm_num)
  have hε₁ε : ε₁ ≤ ε := min_le_left _ _
  obtain ⟨C, hC, hcut⟩ := Real.exists_smooth_truncation
  let L := 2 / ε₁ - ε₁
  let B := (4 / ε₁) * (L + 1) + L
  have hquot : 1 ≤ 2 / ε₁ := (le_div_iff₀ hε₁).mpr (by linarith only [hε₁half])
  have hL0 : 0 ≤ L := by simp only [L]; linarith only [hquot, hε₁half]
  have hB0 : 0 ≤ B := add_nonneg (mul_nonneg (by positivity) (by linarith only [hL0])) hL0
  obtain ⟨η₀, hη₀, δG, hδG, _, hG⟩ := exists_gram_perturbation_budgets L hε₁
  let γ := min η₀ (ε * ε₁ / 10)
  have hγ : 0 < γ := lt_min hη₀ (by positivity)
  obtain ⟨Z, hZ, δH, hδH, _, hH⟩ := exists_truncation_scale_and_error_budget hC.le hB0 hγ
  have hZpos : 0 < Z := lt_of_lt_of_le zero_lt_one hZ
  refine ⟨min (ε₁ / 2) (min (1 / 2) (min δG (min δH (ε * ε₁ / 4)))),
    lt_min (half_pos hε₁) (lt_min (by norm_num) (lt_min hδG (lt_min hδH (by positivity)))), ?_⟩
  intro E H M _ _ _ _ I _ _ _ _ _ _ J S K a b T δ r k p y hS hK hg hflow ha hTb hδ hr hsmall hy
  have h1 : δ ≤ ε₁ / 2 := hsmall.trans (min_le_left _ _)
  have h2 : δ ≤ 1 / 2 := hsmall.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : δ ≤ δG :=
    hsmall.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h4 : δ ≤ δH := hsmall.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have h5 : δ ≤ ε * ε₁ / 4 := hsmall.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))))
  have hη := hH δ h4
  have hroot := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hη.trans (min_le_left _ _)))
      (by norm_num : (0 : ℝ) ≤ 2))
    (Real.sqrt_nonneg (L + δ))
  have hbudget := (add_le_add (add_le_add le_rfl hroot) (hη.trans (min_le_left _ _))).trans
    (hG δ h3)
  have hSR : ∀ q ∈ Ioo (splittingStart T δ r) T, ∀ (x : M) (V : TangentSpace I x),
      -2 * ricciTensor (S.base.metric q) x V V ≤
        deriv (fun t => (S.base.metric t).inner x V V) q := by
    intro q hq x V
    have hh := metricDerivAt S hS ⟨q, hflow ⟨ha.trans_lt hq.1, hq.2.trans_le hTb⟩⟩ x V V
    change HasDerivAt _ (-2 * metricRicciAt (S.base.metric q) x (vec2 V V)) q at hh
    simpa only [SolutionOn.family_metric,
      DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor] using hh.deriv.ge
  obtain ⟨φ, hφ, _, hbound, _, hd, hinner, _, hsecond, hsecond_inner⟩ :=
    hcut (Z * r) (mul_pos hZpos hr)
  obtain ⟨c, hc⟩ := exists_strongSplittingMap_of_weak_of_truncation_budget hK hg ha hTb hε₁
    hε₁half hδ h1 h2 hr hSR hy hφ hZpos hC.le hbound hd (fun x hx => hinner x hx.le)
    hsecond hsecond_inner hbudget
  refine ⟨_, hc.mono hε₁ hε₁ε, ?_⟩
  have hcl := fun i => weakToStrong_construction_lintegral_closeness (ε' := ε) hK hg ha hTb
    hε₁ hε₁half hε₁ε hδ h1 h2 hr hSR hy hφ hZpos hC.le hbound hd
    (fun x hx => hinner x hx.le) hsecond hsecond_inner c i
  refine ⟨fun i => (hcl i).choose, fun i => (hcl i).choose_spec.trans ?_⟩
  exact ENNReal.ofReal_le_ofReal (closeness_budget_le hε₁ hε₁ε hε₁q
    (hη.trans (min_le_right _ _)) hδ.le h5 h2 (by linarith only [hε₁]))

end RicciFlow.Bamler.Structure
