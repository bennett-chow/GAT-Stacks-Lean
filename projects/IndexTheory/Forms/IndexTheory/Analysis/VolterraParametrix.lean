import IndexTheory.Analysis.VolterraPairing
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# The Levi parametrix correction on a compact space

`E = Q + Q # S`, with `S` the Volterra series of the parametrix error `R`, satisfies the weak heat
equation with zero residual, the weak initial condition, and `‖E_t − Q_t‖ ≤ C t^(1+a−β)`.
-/

noncomputable section

open Set Filter Topology MeasureTheory intervalIntegral

namespace IndexTheory

namespace Volterra

section Column

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The weak column pairing `⟨K_τ(·, z) v, k⟩ = ∫ P_x(K_τ(x, z) v, k(x)) dμ(x)`. -/
def colPair (P : X → V →L[ℝ] V →L[ℝ] ℝ) (K : ℝ → X → X → (V →L[ℝ] V)) (k : X → V) (τ : ℝ) (z : X)
    (v : V) : ℝ :=
  ∫ x, P x (K τ x z v) (k x) ∂μ

variable {P : X → V →L[ℝ] V →L[ℝ] ℝ} {K : ℝ → X → X → (V →L[ℝ] V)} {k : X → V}

theorem continuousOn_colPair (hP : Continuous P) (hk : Continuous k)
    (hKc : ContinuousOn (fun q : ℝ × X × X => K q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × X × V => colPair μ P K k p.1 p.2.1 p.2.2) (Ioi 0 ×ˢ univ) := by
  refine continuousOn_integral_of_continuousOn μ (isOpen_Ioi.prod isOpen_univ) ?_
  have h1 : ContinuousOn (fun q : (ℝ × X × V) × X => K q.1.1 q.2 q.1.2.1)
      ((Ioi 0 ×ˢ univ) ×ˢ univ) := by
    refine hKc.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_snd.prodMk
      ((continuous_fst.comp continuous_snd).comp continuous_fst))).continuousOn ?_
    intro q hq
    exact ⟨hq.1.1, mem_univ _⟩
  exact ((hP.comp continuous_snd).continuousOn.clm_apply (h1.clm_apply
    ((continuous_snd.comp continuous_snd).comp continuous_fst).continuousOn)).clm_apply
    (hk.comp continuous_snd).continuousOn

omit [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
  [SecondCountableTopology X] [BorelSpace X] [IsFiniteMeasure μ] [FiniteDimensional ℝ V] in
theorem abs_colPair_le {MP Mk : ℝ} (hMP : ∀ x, ‖P x‖ ≤ MP) (hMk : ∀ x, ‖k x‖ ≤ Mk)
    (τ : ℝ) (z : X) (v : V) (hint : Integrable (fun x => ‖K τ x z‖) μ) :
    |colPair μ P K k τ z v| ≤ MP * Mk * ‖v‖ * ∫ x, ‖K τ x z‖ ∂μ := by
  rw [colPair, ← Real.norm_eq_abs, ← MeasureTheory.integral_const_mul]
  refine norm_integral_le_of_norm_le (hint.const_mul _) (Eventually.of_forall fun x => ?_)
  have hMP0 : 0 ≤ MP := (norm_nonneg (P x)).trans (hMP x)
  calc ‖P x (K τ x z v) (k x)‖ ≤ ‖P x (K τ x z v)‖ * ‖k x‖ := (P x (K τ x z v)).le_opNorm _
    _ ≤ (‖P x‖ * (‖K τ x z‖ * ‖v‖)) * ‖k x‖ := by
        gcongr
        exact ((P x).le_opNorm _).trans (mul_le_mul_of_nonneg_left ((K τ x z).le_opNorm _)
          (norm_nonneg _))
    _ ≤ (MP * (‖K τ x z‖ * ‖v‖)) * Mk :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hMP x) (by positivity)) (hMk x) (norm_nonneg _)
          (by positivity)
    _ = MP * Mk * ‖v‖ * ‖K τ x z‖ := by ring

/-- Hypotheses on a parametrix `Q` with pointwise error `R` on `(0, T]`: continuity for positive
times, `‖R_t‖ ≤ A t^a` (`a > 0`) and the weakly singular row and column bounds
`∫ ‖Q_t(x, ·)‖, ∫ ‖Q_t(·, z)‖ ≤ A t^(−β)` (`0 ≤ β < 1`). -/
structure ParametrixHyp (Q R : ℝ → X → X → (V →L[ℝ] V)) (T A a β : ℝ) : Prop where
  hT : 0 < T
  hA : 0 ≤ A
  ha : 0 < a
  hβ0 : 0 ≤ β
  hβ1 : β < 1
  hQc : ContinuousOn (fun q : ℝ × X × X => Q q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ)
  hRc : ContinuousOn (fun q : ℝ × X × X => R q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ)
  hR : ∀ t ∈ Ioc 0 T, ∀ x y, ‖R t x y‖ ≤ A * t ^ a
  hrow : ∀ t ∈ Ioc 0 T, ∀ x, ∫ z, ‖Q t x z‖ ∂μ ≤ A * t ^ (-β)
  hcol : ∀ t ∈ Ioc 0 T, ∀ z, ∫ x, ‖Q t x z‖ ∂μ ≤ A * t ^ (-β)

/-- The Levi correction `E_t(x, y) = Q_t(x, y) + ∫₀ᵗ ∫ Q_{t−s}(x, z) S_s(z, y) dμ(z) ds`. -/
def levi (Q R : ℝ → X → X → (V →L[ℝ] V))
    (hRc : ContinuousOn (fun q : ℝ × X × X => R q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ))
    (t : ℝ) (x y : X) : V →L[ℝ] V :=
  Q t x y + ∫ s in (0 : ℝ)..t, (∫ z, (Q (t - s) x z).comp (kernelSeries μ R hRc s (z, y)) ∂μ)

section Levi
variable {Q R : ℝ → X → X → (V →L[ℝ] V)} {T A a β : ℝ}

omit [SecondCountableTopology X] in
theorem ParametrixHyp.exists_series_bound (H : ParametrixHyp μ Q R T A a β) :
    ∃ CS : ℝ, 0 ≤ CS ∧ ∀ s ∈ Icc 0 T, ‖kernelSeries μ R H.hRc s‖ ≤ CS :=
  ⟨_, by have := H.hA; have := H.hT; positivity,
    fun s hs => norm_kernelSeries_le μ H.hT H.hA H.ha H.hR hs⟩

omit [SecondCountableTopology X] in
/-- The columns `c_s(z) = S_s(z, y) b` of the Volterra series are continuous on `[0, T] × X`. -/
theorem ParametrixHyp.continuousOn_column (H : ParametrixHyp μ Q R T A a β) (y : X) (b : V) :
    ContinuousOn (fun p : ℝ × X => kernelSeries μ R H.hRc p.1 (p.2, y) b) (Icc 0 T ×ˢ univ) := by
  have h := continuousOn_kernelSeries_apply μ (hR := H.hRc) H.hT H.hA H.ha H.hR
  have h2 : ContinuousOn (fun p : ℝ × X => kernelSeries μ R H.hRc p.1 (p.2, y)) (Icc 0 T ×ˢ univ) :=
    h.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn
      (fun p hp => ⟨hp.1, mem_univ _⟩)
  exact h2.clm_apply continuousOn_const

theorem ParametrixHyp.integrable_time_comp_of (H : ParametrixHyp μ Q R T A a β)
    (K : ℝ → X → X → (V →L[ℝ] V))
    (hKc : ContinuousOn (fun q : ℝ × X × X => K q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ)) {A' : ℝ}
    (hrowK : ∀ τ ∈ Ioc 0 T, ∀ x, ∫ z, ‖K τ x z‖ ∂μ ≤ A' * τ ^ (-β)) {t : ℝ}
    (ht : t ∈ Ioc 0 T) (x y : X) :
    Integrable (fun s => ∫ z, (K (t - s) x z).comp (kernelSeries μ R H.hRc s (z, y)) ∂μ)
      (volume.restrict (Ioo (0 : ℝ) t)) := by
  obtain ⟨CS, hCS0, hCS⟩ := H.exists_series_bound
  have hrow : ∀ τ ∈ Ioc 0 t, ∀ x, ∫ z, ‖K τ x z‖ ∂μ ≤ A' * τ ^ (-β) := fun τ hτ x =>
    hrowK τ ⟨hτ.1, hτ.2.trans ht.2⟩ x
  have hSc : ContinuousOn (fun q : ℝ × X × X => kernelSeries μ R H.hRc q.1 (q.2.1, q.2.2))
      (Icc 0 T ×ˢ univ) := continuousOn_kernelSeries_apply μ (hR := H.hRc) H.hT H.hA H.ha H.hR
  have hcont : ContinuousOn (fun q : ℝ × X => (K (t - q.1) x q.2).comp
      (kernelSeries μ R H.hRc q.1 (q.2, y))) (Ioo 0 t ×ˢ univ) := by
    have h1 : ContinuousOn (fun q : ℝ × X => K (t - q.1) x q.2) (Ioo 0 t ×ˢ univ) := by
      refine hKc.comp ((continuous_const.sub continuous_fst).prodMk
        (continuous_const.prodMk continuous_snd)).continuousOn ?_
      intro q hq
      exact ⟨show 0 < t - q.1 by linarith [hq.1.2], mem_univ _⟩
    have h2 : ContinuousOn (fun q : ℝ × X => kernelSeries μ R H.hRc q.1 (q.2, y))
        (Ioo 0 t ×ˢ univ) :=
      hSc.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn
        (fun q hq => ⟨⟨hq.1.1.le, hq.1.2.le.trans ht.2⟩, mem_univ _⟩)
    exact h1.clm_comp h2
  have hcs : ContinuousOn (fun s => ∫ z, (K (t - s) x z).comp (kernelSeries μ R H.hRc s (z, y)) ∂μ)
      (Ioo 0 t) := continuousOn_integral_of_continuousOn μ isOpen_Ioo hcont
  refine Integrable.mono' ((integrable_time_norm μ hKc H.hβ1 ht.1 hrow x).mul_const CS)
    (hcs.aestronglyMeasurable measurableSet_Ioo) ?_
  refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun s hs => ?_)
  rw [← MeasureTheory.integral_mul_const]
  have hzc : Continuous fun z => (K (t - s) x z).comp (kernelSeries μ R H.hRc s (z, y)) :=
    hcont.comp_continuous (f := fun z : X => ((s, z) : ℝ × X))
      (continuous_const.prodMk continuous_id) (fun z => ⟨hs, mem_univ z⟩)
  refine norm_integral_le_of_norm_le
    ((integrable_of_continuous μ (continuous_slice_norm hKc hs x)).mul_const CS)
    (Eventually.of_forall fun z => ?_)
  calc ‖(K (t - s) x z).comp (kernelSeries μ R H.hRc s (z, y))‖
      ≤ ‖K (t - s) x z‖ * ‖kernelSeries μ R H.hRc s (z, y)‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖K (t - s) x z‖ * CS := mul_le_mul_of_nonneg_left
        ((BoundedContinuousFunction.norm_coe_le_norm _ _).trans
          (hCS s ⟨hs.1.le, hs.2.le.trans ht.2⟩)) (norm_nonneg _)

/-- A Volterra convolution with the series, applied to a vector. -/
theorem ParametrixHyp.conv_apply_of (H : ParametrixHyp μ Q R T A a β)
    (K : ℝ → X → X → (V →L[ℝ] V))
    (hKc : ContinuousOn (fun q : ℝ × X × X => K q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ)) {A' : ℝ}
    (hrowK : ∀ τ ∈ Ioc 0 T, ∀ x, ∫ z, ‖K τ x z‖ ∂μ ≤ A' * τ ^ (-β)) {t : ℝ}
    (ht : t ∈ Ioc 0 T) (x y : X) (b : V) :
    (∫ s in (0 : ℝ)..t, (∫ z, (K (t - s) x z).comp (kernelSeries μ R H.hRc s (z, y)) ∂μ)) b =
      ∫ s in (0 : ℝ)..t, (∫ z, K (t - s) x z (kernelSeries μ R H.hRc s (z, y) b) ∂μ) := by
  rw [integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo, integral_of_le ht.1.le,
    integral_Ioc_eq_integral_Ioo]
  let L : (V →L[ℝ] V) →L[ℝ] V := ContinuousLinearMap.apply ℝ V b
  have hL : ∀ F : V →L[ℝ] V, L F = F b := fun F => rfl
  rw [← hL, ← L.integral_comp_comm (H.integrable_time_comp_of μ K hKc hrowK ht x y)]
  refine setIntegral_congr_fun measurableSet_Ioo (fun s hs => ?_)
  have hSc : ContinuousOn (fun q : ℝ × X × X => kernelSeries μ R H.hRc q.1 (q.2.1, q.2.2))
      (Icc 0 T ×ˢ univ) := continuousOn_kernelSeries_apply μ (hR := H.hRc) H.hT H.hA H.ha H.hR
  have hzc : Continuous fun z => (K (t - s) x z).comp (kernelSeries μ R H.hRc s (z, y)) := by
    have h1 : Continuous fun z => K (t - s) x z :=
      hKc.comp_continuous (f := fun z : X => ((t - s, x, z) : ℝ × X × X))
        (continuous_const.prodMk (continuous_const.prodMk continuous_id))
        (fun z => ⟨show 0 < t - s by linarith [hs.2], mem_univ _⟩)
    have h2 : Continuous fun z => kernelSeries μ R H.hRc s (z, y) :=
      hSc.comp_continuous (f := fun z : X => ((s, z, y) : ℝ × X × X))
        (continuous_const.prodMk (continuous_id.prodMk continuous_const))
        (fun z => ⟨⟨hs.1.le, hs.2.le.trans ht.2⟩, mem_univ _⟩)
    exact h1.clm_comp h2
  rw [← L.integral_comp_comm (integrable_of_continuous μ hzc)]
  rfl

/-- The Levi correction applied to a vector. -/
theorem ParametrixHyp.levi_apply (H : ParametrixHyp μ Q R T A a β) {t : ℝ} (ht : t ∈ Ioc 0 T)
    (x y : X) (b : V) :
    levi μ Q R H.hRc t x y b = Q t x y b +
      ∫ s in (0 : ℝ)..t, (∫ z, Q (t - s) x z (kernelSeries μ R H.hRc s (z, y) b) ∂μ) := by
  rw [levi, add_apply, H.conv_apply_of μ Q H.hQc H.hrow ht x y b]

/-- The pairing of the Levi correction splits as the parametrix pairing plus a Volterra integral of
column pairings. -/
theorem ParametrixHyp.colPair_levi (H : ParametrixHyp μ Q R T A a β) (hP : Continuous P)
    (hk : Continuous k) {t : ℝ} (ht : t ∈ Ioc 0 T) (y : X) (b : V) :
    colPair μ P (levi μ Q R H.hRc) k t y b = colPair μ P Q k t y b +
      ∫ s in (0 : ℝ)..t, (∫ z, colPair μ P Q k (t - s) z (kernelSeries μ R H.hRc s (z, y) b) ∂μ) := by
  have hrow : ∀ τ ∈ Ioc 0 t, ∀ x, ∫ z, ‖Q τ x z‖ ∂μ ≤ A * τ ^ (-β) := fun τ hτ x =>
    H.hrow τ ⟨hτ.1, hτ.2.trans ht.2⟩ x
  have hc : ContinuousOn (fun p : ℝ × X => kernelSeries μ R H.hRc p.1 (p.2, y) b)
      (Icc 0 t ×ˢ univ) :=
    (H.continuousOn_column μ y b).mono (prod_mono (Icc_subset_Icc le_rfl ht.2) le_rfl)
  have hQx : Continuous fun x => P x (Q t x y b) (k x) := by
    have h1 : Continuous fun x => Q t x y :=
      H.hQc.comp_continuous (f := fun x : X => ((t, x, y) : ℝ × X × X))
        (continuous_const.prodMk (continuous_id.prodMk continuous_const))
        (fun x => ⟨ht.1, mem_univ _⟩)
    exact (hP.clm_apply (h1.clm_apply continuous_const)).clm_apply hk
  have hsplit : ∀ x, P x (levi μ Q R H.hRc t x y b) (k x) = P x (Q t x y b) (k x) +
      P x (∫ s in (0 : ℝ)..t, (∫ z, Q (t - s) x z (kernelSeries μ R H.hRc s (z, y) b) ∂μ)) (k x) := by
    intro x
    rw [H.levi_apply μ ht x y b, map_add, add_apply]
  simp only [colPair]
  rw [integral_congr_ae (ae_of_all _ hsplit), integral_add (integrable_of_continuous μ hQx)
    (integrable_pairing_conv μ P hP k hk H.hQc H.hβ1 ht.1 hrow _ hc),
    pairing_conv μ P hP k hk H.hQc H.hβ1 ht.1 hrow _ hc]

end Levi

/-- A test pair `(h, Lh)` for the parametrix: `⟨Q_t(·, y) b, h⟩` satisfies the weak heat equation
with residual `R` and generator `Lh` on `(0, T)`, and the weak initial condition. -/
structure WeakHeatTest (P : X → V →L[ℝ] V →L[ℝ] ℝ) (Q R : ℝ → X → X → (V →L[ℝ] V)) (T : ℝ)
    (h Lh : X → V) : Prop where
  hh : Continuous h
  hLh : Continuous Lh
  hW : ∀ (y : X) (b : V), ∀ t ∈ Ioo 0 T, HasDerivAt (fun r => colPair μ P Q h r y b)
    (colPair μ P R h t y b - colPair μ P Q Lh t y b) t
  hI : ∀ (y : X) (b : V),
    Tendsto (fun r => colPair μ P Q h r y b) (𝓝[>] 0) (𝓝 (P y b (h y)))

section Heat
variable {Q R : ℝ → X → X → (V →L[ℝ] V)} {T A a β : ℝ} {h Lh : X → V}

omit [CompactSpace X] [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X] [BorelSpace X]
  [FiniteDimensional ℝ V] in
theorem integral_norm_R_le (H : ParametrixHyp μ Q R T A a β) {τ : ℝ} (hτ : τ ∈ Ioc 0 T) (z : X)
    (hint : Integrable (fun x => ‖R τ x z‖) μ) :
    ∫ x, ‖R τ x z‖ ∂μ ≤ μ.real univ * A * T ^ (a + β) * τ ^ (-β) := by
  have h1 : ∫ x, ‖R τ x z‖ ∂μ ≤ ∫ _x, A * τ ^ a ∂μ :=
    integral_mono hint (integrable_const _) (fun x => H.hR τ hτ x z)
  rw [MeasureTheory.integral_const, smul_eq_mul] at h1
  have h2 : τ ^ a ≤ T ^ (a + β) * τ ^ (-β) := by
    have he : τ ^ a = τ ^ (a + β) * τ ^ (-β) := by
      rw [← Real.rpow_add hτ.1]; ring_nf
    rw [he]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hτ.1.le hτ.2
      (by linarith [H.ha, H.hβ0])) (Real.rpow_nonneg hτ.1.le _)
  calc _ ≤ μ.real univ * (A * τ ^ a) := h1
    _ ≤ μ.real univ * (A * (T ^ (a + β) * τ ^ (-β))) := by
        have := H.hA
        gcongr
    _ = _ := by ring

omit [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X] [FiniteDimensional ℝ V] in
theorem exists_deriv_bound (H : ParametrixHyp μ Q R T A a β) (hP : Continuous P)
    (Ht : WeakHeatTest μ P Q R T h Lh) :
    ∃ B₁ : ℝ, 0 ≤ B₁ ∧ ∀ τ ∈ Ioc 0 T, ∀ (z : X) (v : V),
      |colPair μ P R h τ z v - colPair μ P Q Lh τ z v| ≤ ‖v‖ * B₁ * τ ^ (-β) := by
  obtain ⟨MP, hMP⟩ := isCompact_univ.exists_bound_of_continuousOn (E := V →L[ℝ] V →L[ℝ] ℝ)
    hP.continuousOn
  obtain ⟨Mh, hMh⟩ := isCompact_univ.exists_bound_of_continuousOn Ht.hh.continuousOn
  obtain ⟨ML, hML⟩ := isCompact_univ.exists_bound_of_continuousOn Ht.hLh.continuousOn
  set MP' := max MP 0
  set Mh' := max Mh 0
  set ML' := max ML 0
  have hMP' : ∀ x, ‖P x‖ ≤ MP' := fun x => (hMP x (mem_univ x)).trans (le_max_left _ _)
  have hMh' : ∀ x, ‖h x‖ ≤ Mh' := fun x => (hMh x (mem_univ x)).trans (le_max_left _ _)
  have hML' : ∀ x, ‖Lh x‖ ≤ ML' := fun x => (hML x (mem_univ x)).trans (le_max_left _ _)
  have hA := H.hA
  have hT := H.hT
  refine ⟨MP' * Mh' * (μ.real univ * A * T ^ (a + β)) + MP' * ML' * A, by positivity,
    fun τ hτ z v => ?_⟩
  have hRi : Integrable (fun x => ‖R τ x z‖) μ := by
    refine integrable_of_continuous μ (Continuous.norm ?_)
    exact H.hRc.comp_continuous (f := fun x : X => ((τ, x, z) : ℝ × X × X))
      (continuous_const.prodMk (continuous_id.prodMk continuous_const)) (fun x => ⟨hτ.1, mem_univ _⟩)
  have hQi : Integrable (fun x => ‖Q τ x z‖) μ := by
    refine integrable_of_continuous μ (Continuous.norm ?_)
    exact H.hQc.comp_continuous (f := fun x : X => ((τ, x, z) : ℝ × X × X))
      (continuous_const.prodMk (continuous_id.prodMk continuous_const)) (fun x => ⟨hτ.1, mem_univ _⟩)
  have h1 := abs_colPair_le μ (K := R) hMP' hMh' τ z v hRi
  have h2 := abs_colPair_le μ (K := Q) hMP' hML' τ z v hQi
  have h3 := integral_norm_R_le μ H hτ z hRi
  have h4 := H.hcol τ hτ z
  have hv := norm_nonneg v
  have hτβ : 0 ≤ τ ^ (-β) := Real.rpow_nonneg hτ.1.le _
  calc _ ≤ |colPair μ P R h τ z v| + |colPair μ P Q Lh τ z v| := abs_sub _ _
    _ ≤ MP' * Mh' * ‖v‖ * (μ.real univ * A * T ^ (a + β) * τ ^ (-β)) +
        MP' * ML' * ‖v‖ * (A * τ ^ (-β)) :=
        add_le_add (h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
          (h2.trans (mul_le_mul_of_nonneg_left h4 (by positivity)))
    _ = _ := by ring

theorem continuousOn_colPair_diff (H : ParametrixHyp μ Q R T A a β) (hP : Continuous P)
    (Ht : WeakHeatTest μ P Q R T h Lh) :
    ContinuousOn (fun p : ℝ × X × V => colPair μ P R h p.1 p.2.1 p.2.2 -
      colPair μ P Q Lh p.1 p.2.1 p.2.2) (Ioi 0 ×ˢ univ) :=
  (continuousOn_colPair μ hP Ht.hh H.hRc).sub (continuousOn_colPair μ hP Ht.hLh H.hQc)

/-- Each weak column pairing is the initial value plus the integrated derivative. -/
theorem column_eq (H : ParametrixHyp μ Q R T A a β) (hP : Continuous P)
    (Ht : WeakHeatTest μ P Q R T h Lh) {B₁ : ℝ}
    (hB : ∀ τ ∈ Ioc 0 T, ∀ (z : X) (v : V),
      |colPair μ P R h τ z v - colPair μ P Q Lh τ z v| ≤ ‖v‖ * B₁ * τ ^ (-β))
    {τ : ℝ} (hτ : τ ∈ Ioo 0 T) (z : X) (v : V) :
    colPair μ P Q h τ z v = P z v (h z) +
      ∫ r in (0 : ℝ)..τ, (colPair μ P R h r z v - colPair μ P Q Lh r z v) := by
  have hc := continuousOn_colPair_diff μ H hP Ht
  have hψc : ContinuousOn (fun p : ℝ × ℝ => colPair μ P R h p.1 z v - colPair μ P Q Lh p.1 z v)
      (Ioo 0 T ×ˢ Icc 0 T) :=
    hc.comp (f := fun p : ℝ × ℝ => ((p.1, z, v) : ℝ × X × V))
      (continuous_fst.prodMk continuous_const).continuousOn (fun p hp => ⟨hp.1.1, mem_univ _⟩)
  have hd : ∀ s ∈ Icc (0 : ℝ) T, ∀ τ ∈ Ioo 0 T,
      HasDerivAt (fun τ => colPair μ P Q h τ z v)
        (colPair μ P R h τ z v - colPair μ P Q Lh τ z v) τ := fun _ _ τ hτ => Ht.hW z v τ hτ
  have h0 : ∀ s ∈ Icc (0 : ℝ) T,
      Tendsto (fun τ => colPair μ P Q h τ z v) (𝓝[>] 0) (𝓝 (P z v (h z))) := fun _ _ => Ht.hI z v
  have hψb : ∀ s ∈ Icc (0 : ℝ) T, ∀ τ ∈ Ioo 0 T,
      |colPair μ P R h τ z v - colPair μ P Q Lh τ z v| ≤ ‖v‖ * B₁ * τ ^ (-β) :=
    fun _ _ τ hτ => hB τ (Ioo_subset_Ioc_self hτ) z v
  exact VolterraLeibniz.eq_add_integral (φ := fun τ _ => colPair μ P Q h τ z v)
    (ψ := fun r _ => colPair μ P R h r z v - colPair μ P Q Lh r z v)
    (φ₀ := fun _ => P z v (h z)) H.hβ1 hd h0 hψb hψc ⟨le_rfl, H.hT.le⟩ hτ

theorem abs_column_le (H : ParametrixHyp μ Q R T A a β) (hP : Continuous P)
    (Ht : WeakHeatTest μ P Q R T h Lh) {B₁ : ℝ} (hB₁ : 0 ≤ B₁)
    (hB : ∀ τ ∈ Ioc 0 T, ∀ (z : X) (v : V),
      |colPair μ P R h τ z v - colPair μ P Q Lh τ z v| ≤ ‖v‖ * B₁ * τ ^ (-β))
    {τ : ℝ} (hτ : τ ∈ Ioo 0 T) (z : X) (v : V) :
    |colPair μ P Q h τ z v| ≤ ‖P z‖ * ‖v‖ * ‖h z‖ + ‖v‖ * B₁ * (T ^ (1 - β) / (1 - β)) := by
  rw [column_eq μ H hP Ht hB hτ z v]
  have hβ1 := H.hβ1
  have h1 : |P z v (h z)| ≤ ‖P z‖ * ‖v‖ * ‖h z‖ := by
    rw [← Real.norm_eq_abs]
    exact ((P z v).le_opNorm _).trans (mul_le_mul_of_nonneg_right ((P z).le_opNorm _)
      (norm_nonneg _))
  have h2 : ‖∫ r in (0 : ℝ)..τ, (colPair μ P R h r z v - colPair μ P Q Lh r z v)‖ ≤
      ∫ r in (0 : ℝ)..τ, ‖v‖ * B₁ * r ^ (-β) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hτ.1.le
      (Eventually.of_forall fun r hr => ?_) ((intervalIntegrable_rpow' (by linarith)).const_mul _)
    rw [Real.norm_eq_abs]
    exact hB r ⟨hr.1, hr.2.trans hτ.2.le⟩ z v
  have h3 : ∫ r in (0 : ℝ)..τ, ‖v‖ * B₁ * r ^ (-β) = ‖v‖ * B₁ * (τ ^ (1 - β) / (1 - β)) := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
      Real.zero_rpow (by linarith : (-β + 1) ≠ 0), sub_zero, show -β + 1 = 1 - β by ring]
  have h4 : τ ^ (1 - β) / (1 - β) ≤ T ^ (1 - β) / (1 - β) :=
    div_le_div_of_nonneg_right (Real.rpow_le_rpow hτ.1.le hτ.2.le (by linarith)) (by linarith)
  calc _ ≤ |P z v (h z)| + ‖∫ r in (0 : ℝ)..τ, (colPair μ P R h r z v - colPair μ P Q Lh r z v)‖ :=
        (abs_add_le _ _).trans (by rw [Real.norm_eq_abs])
    _ ≤ ‖P z‖ * ‖v‖ * ‖h z‖ + ‖v‖ * B₁ * (τ ^ (1 - β) / (1 - β)) := add_le_add h1 (h2.trans h3.le)
    _ ≤ _ := by gcongr

omit [CompactSpace X] [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
theorem cont_c {c : ℝ → X → V} (hc : ContinuousOn (fun p : ℝ × X => c p.1 p.2) (Icc 0 T ×ˢ univ))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) : Continuous (c s) :=
  hc.comp_continuous (f := fun z : X => ((s, z) : ℝ × X)) (continuous_const.prodMk continuous_id)
    (fun z => ⟨hs, mem_univ z⟩)

section Leibniz
variable (H : ParametrixHyp μ Q R T A a β) (hP : Continuous P) (Ht : WeakHeatTest μ P Q R T h Lh)
  (c : ℝ → X → V) (hc : ContinuousOn (fun p : ℝ × X => c p.1 p.2) (Icc 0 T ×ˢ univ))
  {Mc : ℝ} (hMc0 : 0 ≤ Mc) (hcb : ∀ s ∈ Icc (0 : ℝ) T, ∀ z, ‖c s z‖ ≤ Mc)
include H hP Ht hc

omit hc in
theorem cont_F {τ : ℝ} (hτ : 0 < τ) {s : ℝ} (hs : Continuous (c s)) :
    Continuous fun z => colPair μ P Q h τ z (c s z) :=
  (continuousOn_colPair μ hP Ht.hh H.hQc).comp_continuous
    (f := fun z : X => ((τ, z, c s z) : ℝ × X × V))
    (continuous_const.prodMk (continuous_id.prodMk hs)) (fun _ => ⟨hτ, mem_univ _⟩)

omit hc in
theorem cont_F' {τ : ℝ} (hτ : 0 < τ) {s : ℝ} (hs : Continuous (c s)) :
    Continuous fun z => colPair μ P R h τ z (c s z) - colPair μ P Q Lh τ z (c s z) :=
  (continuousOn_colPair_diff μ H hP Ht).comp_continuous
    (f := fun z : X => ((τ, z, c s z) : ℝ × X × V))
    (continuous_const.prodMk (continuous_id.prodMk hs)) (fun _ => ⟨hτ, mem_univ _⟩)

include hMc0 hcb in
theorem leibniz_hd {B₁ : ℝ}
    (hB₁ : ∀ τ ∈ Ioc 0 T, ∀ (z : X) (v : V),
      |colPair μ P R h τ z v - colPair μ P Q Lh τ z v| ≤ ‖v‖ * B₁ * τ ^ (-β))
    (hB₁0 : 0 ≤ B₁) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) {τ : ℝ} (hτ : τ ∈ Ioo 0 T) :
    HasDerivAt (fun τ => ∫ z, colPair μ P Q h τ z (c s z) ∂μ)
      (∫ z, (colPair μ P R h τ z (c s z) - colPair μ P Q Lh τ z (c s z)) ∂μ) τ := by
  have hcs := cont_c hc hs
  have hβ0 := H.hβ0
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioo (τ / 2) T)
    (F := fun τ' z => colPair μ P Q h τ' z (c s z))
    (F' := fun τ' z => colPair μ P R h τ' z (c s z) - colPair μ P Q Lh τ' z (c s z))
    (bound := fun _ => Mc * B₁ * (τ / 2) ^ (-β)) (Ioo_mem_nhds (by linarith [hτ.1]) hτ.2)
    ?_ (integrable_of_continuous μ (cont_F μ H hP Ht c hτ.1 hcs))
    (cont_F' μ H hP Ht c hτ.1 hcs).aestronglyMeasurable ?_ (integrable_const _) ?_).2
  · filter_upwards [Ioi_mem_nhds hτ.1] with τ' hτ'
    exact (cont_F μ H hP Ht c hτ' hcs).aestronglyMeasurable
  · refine Eventually.of_forall fun z τ' hτ' => ?_
    have hτ'0 : 0 < τ' := by linarith [hτ'.1, hτ.1]
    rw [Real.norm_eq_abs]
    refine (hB₁ τ' ⟨hτ'0, hτ'.2.le⟩ z (c s z)).trans ?_
    have h1 : τ' ^ (-β) ≤ (τ / 2) ^ (-β) :=
      Real.rpow_le_rpow_of_nonpos (by linarith [hτ.1]) hτ'.1.le (by linarith)
    have h2 : 0 ≤ τ' ^ (-β) := Real.rpow_nonneg hτ'0.le _
    exact mul_le_mul (mul_le_mul_of_nonneg_right (hcb s hs z) hB₁0) h1 h2 (by positivity)
  · exact Eventually.of_forall fun z τ' hτ' =>
      Ht.hW z (c s z) τ' ⟨by linarith [hτ'.1, hτ.1], hτ'.2⟩

include hMc0 hcb in
theorem leibniz_h0 {B₁ : ℝ}
    (hB₁ : ∀ τ ∈ Ioc 0 T, ∀ (z : X) (v : V),
      |colPair μ P R h τ z v - colPair μ P Q Lh τ z v| ≤ ‖v‖ * B₁ * τ ^ (-β))
    (hB₁0 : 0 ≤ B₁) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) :
    Tendsto (fun τ => ∫ z, colPair μ P Q h τ z (c s z) ∂μ)
      (𝓝[>] 0) (𝓝 (∫ z, P z (c s z) (h z) ∂μ)) := by
  have hcs := cont_c hc hs
  obtain ⟨MP, hMP⟩ := isCompact_univ.exists_bound_of_continuousOn (E := V →L[ℝ] V →L[ℝ] ℝ)
    hP.continuousOn
  obtain ⟨Mh, hMh⟩ := isCompact_univ.exists_bound_of_continuousOn Ht.hh.continuousOn
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ => MP * Mc * Mh + Mc * B₁ * (T ^ (1 - β) / (1 - β)))
    ?_ ?_ (integrable_const _) (Eventually.of_forall fun z => Ht.hI z (c s z))
  · filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact (cont_F μ H hP Ht c hτ hcs).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT H.hT] with τ hτ
    refine Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs]
    refine (abs_column_le μ H hP Ht hB₁0 hB₁ hτ z (c s z)).trans ?_
    have hP' := hMP z (mem_univ z)
    have hh' := hMh z (mem_univ z)
    have hc' := hcb s hs z
    have hMP0 : 0 ≤ MP := (norm_nonneg _).trans hP'
    have hTβ : 0 ≤ T ^ (1 - β) / (1 - β) :=
      div_nonneg (Real.rpow_nonneg H.hT.le _) (by linarith [H.hβ1])
    refine add_le_add (mul_le_mul (mul_le_mul hP' hc' (norm_nonneg _) hMP0) hh' (norm_nonneg _)
      (by positivity)) ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc' hB₁0) hTβ

omit [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
  [SecondCountableTopology X] [BorelSpace X] [FiniteDimensional ℝ V] H hP Ht hc in
include hcb in
theorem leibniz_hψb {B₁ : ℝ}
    (hB₁ : ∀ τ ∈ Ioc 0 T, ∀ (z : X) (v : V),
      |colPair μ P R h τ z v - colPair μ P Q Lh τ z v| ≤ ‖v‖ * B₁ * τ ^ (-β))
    (hB₁0 : 0 ≤ B₁) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) {τ : ℝ} (hτ : τ ∈ Ioo 0 T) :
    |∫ z, (colPair μ P R h τ z (c s z) - colPair μ P Q Lh τ z (c s z)) ∂μ| ≤
      (Mc * B₁ * μ.real univ) * τ ^ (-β) := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (Eventually.of_forall fun z => ?_)).trans_eq
    (by ring : Mc * B₁ * τ ^ (-β) * μ.real univ = _)
  rw [Real.norm_eq_abs]
  refine (hB₁ τ (Ioo_subset_Ioc_self hτ) z (c s z)).trans ?_
  have h2 : 0 ≤ τ ^ (-β) := Real.rpow_nonneg hτ.1.le _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hcb s hs z) hB₁0) h2

omit [TopologicalSpace.MetrizableSpace X] [FiniteDimensional ℝ V] H in
theorem leibniz_hφ₀c : ContinuousOn (fun s => ∫ z, P z (c s z) (h z) ∂μ) (Icc 0 T) := by
  rw [← univ_inter (Icc 0 T)]
  refine continuousOn_integral_of_continuousOn_inter μ isOpen_univ isClosed_Icc ?_
  rw [univ_inter]
  exact ((hP.comp continuous_snd).continuousOn.clm_apply hc).clm_apply
    (Ht.hh.comp continuous_snd).continuousOn

theorem leibniz_hψc : ContinuousOn (fun p : ℝ × ℝ =>
    ∫ z, (colPair μ P R h p.1 z (c p.2 z) - colPair μ P Q Lh p.1 z (c p.2 z)) ∂μ)
    (Ioo 0 T ×ˢ Icc 0 T) := by
  have hOC : (Ioo 0 T ×ˢ (univ : Set ℝ)) ∩ ((univ : Set ℝ) ×ˢ Icc 0 T) = Ioo 0 T ×ˢ Icc 0 T := by
    rw [prod_inter_prod, inter_univ, univ_inter]
  have hcq : ContinuousOn (fun q : (ℝ × ℝ) × X => c q.1.2 q.2) ((Ioo 0 T ×ˢ Icc 0 T) ×ˢ univ) :=
    hc.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd).continuousOn
      (fun q hq => ⟨hq.1.2, mem_univ _⟩)
  have hmap : ContinuousOn (fun q : (ℝ × ℝ) × X => ((q.1.1, q.2, c q.1.2 q.2) : ℝ × X × V))
      ((Ioo 0 T ×ˢ Icc 0 T) ×ˢ univ) :=
    (continuous_fst.comp continuous_fst).continuousOn.prodMk
      (continuous_snd.continuousOn.prodMk hcq)
  have hint : ContinuousOn (fun q : (ℝ × ℝ) × X =>
      colPair μ P R h q.1.1 q.2 (c q.1.2 q.2) - colPair μ P Q Lh q.1.1 q.2 (c q.1.2 q.2))
      ((Ioo 0 T ×ˢ Icc 0 T) ×ˢ univ) :=
    (continuousOn_colPair_diff μ H hP Ht).comp
      (f := fun q : (ℝ × ℝ) × X => ((q.1.1, q.2, c q.1.2 q.2) : ℝ × X × V)) hmap
      (fun q hq => ⟨hq.1.1.1, mem_univ _⟩)
  have key := continuousOn_integral_of_continuousOn_inter μ (isOpen_Ioo.prod isOpen_univ)
    (isClosed_univ.prod isClosed_Icc)
    (f := fun (p : ℝ × ℝ) (z : X) => colPair μ P R h p.1 z (c p.2 z) - colPair μ P Q Lh p.1 z (c p.2 z))
    (by rw [hOC]; exact hint)
  rw [hOC] at key
  exact key

include hMc0 hcb in
/-- **Derivative of the Volterra part of the Levi correction's pairing.** -/
theorem hasDerivAt_conv {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun r => ∫ s in (0 : ℝ)..r, (∫ z, colPair μ P Q h (r - s) z (c s z) ∂μ))
      ((∫ z, P z (c t z) (h z) ∂μ) +
        ∫ s in (0 : ℝ)..t, (∫ z, (colPair μ P R h (t - s) z (c s z) -
          colPair μ P Q Lh (t - s) z (c s z)) ∂μ)) t := by
  obtain ⟨B₁, hB₁0, hB₁⟩ := exists_deriv_bound μ H hP Ht
  exact VolterraLeibniz.hasDerivAt_integral
    (φ := fun τ s => ∫ z, colPair μ P Q h τ z (c s z) ∂μ)
    (ψ := fun τ s => ∫ z, (colPair μ P R h τ z (c s z) - colPair μ P Q Lh τ z (c s z)) ∂μ)
    (φ₀ := fun s => ∫ z, P z (c s z) (h z) ∂μ) H.hβ1
    (mul_nonneg (mul_nonneg hMc0 hB₁0) measureReal_nonneg)
    (fun s hs τ hτ => leibniz_hd μ H hP Ht c hc hMc0 hcb hB₁ hB₁0 hs hτ)
    (fun s hs => leibniz_h0 μ H hP Ht c hc hMc0 hcb hB₁ hB₁0 hs)
    (fun s hs τ hτ => leibniz_hψb μ c hcb hB₁ hB₁0 hs hτ)
    (leibniz_hψc μ H hP Ht c hc) (leibniz_hφ₀c μ hP Ht c hc) ht

end Leibniz

end Heat

section Main
variable {Q R : ℝ → X → X → (V →L[ℝ] V)} {T A a β : ℝ} (H : ParametrixHyp μ Q R T A a β)
include H

omit [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X]
  [FiniteDimensional ℝ V] in
/-- Row bound for the error: `∫ ‖R_τ(x, ·)‖ ≤ μ(X) A T^(a+β) τ^(−β)`. -/
theorem ParametrixHyp.hrowR :
    ∀ τ ∈ Ioc 0 T, ∀ x, ∫ z, ‖R τ x z‖ ∂μ ≤ (μ.real univ * A * T ^ (a + β)) * τ ^ (-β) := by
  intro τ hτ x
  have hint : Integrable (fun z => ‖R τ x z‖) μ := by
    refine integrable_of_continuous μ (Continuous.norm ?_)
    exact H.hRc.comp_continuous (f := fun z : X => ((τ, x, z) : ℝ × X × X))
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)) (fun _ => ⟨hτ.1, mem_univ _⟩)
  have h1 : ∫ z, ‖R τ x z‖ ∂μ ≤ ∫ _z, A * τ ^ a ∂μ :=
    integral_mono hint (integrable_const _) (fun z => H.hR τ hτ x z)
  rw [MeasureTheory.integral_const, smul_eq_mul] at h1
  have h2 : τ ^ a ≤ T ^ (a + β) * τ ^ (-β) := by
    have he : τ ^ a = τ ^ (a + β) * τ ^ (-β) := by
      rw [← Real.rpow_add hτ.1]; ring_nf
    rw [he]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hτ.1.le hτ.2
      (by linarith [H.ha, H.hβ0])) (Real.rpow_nonneg hτ.1.le _)
  have := H.hA
  calc _ ≤ μ.real univ * (A * τ ^ a) := h1
    _ ≤ μ.real univ * (A * (T ^ (a + β) * τ ^ (-β))) := by gcongr
    _ = _ := by ring

omit [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X]
  [FiniteDimensional ℝ V] in
theorem ParametrixHyp.hcolR :
    ∀ τ ∈ Ioc 0 T, ∀ z, ∫ x, ‖R τ x z‖ ∂μ ≤ (μ.real univ * A * T ^ (a + β)) * τ ^ (-β) := by
  intro τ hτ z
  refine (integral_norm_R_le μ H hτ z ?_).trans_eq (by ring)
  refine integrable_of_continuous μ (Continuous.norm ?_)
  exact H.hRc.comp_continuous (f := fun x : X => ((τ, x, z) : ℝ × X × X))
    (continuous_const.prodMk (continuous_id.prodMk continuous_const)) (fun _ => ⟨hτ.1, mem_univ _⟩)

/-- **Zero residual.** `R_t(x, y) b + S_t(x, y) b + ∫₀ᵗ ∫ R_{t−s}(x, z) S_s(z, y) b = 0`. -/
theorem ParametrixHyp.residual_zero {t : ℝ} (ht : t ∈ Ioc 0 T) (x y : X) (b : V) :
    R t x y b + kernelSeries μ R H.hRc t (x, y) b +
      ∫ s in (0 : ℝ)..t, (∫ z, R (t - s) x z (kernelSeries μ R H.hRc s (z, y) b) ∂μ) = 0 := by
  have h1 := kernelSeries_apply_eq μ (hR := H.hRc) H.hT H.hA H.ha H.hR ht x y
  have h2 : (∫ s in (0 : ℝ)..t, (∫ z, (R s x z).comp (kernelSeries μ R H.hRc (t - s) (z, y)) ∂μ)) =
      ∫ s in (0 : ℝ)..t, (∫ z, (R (t - s) x z).comp (kernelSeries μ R H.hRc s (z, y)) ∂μ) := by
    have h := intervalIntegral.integral_comp_sub_left
      (fun s => ∫ z, (R s x z).comp (kernelSeries μ R H.hRc (t - s) (z, y)) ∂μ) (a := 0) (b := t) t
    simp only [sub_sub_cancel, sub_self, sub_zero] at h
    exact h.symm
  rw [h2] at h1
  have h3 := H.conv_apply_of μ R H.hRc H.hrowR ht x y b
  rw [h1, sub_apply, neg_apply, h3]
  abel

/-- Interval integrability of a Volterra integral of column pairings, for a kernel with a weakly
singular column bound. -/
theorem intervalIntegrable_conv_colPair (hP : Continuous P) {k : X → V} (hk : Continuous k)
    {K : ℝ → X → X → (V →L[ℝ] V)}
    (hKc : ContinuousOn (fun q : ℝ × X × X => K q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ)) {A' : ℝ}
    (hcolK : ∀ τ ∈ Ioc 0 T, ∀ z, ∫ x, ‖K τ x z‖ ∂μ ≤ A' * τ ^ (-β))
    (c : ℝ → X → V) (hc : ContinuousOn (fun p : ℝ × X => c p.1 p.2) (Icc 0 T ×ˢ univ))
    {Mc : ℝ} (hcb : ∀ s ∈ Icc (0 : ℝ) T, ∀ z, ‖c s z‖ ≤ Mc) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    IntervalIntegrable (fun s => ∫ z, colPair μ P K k (t - s) z (c s z) ∂μ) volume 0 t := by
  obtain ⟨MP, hMP⟩ := isCompact_univ.exists_bound_of_continuousOn (E := V →L[ℝ] V →L[ℝ] ℝ)
    hP.continuousOn
  obtain ⟨Mk, hMk⟩ := isCompact_univ.exists_bound_of_continuousOn hk.continuousOn
  have hMP' : ∀ x, ‖P x‖ ≤ max MP 0 := fun x => (hMP x (mem_univ x)).trans (le_max_left _ _)
  have hMk' : ∀ x, ‖k x‖ ≤ max Mk 0 := fun x => (hMk x (mem_univ x)).trans (le_max_left _ _)
  have hβ1 := H.hβ1
  have hcont : ContinuousOn (fun q : ℝ × X => colPair μ P K k (t - q.1) q.2 (c q.1 q.2))
      (Ioo 0 t ×ˢ univ) := by
    have hmap : ContinuousOn (fun q : ℝ × X => ((t - q.1, q.2, c q.1 q.2) : ℝ × X × V))
        (Ioo 0 t ×ˢ univ) :=
      (continuous_const.sub continuous_fst).continuousOn.prodMk (continuous_snd.continuousOn.prodMk
        (hc.mono (prod_mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)) le_rfl)))
    exact (continuousOn_colPair μ hP hk hKc).comp hmap
      (fun q hq => ⟨show 0 < t - q.1 by linarith [hq.1.2], mem_univ _⟩)
  have hcs : ContinuousOn (fun s => ∫ z, colPair μ P K k (t - s) z (c s z) ∂μ) (Ioo 0 t) :=
    continuousOn_integral_of_continuousOn μ isOpen_Ioo hcont
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le]
  refine Integrable.mono' ((integrableOn_sub_rpow hβ1 ht.1).const_mul
    (μ.real univ * (max MP 0 * max Mk 0 * Mc * A')))
    (hcs.aestronglyMeasurable measurableSet_Ioo) ?_
  refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun s hs => ?_)
  have hτ : t - s ∈ Ioc 0 T := ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
  have hsI : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
  refine (norm_integral_le_of_norm_le_const (Eventually.of_forall fun z => ?_)).trans_eq
    (by ring : max MP 0 * max Mk 0 * Mc * (A' * (t - s) ^ (-β)) * μ.real univ = _)
  have hint : Integrable (fun x => ‖K (t - s) x z‖) μ := by
    refine integrable_of_continuous μ (Continuous.norm ?_)
    exact hKc.comp_continuous (f := fun x : X => ((t - s, x, z) : ℝ × X × X))
      (continuous_const.prodMk (continuous_id.prodMk continuous_const)) (fun _ => ⟨hτ.1, mem_univ _⟩)
  rw [Real.norm_eq_abs]
  refine (abs_colPair_le μ hMP' hMk' (t - s) z (c s z) hint).trans ?_
  have hc' := hcb s hsI z
  have hMc0 : 0 ≤ Mc := (norm_nonneg _).trans hc'
  have hI0 : 0 ≤ ∫ x, ‖K (t - s) x z‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
  calc max MP 0 * max Mk 0 * ‖c s z‖ * ∫ x, ‖K (t - s) x z‖ ∂μ
      ≤ max MP 0 * max Mk 0 * Mc * ∫ x, ‖K (t - s) x z‖ ∂μ := by gcongr
    _ ≤ max MP 0 * max Mk 0 * Mc * (A' * (t - s) ^ (-β)) := by
        gcongr; exact hcolK (t - s) hτ z

/-- The residual identity for the pairing: `⟨R_t col, h⟩ + ⟨S_t col, h⟩ + ⟨(R # S)_t col, h⟩ = 0`. -/
theorem ParametrixHyp.pairing_residual_zero (hP : Continuous P) {k : X → V} (hk : Continuous k)
    {t : ℝ} (ht : t ∈ Ioc 0 T) (y : X) (b : V) :
    colPair μ P R k t y b + (∫ z, P z (kernelSeries μ R H.hRc t (z, y) b) (k z) ∂μ) +
      ∫ s in (0 : ℝ)..t,
        (∫ z, colPair μ P R k (t - s) z (kernelSeries μ R H.hRc s (z, y) b) ∂μ) = 0 := by
  have hrow : ∀ τ ∈ Ioc 0 t, ∀ x, ∫ z, ‖R τ x z‖ ∂μ ≤
      (μ.real univ * A * T ^ (a + β)) * τ ^ (-β) := fun τ hτ x =>
    H.hrowR μ τ ⟨hτ.1, hτ.2.trans ht.2⟩ x
  have hc : ContinuousOn (fun p : ℝ × X => kernelSeries μ R H.hRc p.1 (p.2, y) b)
      (Icc 0 t ×ˢ univ) :=
    (H.continuousOn_column μ y b).mono (prod_mono (Icc_subset_Icc le_rfl ht.2) le_rfl)
  have hpc := pairing_conv μ P hP k hk H.hRc H.hβ1 ht.1 hrow
    (fun s z => kernelSeries μ R H.hRc s (z, y) b) hc
  have hRx : Continuous fun x => P x (R t x y b) (k x) := by
    have h1 : Continuous fun x => R t x y :=
      H.hRc.comp_continuous (f := fun x : X => ((t, x, y) : ℝ × X × X))
        (continuous_const.prodMk (continuous_id.prodMk continuous_const))
        (fun _ => ⟨ht.1, mem_univ _⟩)
    exact (hP.clm_apply (h1.clm_apply continuous_const)).clm_apply hk
  have hSx : Continuous fun x => P x (kernelSeries μ R H.hRc t (x, y) b) (k x) :=
    (hP.clm_apply (cont_c (c := fun s z => kernelSeries μ R H.hRc s (z, y) b)
      (H.continuousOn_column μ y b) ⟨ht.1.le, ht.2⟩)).clm_apply hk
  have hCx := integrable_pairing_conv μ P hP k hk H.hRc H.hβ1 ht.1 hrow
    (fun s z => kernelSeries μ R H.hRc s (z, y) b) hc
  simp only [colPair] at hpc ⊢
  rw [← hpc, ← integral_add (integrable_of_continuous μ hRx) (integrable_of_continuous μ hSx),
    ← integral_add (f := fun x => P x (R t x y b) (k x) + P x (kernelSeries μ R H.hRc t (x, y) b) (k x))
      (integrable_of_continuous μ (hRx.add hSx)) hCx]
  have hpt : ∀ x, P x (R t x y b) (k x) + P x (kernelSeries μ R H.hRc t (x, y) b) (k x) +
      P x (∫ s in (0 : ℝ)..t, (∫ z, R (t - s) x z (kernelSeries μ R H.hRc s (z, y) b) ∂μ)) (k x)
      = 0 := by
    intro x
    rw [← add_apply, ← add_apply, ← map_add, ← map_add, H.residual_zero μ ht x y b, map_zero,
      zero_apply]
  simp only [hpt, integral_zero]

/-- **The weak heat equation for the Levi correction, with zero residual.** -/
theorem ParametrixHyp.levi_hasDerivAt (hP : Continuous P) {h Lh : X → V}
    (Ht : WeakHeatTest μ P Q R T h Lh) (y : X) (b : V) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun r => colPair μ P (levi μ Q R H.hRc) h r y b)
      (-colPair μ P (levi μ Q R H.hRc) Lh t y b) t := by
  obtain ⟨CS, hCS0, hCS⟩ := H.exists_series_bound μ
  set c : ℝ → X → V := fun s z => kernelSeries μ R H.hRc s (z, y) b with hcdef
  have hc : ContinuousOn (fun p : ℝ × X => c p.1 p.2) (Icc 0 T ×ˢ univ) :=
    H.continuousOn_column μ y b
  have hcb : ∀ s ∈ Icc (0 : ℝ) T, ∀ z, ‖c s z‖ ≤ CS * ‖b‖ := fun s hs z =>
    ((kernelSeries μ R H.hRc s (z, y)).le_opNorm b).trans (mul_le_mul_of_nonneg_right
      ((BoundedContinuousFunction.norm_coe_le_norm _ _).trans (hCS s hs)) (norm_nonneg _))
  have hMc0 : 0 ≤ CS * ‖b‖ := by positivity
  have htI : t ∈ Ioc 0 T := ⟨ht.1, ht.2.le⟩
  have hderiv := (Ht.hW y b t ht).add (hasDerivAt_conv μ H hP Ht c hc hMc0 hcb ht)
  have heq : (fun r => colPair μ P (levi μ Q R H.hRc) h r y b) =ᶠ[𝓝 t] (fun r =>
      colPair μ P Q h r y b + ∫ s in (0 : ℝ)..r, (∫ z, colPair μ P Q h (r - s) z (c s z) ∂μ)) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    exact H.colPair_levi μ hP Ht.hh ⟨hr.1, hr.2.le⟩ y b
  refine (hderiv.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [H.colPair_levi μ hP Ht.hLh htI y b]
  have hA := intervalIntegrable_conv_colPair μ H hP Ht.hh H.hRc (H.hcolR μ) c hc hcb htI
  have hB := intervalIntegrable_conv_colPair μ H hP Ht.hLh H.hQc H.hcol c hc hcb htI
  have hsplit : ∫ s in (0 : ℝ)..t, (∫ z, (colPair μ P R h (t - s) z (c s z) -
      colPair μ P Q Lh (t - s) z (c s z)) ∂μ) =
      (∫ s in (0 : ℝ)..t, (∫ z, colPair μ P R h (t - s) z (c s z) ∂μ)) -
        ∫ s in (0 : ℝ)..t, (∫ z, colPair μ P Q Lh (t - s) z (c s z) ∂μ) := by
    rw [← intervalIntegral.integral_sub hA hB]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [show ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t by rw [ae_iff]; simp] with s hst hs
    rw [uIoc_of_le ht.1.le] at hs
    have hτ : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hst)
    have hsI : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.trans ht.2.le⟩
    have hcs := cont_c hc hsI
    have h1 : Continuous fun z => colPair μ P R h (t - s) z (c s z) :=
      (continuousOn_colPair μ hP Ht.hh H.hRc).comp_continuous
        (f := fun z : X => ((t - s, z, c s z) : ℝ × X × V))
        (continuous_const.prodMk (continuous_id.prodMk hcs)) (fun _ => ⟨hτ, mem_univ _⟩)
    have h2 : Continuous fun z => colPair μ P Q Lh (t - s) z (c s z) :=
      (continuousOn_colPair μ hP Ht.hLh H.hQc).comp_continuous
        (f := fun z : X => ((t - s, z, c s z) : ℝ × X × V))
        (continuous_const.prodMk (continuous_id.prodMk hcs)) (fun _ => ⟨hτ, mem_univ _⟩)
    exact integral_sub (integrable_of_continuous μ h1) (integrable_of_continuous μ h2)
  have hres := H.pairing_residual_zero μ hP Ht.hh htI y b
  rw [hsplit]
  linarith

/-- **The weak initial condition for the Levi correction.** -/
theorem ParametrixHyp.levi_tendsto (hP : Continuous P) {h Lh : X → V}
    (Ht : WeakHeatTest μ P Q R T h Lh) (y : X) (b : V) :
    Tendsto (fun r => colPair μ P (levi μ Q R H.hRc) h r y b) (𝓝[>] 0) (𝓝 (P y b (h y))) := by
  obtain ⟨CS, hCS0, hCS⟩ := H.exists_series_bound μ
  obtain ⟨B₁, hB₁0, hB₁⟩ := exists_deriv_bound μ H hP Ht
  obtain ⟨MP, hMP⟩ := isCompact_univ.exists_bound_of_continuousOn (E := V →L[ℝ] V →L[ℝ] ℝ)
    hP.continuousOn
  obtain ⟨Mh, hMh⟩ := isCompact_univ.exists_bound_of_continuousOn Ht.hh.continuousOn
  set c : ℝ → X → V := fun s z => kernelSeries μ R H.hRc s (z, y) b with hcdef
  set Mc := CS * ‖b‖
  have hcb : ∀ s ∈ Icc (0 : ℝ) T, ∀ z, ‖c s z‖ ≤ Mc := fun s hs z =>
    ((kernelSeries μ R H.hRc s (z, y)).le_opNorm b).trans (mul_le_mul_of_nonneg_right
      ((BoundedContinuousFunction.norm_coe_le_norm _ _).trans (hCS s hs)) (norm_nonneg _))
  have hMc0 : 0 ≤ Mc := by positivity
  have hβ1 := H.hβ1
  set C₀ := max MP 0 * Mc * max Mh 0 + Mc * B₁ * (T ^ (1 - β) / (1 - β))
  have hC₀ : ∀ τ ∈ Ioo 0 T, ∀ s ∈ Icc (0 : ℝ) T, ∀ z,
      |colPair μ P Q h τ z (c s z)| ≤ C₀ := by
    intro τ hτ s hs z
    refine (abs_column_le μ H hP Ht hB₁0 hB₁ hτ z (c s z)).trans ?_
    have hP' := (hMP z (mem_univ z)).trans (le_max_left MP 0)
    have hh' := (hMh z (mem_univ z)).trans (le_max_left Mh 0)
    have hc' := hcb s hs z
    have hTβ : 0 ≤ T ^ (1 - β) / (1 - β) :=
      div_nonneg (Real.rpow_nonneg H.hT.le _) (by linarith)
    refine add_le_add (mul_le_mul (mul_le_mul hP' hc' (norm_nonneg _) (le_max_right _ _)) hh'
      (norm_nonneg _) (by positivity)) ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc' hB₁0) hTβ
  have hI : ∀ r ∈ Ioo 0 T, ‖∫ s in (0 : ℝ)..r, (∫ z, colPair μ P Q h (r - s) z (c s z) ∂μ)‖ ≤
      C₀ * μ.real univ * r := by
    intro r hr
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const_ae (a := 0) (b := r)
      (C := C₀ * μ.real univ) (f := fun s => ∫ z, colPair μ P Q h (r - s) z (c s z) ∂μ) ?_
    · rwa [sub_zero, abs_of_pos hr.1] at h1
    filter_upwards [show ∀ᵐ s ∂(volume : Measure ℝ), s ≠ r by rw [ae_iff]; simp] with s hsr hs
    rw [uIoc_of_le hr.1.le] at hs
    have hτ : r - s ∈ Ioo 0 T :=
      ⟨sub_pos.mpr (lt_of_le_of_ne hs.2 hsr), by linarith [hs.1, hr.2]⟩
    exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact hC₀ (r - s) hτ s ⟨hs.1.le, hs.2.trans hr.2.le⟩ z)
  have hlim0 : Tendsto (fun r => ∫ s in (0 : ℝ)..r, (∫ z, colPair μ P Q h (r - s) z (c s z) ∂μ))
      (𝓝[>] 0) (𝓝 0) := by
    have hb : Tendsto (fun r : ℝ => C₀ * μ.real univ * r) (𝓝[>] 0) (𝓝 0) := by
      have h : Tendsto (fun r : ℝ => C₀ * μ.real univ * r) (𝓝 0) (𝓝 (C₀ * μ.real univ * 0)) :=
        tendsto_const_nhds.mul tendsto_id
      rw [mul_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [Ioo_mem_nhdsGT H.hT] with r hr
    exact hI r hr
  have hsum := (Ht.hI y b).add hlim0
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT H.hT] with r hr
  exact (H.colPair_levi μ hP Ht.hh ⟨hr.1, hr.2.le⟩ y b).symm

omit [SecondCountableTopology X] in
/-- **The Levi correction is close to the parametrix:** `‖E_t(x, y) − Q_t(x, y)‖ ≤ C t^(1+a−β)`. -/
theorem ParametrixHyp.exists_norm_levi_sub_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc 0 T, ∀ x y : X,
      ‖levi μ Q R H.hRc t x y - Q t x y‖ ≤ C * t ^ (1 + a - β) := by
  obtain ⟨CSa, hCSa0, hCSa⟩ := exists_norm_kernelSeries_le_rpow μ (hR := H.hRc) H.hT H.hA H.ha H.hR
  have hβ1 := H.hβ1
  have hA := H.hA
  have h1β : 0 < 1 - β := by linarith
  refine ⟨CSa * A / (1 - β), by positivity, fun t ht x y => ?_⟩
  rw [levi, add_sub_cancel_left]
  have hta : 0 ≤ t ^ a := Real.rpow_nonneg ht.1.le _
  have hbound : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ioc 0 t →
      ‖∫ z, (Q (t - s) x z).comp (kernelSeries μ R H.hRc s (z, y)) ∂μ‖ ≤
        CSa * t ^ a * A * (t - s) ^ (-β) := by
    filter_upwards [show ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t by rw [ae_iff]; simp] with s hst hs
    have hτ : t - s ∈ Ioc 0 T :=
      ⟨sub_pos.mpr (lt_of_le_of_ne hs.2 hst), by linarith [hs.1, ht.2]⟩
    have hsI : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.trans ht.2⟩
    have hSs : ‖kernelSeries μ R H.hRc s‖ ≤ CSa * t ^ a :=
      (hCSa s hsI).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hs.1.le hs.2 H.ha.le) hCSa0)
    have hint : Integrable (fun z => ‖Q (t - s) x z‖) μ := by
      refine integrable_of_continuous μ (Continuous.norm ?_)
      exact H.hQc.comp_continuous (f := fun z : X => ((t - s, x, z) : ℝ × X × X))
        (continuous_const.prodMk (continuous_const.prodMk continuous_id))
        (fun _ => ⟨hτ.1, mem_univ _⟩)
    calc _ ≤ ∫ z, ‖Q (t - s) x z‖ * (CSa * t ^ a) ∂μ :=
          norm_integral_le_of_norm_le (hint.mul_const _) (Eventually.of_forall fun z =>
            (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
              ((BoundedContinuousFunction.norm_coe_le_norm _ _).trans hSs) (norm_nonneg _)))
      _ = (∫ z, ‖Q (t - s) x z‖ ∂μ) * (CSa * t ^ a) := MeasureTheory.integral_mul_const _ _
      _ ≤ (A * (t - s) ^ (-β)) * (CSa * t ^ a) :=
          mul_le_mul_of_nonneg_right (H.hrow (t - s) hτ x) (by positivity)
      _ = CSa * t ^ a * A * (t - s) ^ (-β) := by ring
  have hgi : IntervalIntegrable (fun s : ℝ => CSa * t ^ a * A * (t - s) ^ (-β)) volume 0 t := by
    have h1 := (intervalIntegrable_rpow' (r := -β) (a := t - t) (b := t - 0) (by linarith)).comp_sub_left t
    simp only [sub_self, sub_zero] at h1
    exact h1.symm.const_mul _
  have hval : ∫ s in (0 : ℝ)..t, CSa * t ^ a * A * (t - s) ^ (-β) =
      CSa * t ^ a * A * (t ^ (1 - β) / (1 - β)) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun x => x ^ (-β)) t, sub_self, sub_zero,
      integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith : (-β + 1) ≠ 0), sub_zero,
      show -β + 1 = 1 - β by ring]
  refine (intervalIntegral.norm_integral_le_of_norm_le ht.1.le hbound hgi).trans (le_of_eq ?_)
  rw [hval, show 1 + a - β = a + (1 - β) by ring, Real.rpow_add ht.1]
  field_simp

end Main

end Column

end Volterra

end IndexTheory
