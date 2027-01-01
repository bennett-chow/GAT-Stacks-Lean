import IndexTheory.Analysis.VolterraDuhamel

/-!
# The Volterra series of a parametrix error on a compact space

`X` compact metrizable with a finite Borel measure `μ`, `V` a finite-dimensional normed space.
A kernel error `R : ℝ → X → X → (V →L V)` that is continuous on `(0, ∞) × X × X` and satisfies
`‖R_t(x, y)‖ ≤ A t^a` (`a > 0`) defines a continuous path `kernelHat R` of bounded continuous
kernels (zero for `t ≤ 0`). Its Volterra series `kernelSeries μ R` solves
`S_t = −R_t − ∫₀ᵗ R_s ∘ S_{t−s} ds` (kernel composition `(A ∘ B)(x, z) = ∫ A(x, y) B(y, z) dμ(y)`).
-/

noncomputable section

open Set Filter Topology MeasureTheory intervalIntegral
open scoped BoundedContinuousFunction

namespace IndexTheory

namespace Volterra

section KernelSeries

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A kernel family continuous for positive times, as a path of bounded continuous kernels
(zero for `t ≤ 0`). -/
def kernelHat (R : ℝ → X → X → (V →L[ℝ] V))
    (hR : ContinuousOn (fun q : ℝ × X × X => R q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ)) (t : ℝ) :
    X × X →ᵇ (V →L[ℝ] V) :=
  if h : 0 < t then
    BoundedContinuousFunction.mkOfCompact ⟨fun p => R t p.1 p.2,
      hR.comp_continuous (continuous_const.prodMk continuous_id : Continuous fun p : X × X => (t, p))
        (fun _ => ⟨h, mem_univ _⟩)⟩
  else 0

theorem kernelHat_apply {R : ℝ → X → X → (V →L[ℝ] V)}
    {hR : ContinuousOn (fun q : ℝ × X × X => R q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ)} {t : ℝ}
    (ht : 0 < t) (p : X × X) : kernelHat R hR t p = R t p.1 p.2 := by
  rw [kernelHat, dite_eq_left_of_eq_true (eq_true ht)]
  rfl

theorem kernelHat_of_nonpos {R : ℝ → X → X → (V →L[ℝ] V)}
    {hR : ContinuousOn (fun q : ℝ × X × X => R q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ)} {t : ℝ}
    (ht : t ≤ 0) : kernelHat R hR t = 0 := by
  rw [kernelHat, dite_eq_right_of_eq_false (eq_false (not_lt.mpr ht))]

theorem norm_kernelHat_le {R : ℝ → X → X → (V →L[ℝ] V)}
    {hR : ContinuousOn (fun q : ℝ × X × X => R q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ)} {A a T : ℝ}
    (hA0 : 0 ≤ A) (ha : 0 < a) (hA : ∀ t ∈ Ioc 0 T, ∀ x y, ‖R t x y‖ ≤ A * t ^ a)
    {t : ℝ} (ht : t ∈ Icc 0 T) : ‖kernelHat R hR t‖ ≤ A * t ^ a := by
  rcases ht.1.eq_or_lt with h0 | hpos
  · rw [← h0, kernelHat_of_nonpos le_rfl, Real.zero_rpow ha.ne', mul_zero]
    exact (norm_zero (E := X × X →ᵇ (V →L[ℝ] V))).le
  · refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun p => ?_
    rw [kernelHat_apply hpos]
    exact hA t ⟨hpos, ht.2⟩ p.1 p.2

/-- The path `kernelHat` is continuous when the error vanishes like `t^a` at `0`. -/
theorem continuous_kernelHat {R : ℝ → X → X → (V →L[ℝ] V)}
    {hR : ContinuousOn (fun q : ℝ × X × X => R q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ)} {A a T : ℝ}
    (hT : 0 < T) (hA0 : 0 ≤ A) (ha : 0 < a) (hA : ∀ t ∈ Ioc 0 T, ∀ x y, ‖R t x y‖ ≤ A * t ^ a) :
    Continuous (kernelHat R hR) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rcases lt_trichotomy t₀ 0 with hneg | hzero | hpos
  · refine continuousAt_const.congr (f := fun _ => (0 : X × X →ᵇ (V →L[ℝ] V))) ?_
    filter_upwards [Iio_mem_nhds hneg] with t ht
    rw [kernelHat_of_nonpos (le_of_lt ht)]
  · subst hzero
    show Tendsto (kernelHat R hR) (𝓝 0) (𝓝 (kernelHat R hR 0))
    refine (tendsto_iff_norm_sub_tendsto_zero (E := X × X →ᵇ (V →L[ℝ] V))).mpr ?_
    have hb : Tendsto (fun t : ℝ => A * |t| ^ a) (𝓝 0) (𝓝 0) := by
      have h := ((continuous_abs.rpow_const (fun _ => Or.inr ha.le)).const_mul A).tendsto 0
      simpa [Real.zero_rpow ha.ne'] using h
    refine squeeze_zero' (Eventually.of_forall fun t =>
      norm_nonneg (E := X × X →ᵇ (V →L[ℝ] V)) _) ?_ hb
    filter_upwards [Iio_mem_nhds hT] with t ht
    have e : kernelHat R hR t - kernelHat R hR 0 = kernelHat R hR t := by
      rw [kernelHat_of_nonpos (le_refl (0 : ℝ))]; exact sub_zero (kernelHat R hR t)
    rw [e]
    rcases le_or_gt t 0 with hle | hgt
    · rw [kernelHat_of_nonpos hle]
      exact (norm_zero (E := X × X →ᵇ (V →L[ℝ] V))).le.trans
        (mul_nonneg hA0 (Real.rpow_nonneg (abs_nonneg t) a))
    · rw [abs_of_pos hgt]
      exact norm_kernelHat_le hA0 ha hA ⟨hgt.le, (mem_Iio.mp ht).le⟩
  · -- a tube-lemma argument on the compact space `X × X`
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hP : ∀ p ∈ (univ : Set (X × X)), ∀ᶠ z : ℝ × (X × X) in 𝓝 (t₀, p),
        dist (R z.1 z.2.1 z.2.2) (R t₀ z.2.1 z.2.2) < ε / 2 := by
      intro p _
      have hf : ContinuousAt (fun q : ℝ × X × X => R q.1 q.2.1 q.2.2) (t₀, p) :=
        hR.continuousAt (prod_mem_nhds (Ioi_mem_nhds hpos) univ_mem)
      have hg : ContinuousAt (fun q : ℝ × X × X => R t₀ q.2.1 q.2.2) (t₀, p) :=
        (hf.comp (f := fun q : ℝ × X × X => (t₀, q.2))
          (continuousAt_const.prodMk continuousAt_snd)).congr (Eventually.of_forall fun _ => rfl)
      have h1 := Metric.tendsto_nhds.mp hf (ε / 4) (by linarith)
      have h2 := Metric.tendsto_nhds.mp hg (ε / 4) (by linarith)
      filter_upwards [h1, h2] with z hz1 hz2
      calc dist (R z.1 z.2.1 z.2.2) (R t₀ z.2.1 z.2.2)
          ≤ dist (R z.1 z.2.1 z.2.2) (R t₀ p.1 p.2) + dist (R t₀ z.2.1 z.2.2) (R t₀ p.1 p.2) :=
            dist_triangle_right _ _ _
        _ < ε / 4 + ε / 4 := add_lt_add hz1 hz2
        _ = ε / 2 := by ring
    filter_upwards [isCompact_univ.eventually_forall_of_forall_eventually
      (P := fun t (p : X × X) => dist (R t p.1 p.2) (R t₀ p.1 p.2) < ε / 2) hP, Ioi_mem_nhds hpos]
      with t ht htpos
    refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (by linarith)).mpr fun p => ?_)
      (by linarith : ε / 2 < ε)
    rw [kernelHat_apply htpos, kernelHat_apply hpos]
    exact (ht p (mem_univ _)).le

variable [TopologicalSpace.MetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasure μ] [FiniteDimensional ℝ V]

/-- The kernel composition `(A ∘ B)(x, z) = ∫ A(x, y) ∘ B(y, z) dμ(y)`, as a bounded bilinear map
on bounded continuous kernels with values in `V →L V`. -/
abbrev kcomp (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :=
  kernelComp μ (ContinuousLinearMap.compL ℝ V V V)

/-- The Volterra series `S` of the error `R`: `S_t = −R_t − ∫₀ᵗ R_s ∘ S_{t−s} ds`. -/
def kernelSeries (R : ℝ → X → X → (V →L[ℝ] V))
    (hR : ContinuousOn (fun q : ℝ × X × X => R q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ)) :
    ℝ → X × X →ᵇ (V →L[ℝ] V) :=
  series (kcomp μ V).flip (kernelHat (fun t x y => -R t x y) hR.neg)

section Bounds
variable {R : ℝ → X → X → (V →L[ℝ] V)}
  {hR : ContinuousOn (fun q : ℝ × X × X => R q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ)} {A a T : ℝ}

omit [TopologicalSpace.MetrizableSpace X] [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ V]
  in
theorem norm_kernelHat_neg_le (hA0 : 0 ≤ A) (ha : 0 < a)
    (hA : ∀ t ∈ Ioc 0 T, ∀ x y, ‖R t x y‖ ≤ A * t ^ a) :
    ∀ s ∈ Icc 0 T, ‖kernelHat (fun t x y => -R t x y) hR.neg s‖ ≤ A * T ^ a := by
  intro s hs
  refine (norm_kernelHat_le hA0 ha (fun t ht x y => ?_) hs).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs.1 hs.2 ha.le) hA0)
  rw [norm_neg]
  exact hA t ht x y

omit [TopologicalSpace.MetrizableSpace X] [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ V]
  in
theorem continuous_kernelHat_neg (hT : 0 < T) (hA0 : 0 ≤ A) (ha : 0 < a)
    (hA : ∀ t ∈ Ioc 0 T, ∀ x y, ‖R t x y‖ ≤ A * t ^ a) :
    Continuous (kernelHat (fun t x y => -R t x y) hR.neg) :=
  continuous_kernelHat hT hA0 ha (fun t ht x y => by rw [norm_neg]; exact hA t ht x y)

/-- The Volterra series is bounded on `[0, T]`. -/
theorem norm_kernelSeries_le (hT : 0 < T) (hA0 : 0 ≤ A) (ha : 0 < a)
    (hA : ∀ t ∈ Ioc 0 T, ∀ x y, ‖R t x y‖ ≤ A * t ^ a) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖kernelSeries μ R hR t‖ ≤ A * T ^ a * Real.exp (‖(kcomp μ V).flip‖ * (A * T ^ a) * T) :=
  norm_series_le _ (mul_nonneg hA0 (Real.rpow_nonneg hT.le _))
    (norm_kernelHat_neg_le (hR := hR) hA0 ha hA) ht

theorem continuousOn_kernelSeries (hT : 0 < T) (hA0 : 0 ≤ A) (ha : 0 < a)
    (hA : ∀ t ∈ Ioc 0 T, ∀ x y, ‖R t x y‖ ≤ A * t ^ a) :
    ContinuousOn (kernelSeries μ R hR) (Icc 0 T) :=
  continuousOn_series _ (continuous_kernelHat_neg (hR := hR) hT hA0 ha hA)
    (mul_nonneg hA0 (Real.rpow_nonneg hT.le _)) (norm_kernelHat_neg_le (hR := hR) hA0 ha hA)

/-- The Volterra equation, as kernels: `S_t = R⁻_t + ∫₀ᵗ R⁻_s ∘ S_{t−s} ds` with `R⁻ = −R`. -/
theorem kernelSeries_eq (hT : 0 < T) (hA0 : 0 ≤ A) (ha : 0 < a)
    (hA : ∀ t ∈ Ioc 0 T, ∀ x y, ‖R t x y‖ ≤ A * t ^ a) {t : ℝ} (ht : t ∈ Icc 0 T) :
    kernelSeries μ R hR t = kernelHat (fun t x y => -R t x y) hR.neg t +
      ∫ s in (0 : ℝ)..t, kcomp μ V (kernelHat (fun t x y => -R t x y) hR.neg s)
        (kernelSeries μ R hR (t - s)) := by
  have h := series_eq (kcomp μ V).flip (continuous_kernelHat_neg (hR := hR) hT hA0 ha hA)
    (mul_nonneg hA0 (Real.rpow_nonneg hT.le _)) (norm_kernelHat_neg_le (hR := hR) hA0 ha hA) ht
  rw [kernelSeries, h, conv]
  rfl

/-- The Volterra series vanishes like `t^a`: `‖S_t‖ ≤ C t^a` on `[0, T]`. -/
theorem exists_norm_kernelSeries_le_rpow (hT : 0 < T) (hA0 : 0 ≤ A) (ha : 0 < a)
    (hA : ∀ t ∈ Ioc 0 T, ∀ x y, ‖R t x y‖ ≤ A * t ^ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ‖kernelSeries μ R hR t‖ ≤ C * t ^ a := by
  set CS := A * T ^ a * Real.exp (‖(kcomp μ V).flip‖ * (A * T ^ a) * T)
  have hCS : 0 ≤ CS := by positivity
  refine ⟨A + ‖kcomp μ V‖ * A * CS * T, by positivity, fun t ht => ?_⟩
  have hta : 0 ≤ t ^ a := Real.rpow_nonneg ht.1 _
  rw [kernelSeries_eq μ hT hA0 ha hA ht]
  have h1 : ‖kernelHat (fun t x y => -R t x y) hR.neg t‖ ≤ A * t ^ a :=
    norm_kernelHat_le hA0 ha (fun s hs x y => by rw [norm_neg]; exact hA s hs x y) ht
  have h2 : ‖∫ s in (0 : ℝ)..t, kcomp μ V (kernelHat (fun t x y => -R t x y) hR.neg s)
      (kernelSeries μ R hR (t - s))‖ ≤ ‖kcomp μ V‖ * (A * t ^ a) * CS * |t - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    rw [uIoc_of_le ht.1] at hs
    have hs' : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
    have hk : ‖kernelHat (fun t x y => -R t x y) hR.neg s‖ ≤ A * t ^ a :=
      (norm_kernelHat_le hA0 ha (fun s hs x y => by rw [norm_neg]; exact hA s hs x y) hs').trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs.1.le hs.2 ha.le) hA0)
    have hS := norm_kernelSeries_le μ (hR := hR) hT hA0 ha hA
      (show t - s ∈ Icc 0 T from ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩)
    calc _ ≤ ‖kcomp μ V‖ * ‖kernelHat (fun t x y => -R t x y) hR.neg s‖ *
          ‖kernelSeries μ R hR (t - s)‖ := (kcomp μ V).le_opNorm₂ _ _
      _ ≤ ‖kcomp μ V‖ * (A * t ^ a) * CS :=
          mul_le_mul (mul_le_mul_of_nonneg_left hk (norm_nonneg (kcomp μ V))) hS
            (norm_nonneg (E := X × X →ᵇ (V →L[ℝ] V)) _)
            (mul_nonneg (norm_nonneg (kcomp μ V)) (mul_nonneg hA0 hta))
  rw [sub_zero, abs_of_nonneg ht.1] at h2
  calc _ ≤ ‖kernelHat (fun t x y => -R t x y) hR.neg t‖ +
        ‖∫ s in (0 : ℝ)..t, kcomp μ V (kernelHat (fun t x y => -R t x y) hR.neg s)
          (kernelSeries μ R hR (t - s))‖ := norm_add_le (E := X × X →ᵇ (V →L[ℝ] V)) _ _
    _ ≤ A * t ^ a + ‖kcomp μ V‖ * (A * t ^ a) * CS * t := add_le_add h1 h2
    _ ≤ A * t ^ a + ‖kcomp μ V‖ * (A * t ^ a) * CS * T := by
        gcongr; exact ht.2
    _ = (A + ‖kcomp μ V‖ * A * CS * T) * t ^ a := by ring

/-- The Volterra equation pointwise: for `0 < t ≤ T`,
`S_t(x, z) = −R_t(x, z) − ∫₀ᵗ ∫ R_s(x, y) ∘ S_{t−s}(y, z) dμ(y) ds`. -/
theorem kernelSeries_apply_eq (hT : 0 < T) (hA0 : 0 ≤ A) (ha : 0 < a)
    (hA : ∀ t ∈ Ioc 0 T, ∀ x y, ‖R t x y‖ ≤ A * t ^ a) {t : ℝ} (ht : t ∈ Ioc 0 T) (x z : X) :
    kernelSeries μ R hR t (x, z) = -R t x z -
      ∫ s in (0 : ℝ)..t, ∫ y, (R s x y).comp (kernelSeries μ R hR (t - s) (y, z)) ∂μ := by
  have htI : t ∈ Icc 0 T := ⟨ht.1.le, ht.2⟩
  have hSc := continuousOn_kernelSeries μ (hR := hR) hT hA0 ha hA
  have hint : IntervalIntegrable (fun s => kcomp μ V (kernelHat (fun t x y => -R t x y) hR.neg s)
      (kernelSeries μ R hR (t - s))) volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    have hk : Continuous fun s => kcomp μ V (kernelHat (fun t x y => -R t x y) hR.neg s) :=
      (kcomp μ V).continuous.comp (continuous_kernelHat_neg (hR := hR) hT hA0 ha hA)
    refine hk.continuousOn.clm_apply (hSc.comp (continuous_const.sub continuous_id).continuousOn ?_)
    intro s hs
    rw [uIcc_of_le ht.1.le] at hs
    exact ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
  set F : ℝ → X × X →ᵇ (V →L[ℝ] V) := fun s => kcomp μ V
    (kernelHat (fun t x y => -R t x y) hR.neg s) (kernelSeries μ R hR (t - s)) with hF
  have e1 : kernelSeries μ R hR t (x, z) =
      kernelHat (fun t x y => -R t x y) hR.neg t (x, z) + (∫ s in (0 : ℝ)..t, F s) (x, z) := by
    rw [kernelSeries_eq μ hT hA0 ha hA htI]; rfl
  have e2 : (∫ s in (0 : ℝ)..t, F s) (x, z) = ∫ s in (0 : ℝ)..t, F s (x, z) :=
    ((BoundedContinuousFunction.evalCLM ℝ ((x, z) : X × X)).intervalIntegral_comp_comm hint).symm
  have e3 : ∀ s ∈ Ioc (0 : ℝ) t,
      F s (x, z) = -∫ y, (R s x y).comp (kernelSeries μ R hR (t - s) (y, z)) ∂μ := by
    intro s hs
    rw [hF, kernelComp_apply]
    rw [← MeasureTheory.integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    show (ContinuousLinearMap.compL ℝ V V V) (kernelHat (fun t x y => -R t x y) hR.neg s (x, y))
      (kernelSeries μ R hR (t - s) (y, z)) = -(R s x y).comp (kernelSeries μ R hR (t - s) (y, z))
    rw [ContinuousLinearMap.compL_apply, kernelHat_apply hs.1, ContinuousLinearMap.neg_comp]
  have e4 : ∫ s in (0 : ℝ)..t, F s (x, z) =
      ∫ s in (0 : ℝ)..t, -∫ y, (R s x y).comp (kernelSeries μ R hR (t - s) (y, z)) ∂μ := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs => ?_)
    rw [uIoc_of_le ht.1.le] at hs
    exact e3 s hs
  rw [e1, e2, e4, kernelHat_apply ht.1, intervalIntegral.integral_neg, sub_eq_add_neg]

/-- Joint continuity of the Volterra series on `[0, T] × X × X`. -/
theorem continuousOn_kernelSeries_apply (hT : 0 < T) (hA0 : 0 ≤ A) (ha : 0 < a)
    (hA : ∀ t ∈ Ioc 0 T, ∀ x y, ‖R t x y‖ ≤ A * t ^ a) :
    ContinuousOn (fun q : ℝ × X × X => kernelSeries μ R hR q.1 (q.2.1, q.2.2))
      (Icc 0 T ×ˢ univ) :=
  continuous_eval.comp_continuousOn
    (((continuousOn_kernelSeries μ (hR := hR) hT hA0 ha hA).comp continuous_fst.continuousOn
      (fun _ hq => hq.1)).prodMk continuous_snd.continuousOn)

end Bounds

end KernelSeries

end Volterra

end IndexTheory
