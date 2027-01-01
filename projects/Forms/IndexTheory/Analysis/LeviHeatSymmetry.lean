import IndexTheory.Analysis.KernelWeakInitial
import IndexTheory.Analysis.HeatGraphClosure
import IndexTheory.Analysis.VolterraLeviContinuity

/-!
# Symmetry and the semigroup law of the Levi heat kernel

For a parametrix `Q` with error `R` (`Volterra.ParametrixHyp`) and `E = levi Q R`, assume a core `S`
of test pairs `(h, D²h)` with:

* (a) the `Q`-columns and (R2) the `R`-columns lie in `S`, with continuous `D²_x`-kernels `QL`, `RL`
  (`RL_t → 0` uniformly as `t → 0⁺`, no rate);
* (b) the `x`-side identity `∂_τ Q = R − QL` pointwise;
* (c) the `y`-side identity `∂_τ ∫ Q_τ(x, z) h(z) = −∫ Q_τ(x, z) (D²h)(z) + ∫ R′_τ(x, z) h(z)` for `h ∈ S`;
* (d) a weakly singular bound for `R′` composed with the error: `‖∫ R′_τ(x, z) R_t(z, y)‖ ≤ A′ τ^{−β}`
  (`R′` itself may be more singular; it only acts on Volterra columns, which are built from `R`);
* every pair of `S` is a weak heat test of `Q` (`Volterra.WeakHeatTest`);
* the tests of `S` separate, through the pairing `P`, the continuous `v` with `N_x v(x) = 0`, for
  some family `N_x` that annihilates `Q` and `R` on the left (`N = 0`: plain separation; for a
  degenerate fibre such as the Whitney fibre, `N_x = 1 − π_x` and only `im π`-valued `v` occur).

Then `E` satisfies the hypotheses of the energy argument on `(0, T/2)`, hence
`P_y(b, E_t(y, y′) b′) = P_{y′}(b′, E_t(y′, y) b)` and
`P_y(b, E_{t+s}(y, y′) b′) = ∫ P_x(E_s(x, y) b, E_t(x, y′) b′) dμ(x)`.
-/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped BoundedContinuousFunction

namespace IndexTheory

namespace LeviHeat

open KernelBCF

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {P : X → V →L[ℝ] V →L[ℝ] ℝ} {Q R : ℝ → X → X → (V →L[ℝ] V)} {T A a β : ℝ}

/-- The Levi correction frozen after time `T/2` (so that it is continuous for all positive times). -/
def leviT (H : Volterra.ParametrixHyp μ Q R T A a β) (t : ℝ) (x y : X) : V →L[ℝ] V :=
  Volterra.levi μ Q R H.hRc (min t (T / 2)) x y

omit [SecondCountableTopology X] in
theorem leviT_eq (H : Volterra.ParametrixHyp μ Q R T A a β) {t : ℝ} (ht : t ≤ T / 2) (x y : X) :
    leviT μ H t x y = Volterra.levi μ Q R H.hRc t x y := by
  rw [leviT, min_eq_left ht]

theorem continuousOn_leviT (H : Volterra.ParametrixHyp μ Q R T A a β) :
    ContinuousOn (fun q : ℝ × X × X => leviT μ H q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ) := by
  have hT := H.hT
  refine (H.continuousOn_levi μ).comp
    ((continuous_fst.min continuous_const).prodMk continuous_snd).continuousOn ?_
  intro q hq
  exact ⟨⟨lt_min hq.1 (by linarith), (min_le_right _ _).trans_lt (by linarith)⟩, mem_univ _⟩

/-- The column bound for the frozen Levi correction. -/
theorem exists_colb (H : Volterra.ParametrixHyp μ Q R T A a β) :
    ∃ C, 0 ≤ C ∧ ∀ r ∈ Ioc 0 (T / 2), ∀ y, ∫ x, ‖leviT μ H r x y‖ ∂μ ≤ C * r ^ (-β) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := H.exists_norm_levi_sub_le μ
  have hT := H.hT
  have hA := H.hA
  have hTa : 0 ≤ T ^ (1 + a) := Real.rpow_nonneg hT.le _
  refine ⟨A + μ.real univ * C₁ * T ^ (1 + a), by positivity, fun r hr y => ?_⟩
  have hrT : r ∈ Ioc 0 T := ⟨hr.1, hr.2.trans (by linarith)⟩
  have hcont : Continuous fun x => ‖leviT μ H r x y‖ :=
    ((continuousOn_leviT μ H).comp_continuous (f := fun x : X => ((r, x, y) : ℝ × X × X))
      (continuous_const.prodMk (continuous_id.prodMk continuous_const))
      (fun _ => ⟨hr.1, mem_univ _⟩)).norm
  have hQi : Integrable (fun x => ‖Q r x y‖) μ :=
    integrable_of_continuous' μ ((H.hQc.comp_continuous (f := fun x : X => ((r, x, y) : ℝ × X × X))
      (continuous_const.prodMk (continuous_id.prodMk continuous_const))
      (fun _ => ⟨hr.1, mem_univ _⟩)).norm)
  have hpt : ∀ x, ‖leviT μ H r x y‖ ≤ ‖Q r x y‖ + C₁ * r ^ (1 + a - β) := fun x => by
    rw [leviT_eq μ H hr.2]
    have h1 := hC₁ r hrT x y
    have h2 : ‖Volterra.levi μ Q R H.hRc r x y‖ ≤
        ‖Volterra.levi μ Q R H.hRc r x y - Q r x y‖ + ‖Q r x y‖ := by
      have := norm_add_le (Volterra.levi μ Q R H.hRc r x y - Q r x y) (Q r x y)
      rwa [sub_add_cancel] at this
    linarith
  have hpow : r ^ (1 + a - β) ≤ T ^ (1 + a) * r ^ (-β) := by
    rw [show 1 + a - β = (1 + a) + (-β) by ring, Real.rpow_add hr.1]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hr.1.le (hr.2.trans (by linarith)) (by linarith [H.ha]))
      (Real.rpow_nonneg hr.1.le _)
  calc ∫ x, ‖leviT μ H r x y‖ ∂μ ≤ ∫ x, (‖Q r x y‖ + C₁ * r ^ (1 + a - β)) ∂μ :=
        integral_mono (integrable_of_continuous' μ hcont) (hQi.add (integrable_const _)) hpt
    _ = (∫ x, ‖Q r x y‖ ∂μ) + μ.real univ * (C₁ * r ^ (1 + a - β)) := by
        rw [integral_add hQi (integrable_const _), MeasureTheory.integral_const, smul_eq_mul]
    _ ≤ A * r ^ (-β) + μ.real univ * (C₁ * (T ^ (1 + a) * r ^ (-β))) :=
        add_le_add (H.hcol r hrT y)
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hC₁0) measureReal_nonneg)
    _ = (A + μ.real univ * C₁ * T ^ (1 + a)) * r ^ (-β) := by ring

omit [SecondCountableTopology X] in
/-- A family `N_x` annihilating the error `R` on the left annihilates its Volterra series. -/
theorem comp_kernelSeries_eq_zero {N : X → V →L[ℝ] V}
    (hRc : ContinuousOn (fun q : ℝ × X × X => R q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ))
    (hNR : ∀ τ, 0 < τ → ∀ x z, (N x).comp (R τ x z) = 0) (s : ℝ) (x y : X) :
    (N x).comp (Volterra.kernelSeries μ R hRc s (x, y)) = 0 := by
  set Rh := Volterra.kernelHat (fun t x y => -R t x y) hRc.neg with hRh
  have hH : ∀ t z, (N x).comp (Rh t (x, z)) = 0 := by
    intro t z
    by_cases ht : 0 < t
    · rw [hRh, Volterra.kernelHat_apply ht]
      simp only [ContinuousLinearMap.comp_neg, hNR t ht x z, neg_zero]
    · rw [hRh, Volterra.kernelHat_of_nonpos (not_lt.mp ht)]
      simp
  set Φ : (X × X →ᵇ (V →L[ℝ] V)) →L[ℝ] (V →L[ℝ] V) :=
    (ContinuousLinearMap.compL ℝ V V V (N x)).comp (BoundedContinuousFunction.evalCLM ℝ (x, y))
    with hΦ
  have hΦa : ∀ K, Φ K = (N x).comp (K (x, y)) := fun K => rfl
  have hcomp : ∀ t (B : X × X →ᵇ (V →L[ℝ] V)), Φ (Volterra.kcomp μ V (Rh t) B) = 0 := by
    intro t B
    rw [hΦa, Volterra.kernelComp_apply]
    by_cases hi : Integrable (fun z => (ContinuousLinearMap.compL ℝ V V V) (Rh t (x, z)) (B (z, y))) μ
    · have := (ContinuousLinearMap.compL ℝ V V V (N x)).integral_comp_comm hi
      refine this.symm.trans ?_
      have h0 : ∀ z, (ContinuousLinearMap.compL ℝ V V V (N x))
          ((ContinuousLinearMap.compL ℝ V V V) (Rh t (x, z)) (B (z, y))) = 0 := fun z => by
        simp only [ContinuousLinearMap.compL_apply]
        rw [← ContinuousLinearMap.comp_assoc, hH t z, ContinuousLinearMap.zero_comp]
      simp only [h0, integral_zero]
    · rw [integral_undef hi, ContinuousLinearMap.comp_zero]
  have hiter : ∀ k t, Φ (Volterra.iter (Volterra.kcomp μ V).flip Rh k t) = 0 := by
    intro k t
    cases k with
    | zero =>
      rw [Volterra.iter_zero, hΦa]
      exact hH t y
    | succ k =>
      rw [Volterra.iter_succ, Volterra.conv]
      by_cases hi : IntervalIntegrable (fun r => (Volterra.kcomp μ V).flip
          (Volterra.iter (Volterra.kcomp μ V).flip Rh k (t - r)) (Rh r)) volume 0 t
      · rw [← Φ.intervalIntegral_comp_comm hi]
        have h0 : ∀ r, Φ ((Volterra.kcomp μ V).flip
            (Volterra.iter (Volterra.kcomp μ V).flip Rh k (t - r)) (Rh r)) = 0 := fun r => by
          rw [ContinuousLinearMap.flip_apply]
          exact hcomp r _
        simp only [h0, intervalIntegral.integral_zero]
      · rw [intervalIntegral.integral_undef hi, map_zero]
  have hser : Φ (Volterra.kernelSeries μ R hRc s) = 0 := by
    change Φ (∑' k, Volterra.iter (Volterra.kcomp μ V).flip Rh k s) = 0
    by_cases hs : Summable fun k => Volterra.iter (Volterra.kcomp μ V).flip Rh k s
    · rw [Φ.map_tsum hs]
      simp only [hiter, tsum_zero]
    · rw [tsum_eq_zero_of_not_summable hs, map_zero]
  exact hser

omit [SecondCountableTopology X] in
theorem kernelSeries_zero (H : Volterra.ParametrixHyp μ Q R T A a β) :
    Volterra.kernelSeries μ R H.hRc 0 = 0 := by
  obtain ⟨C, _, hC⟩ := Volterra.exists_norm_kernelSeries_le_rpow μ (hR := H.hRc) H.hT H.hA H.ha
    H.hR
  have h := hC 0 ⟨le_rfl, H.hT.le⟩
  rw [Real.zero_rpow H.ha.ne', mul_zero] at h
  exact (norm_le_zero_iff (E := X × X →ᵇ (V →L[ℝ] V))).mp h

/-- **`R′` on the Volterra columns.** A weakly singular bound on `R′` composed with the error `R`
gives the same bound for `R′_τ` applied to the columns `c_s = S_s(·, y) b`, uniformly in `s`. -/
theorem exists_norm_opHat_seriesCol_le (H : Volterra.ParametrixHyp μ Q R T A a β)
    {R' : ℝ → X → X → (V →L[ℝ] V)}
    (hR'c : ContinuousOn (fun q : ℝ × X × X => R' q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ)) {A' : ℝ}
    (hA' : 0 ≤ A')
    (hR'R : ∀ τ ∈ Ioc 0 T, ∀ t ∈ Ioc 0 T, ∀ x y,
      ‖∫ z, (R' τ x z).comp (R t z y) ∂μ‖ ≤ A' * τ ^ (-β)) (y : X) (b : V) :
    ∃ B', ∀ s ∈ Ico 0 T, ∀ τ ∈ Ioc 0 T,
      ‖opHat μ R' hR'c τ (kcolL y b (Volterra.kernelSeries μ R H.hRc s))‖ ≤ B' * τ ^ (-β) := by
  have hT := H.hT
  obtain ⟨Mc, hMc⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_seriesCol μ H y b)
  set M := max Mc 0 with hMdef
  have hM0 : 0 ≤ M := le_max_right _ _
  have hMc' : ∀ s ∈ Icc 0 T, ‖kcolL y b (Volterra.kernelSeries μ R H.hRc s)‖ ≤ M :=
    fun s hs => (hMc s hs).trans (le_max_left _ _)
  have hRcont : Continuous (opHat μ R H.hRc) :=
    (kOp μ).continuous.comp (Volterra.continuous_kernelHat H.hT H.hA H.ha H.hR)
  -- the composed kernel
  have hcomp : ∀ τ ∈ Ioc 0 T, ∀ t ∈ Ioc 0 T, ∀ x w,
      ‖Volterra.kcomp μ V (Volterra.kernelHat R' hR'c τ) (Volterra.kernelHat R H.hRc t) (x, w)‖ ≤
        A' * τ ^ (-β) := by
    intro τ hτ t ht x w
    rw [Volterra.kernelComp_apply]
    simp only [Volterra.kernelHat_apply hτ.1, Volterra.kernelHat_apply ht.1,
      ContinuousLinearMap.compL_apply]
    exact hR'R τ hτ t ht x w
  refine ⟨A' * ‖b‖ + μ.real univ * A' * M * T, fun s hs τ hτ => ?_⟩
  have hpow : 0 ≤ τ ^ (-β) := Real.rpow_nonneg hτ.1.le _
  have hμ : 0 ≤ μ.real univ := measureReal_nonneg
  have hB0 : 0 ≤ A' * ‖b‖ + μ.real univ * A' * M * T := by positivity
  rcases hs.1.eq_or_lt with h0 | hpos
  · subst h0
    rw [kernelSeries_zero μ H, map_zero, map_zero, norm_zero]
    positivity
  have hsT : s ∈ Ioo 0 T := ⟨hpos, hs.2⟩
  have hsub : uIcc 0 s ⊆ Icc 0 T := by
    rw [uIcc_of_le hpos.le]
    exact Icc_subset_Icc le_rfl hsT.2.le
  have hi1 : IntervalIntegrable (fun r => opHat μ R H.hRc (s - r)
      (kcolL y b (Volterra.kernelSeries μ R H.hRc r))) volume 0 s :=
    ((hRcont.comp_continuousOn (continuous_const.sub continuous_id).continuousOn).clm_apply
      ((continuousOn_seriesCol μ H y b).mono hsub)).intervalIntegrable
  rw [volterra_col μ H y b hsT, map_sub, map_neg,
    ← (opHat μ R' hR'c τ).intervalIntegral_comp_comm hi1]
  -- the first term
  have h1 : ‖opHat μ R' hR'c τ (kcolL y b (Volterra.kernelHat R H.hRc s))‖ ≤
      A' * ‖b‖ * τ ^ (-β) := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x => ?_
    rw [opHat_apply μ hR'c hτ.1]
    have hcz : Continuous fun z => (R' τ x z).comp (R s z y) :=
      (hR'c.comp_continuous (continuous_const.prodMk (continuous_const.prodMk continuous_id))
        (fun _ => ⟨hτ.1, mem_univ _⟩)).clm_comp
      (H.hRc.comp_continuous (continuous_const.prodMk (continuous_id.prodMk continuous_const))
        (fun _ => ⟨hpos, mem_univ _⟩))
    have e : ∫ z, R' τ x z (kcolL y b (Volterra.kernelHat R H.hRc s) z) ∂μ =
        (∫ z, (R' τ x z).comp (R s z y) ∂μ) b := by
      rw [ContinuousLinearMap.integral_apply (integrable_of_continuous' μ hcz)]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [kcolL_apply, Volterra.kernelHat_apply hpos, ContinuousLinearMap.comp_apply]
    rw [e]
    refine ((ContinuousLinearMap.le_opNorm _ b).trans ?_)
    calc ‖∫ z, (R' τ x z).comp (R s z y) ∂μ‖ * ‖b‖ ≤ A' * τ ^ (-β) * ‖b‖ :=
          mul_le_mul_of_nonneg_right (hR'R τ hτ s ⟨hpos, hsT.2.le⟩ x y) (norm_nonneg _)
      _ = A' * ‖b‖ * τ ^ (-β) := by ring
  -- the integral term
  have h2 : ‖∫ r in (0 : ℝ)..s, opHat μ R' hR'c τ (opHat μ R H.hRc (s - r)
      (kcolL y b (Volterra.kernelSeries μ R H.hRc r)))‖ ≤
      μ.real univ * (A' * τ ^ (-β)) * M * |s - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => ?_
    rw [uIoc_of_le hpos.le] at hr
    have hcr := hMc' r ⟨hr.1.le, hr.2.trans hsT.2.le⟩
    rcases (sub_nonneg.mpr hr.2).eq_or_lt with hz | hsr
    · have hz0 : opHat μ R H.hRc 0 = 0 := by
        rw [opHat, Volterra.kernelHat_of_nonpos le_rfl, map_zero]
      rw [← hz, hz0, zero_apply, map_zero, norm_zero]
      positivity
    · refine (norm_kOp_kOp_le μ _ _ (mul_nonneg hA' hpow)
        (hcomp τ hτ (s - r) ⟨hsr, by linarith [hr.1, hsT.2]⟩) _).trans ?_
      exact mul_le_mul_of_nonneg_left hcr (mul_nonneg hμ (mul_nonneg hA' hpow))
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]
  have hs0 : |s - 0| ≤ T := by rw [sub_zero, abs_of_pos hpos]; exact hsT.2.le
  have h3 : μ.real univ * (A' * τ ^ (-β)) * M * |s - 0| ≤ μ.real univ * A' * M * T * τ ^ (-β) := by
    have := mul_le_mul_of_nonneg_left hs0
      (mul_nonneg (mul_nonneg hμ (mul_nonneg hA' hpow)) hM0)
    linarith
  linarith

omit [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] [FiniteDimensional ℝ V] in
/-- **Continuity of `kernelHat` from decay at `t = 0`** (no rate): a kernel continuous for `t > 0`
with `sup ‖K_t‖ → 0` as `t → 0⁺` gives a continuous path `t ↦ K̂_t` (with `K̂_t = 0` for `t ≤ 0`). -/
theorem continuous_kernelHat_of_decay {K : ℝ → X → X → (V →L[ℝ] V)}
    (hK : ContinuousOn (fun q : ℝ × X × X => K q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ))
    (h0 : ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Ioo 0 δ, ∀ x y, ‖K t x y‖ ≤ ε) :
    Continuous (Volterra.kernelHat K hK) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rcases lt_trichotomy t₀ 0 with hneg | hzero | hpos
  · refine continuousAt_const.congr (f := fun _ => (0 : X × X →ᵇ (V →L[ℝ] V))) ?_
    filter_upwards [Iio_mem_nhds hneg] with t ht
    rw [Volterra.kernelHat_of_nonpos (le_of_lt ht)]
  · subst hzero
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hb⟩ := h0 (ε / 2) (by linarith)
    filter_upwards [Ioo_mem_nhds (show -δ < 0 by linarith) hδ] with t ht
    refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (by linarith : (0 : ℝ) ≤ ε / 2)).mpr
      fun q => ?_) (by linarith : ε / 2 < ε)
    rw [Volterra.kernelHat_of_nonpos (le_refl (0 : ℝ)), BoundedContinuousFunction.coe_zero,
      Pi.zero_apply]
    rcases le_or_gt t 0 with hle | hgt
    · rw [Volterra.kernelHat_of_nonpos hle, BoundedContinuousFunction.coe_zero, Pi.zero_apply,
        dist_self]
      linarith
    · rw [Volterra.kernelHat_apply hgt, dist_zero_right]
      exact hb t ⟨hgt, ht.2⟩ q.1 q.2
  · exact continuousAt_kernelHat hK hpos

/-- The concrete inputs (R1 from the parametrix, R2 for the error, and density). -/
structure CoreHyp (H : Volterra.ParametrixHyp μ Q R T A a β) (P : X → V →L[ℝ] V →L[ℝ] ℝ)
    (QL R' RL : ℝ → X → X → (V →L[ℝ] V)) (S : Set ((X →ᵇ V) × (X →ᵇ V))) (A' : ℝ) : Prop where
  hP : Continuous P
  hPs : ∀ x u v, P x u v = P x v u
  hQLc : ContinuousOn (fun q : ℝ × X × X => QL q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ)
  hR'c : ContinuousOn (fun q : ℝ × X × X => R' q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ)
  hRLc : ContinuousOn (fun q : ℝ × X × X => RL q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ)
  hA' : 0 ≤ A'
  hR'R : ∀ τ ∈ Ioc 0 T, ∀ t ∈ Ioc 0 T, ∀ x y,
    ‖∫ z, (R' τ x z).comp (R t z y) ∂μ‖ ≤ A' * τ ^ (-β)
  hRL0 : ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Ioo 0 δ, ∀ x y, ‖RL t x y‖ ≤ ε
  hSt : ∀ p ∈ S, Volterra.WeakHeatTest μ P Q R T p.1 p.2
  hQS : ∀ τ ∈ Ioo 0 T, ∀ z v,
    (kcol (Volterra.kernelHat Q H.hQc τ) z v, kcol (Volterra.kernelHat QL hQLc τ) z v) ∈ S
  hRS : ∀ τ ∈ Ioo 0 T, ∀ z v,
    (kcol (Volterra.kernelHat R H.hRc τ) z v, kcol (Volterra.kernelHat RL hRLc τ) z v) ∈ S
  hQd : ∀ τ ∈ Ioo 0 T, ∀ x z, HasDerivAt (fun τ => Q τ x z) (R τ x z - QL τ x z) τ
  hy : ∀ p ∈ S, ∀ τ ∈ Ioo 0 T, ∀ x, HasDerivAt (fun τ => ∫ z, Q τ x z (p.1 z) ∂μ)
    (-(∫ z, Q τ x z (p.2 z) ∂μ) + ∫ z, R' τ x z (p.1 z) ∂μ) τ
  hsep : ∃ N : X → V →L[ℝ] V, (∀ τ, 0 < τ → ∀ x z, (N x).comp (Q τ x z) = 0) ∧
    (∀ τ, 0 < τ → ∀ x z, (N x).comp (R τ x z) = 0) ∧
    ∀ v : X →ᵇ V, (∀ x, N x (v x) = 0) → (∀ p ∈ S, ∫ x, P x (v x) (p.1 x) ∂μ = 0) → v = 0

/-- **The Levi correction satisfies the hypotheses of the energy argument** on `(0, T/2)`, with the
closed span of the core as the graph. -/
theorem exists_heatHyp_closure (H : Volterra.ParametrixHyp μ Q R T A a β)
    {QL R' RL : ℝ → X → X → (V →L[ℝ] V)} {S : Set ((X →ᵇ V) × (X →ᵇ V))} {A' : ℝ}
    (D : CoreHyp μ H P QL R' RL S A') :
    ∃ (C : ℝ) (Λ : X → V → ℝ → X →ᵇ V),
      HeatSymmetry.Hyp μ P (continuousOn_leviT μ H) (T / 2) β C
        ((Submodule.span ℝ S).topologicalClosure : Set ((X →ᵇ V) × (X →ᵇ V))) Λ := by
  have hT := H.hT
  have hT2 : 0 < T / 2 := by linarith
  have hT2T : T / 2 ≤ T := by linarith
  have hsubT : ∀ τ ∈ Ioo 0 (T / 2), τ ∈ Ioo 0 T := fun τ hτ => ⟨hτ.1, hτ.2.trans (by linarith)⟩
  set 𝒢 := (Submodule.span ℝ S).topologicalClosure with h𝒢
  have hG : IsClosed (𝒢 : Set ((X →ᵇ V) × (X →ᵇ V))) := Submodule.isClosed_topologicalClosure _
  have hS𝒢 : ∀ p ∈ S, p ∈ 𝒢 := fun p hp =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span hp)
  -- operator bounds
  set A₂ := max A (μ.real univ * A * T ^ (a + β)) with hA₂
  have hA₂0 : 0 ≤ A₂ := le_max_of_le_left H.hA
  have hmono : ∀ {B : ℝ}, B ≤ A₂ → ∀ τ ∈ Ioo 0 (T / 2), B * τ ^ (-β) ≤ A₂ * τ ^ (-β) :=
    fun hB τ hτ => mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg hτ.1.le _)
  have hQb : ∀ τ ∈ Ioo 0 (T / 2), ‖opHat μ Q H.hQc τ‖ ≤ A₂ * τ ^ (-β) := fun τ hτ =>
    (norm_opHat_le μ H.hQc H.hA H.hrow τ (hsubT τ hτ)).trans (hmono (le_max_left _ _) τ hτ)
  have hRb : ∀ τ ∈ Ioo 0 (T / 2), ‖opHat μ R H.hRc τ‖ ≤ A₂ * τ ^ (-β) := fun τ hτ =>
    (norm_opHat_le μ H.hRc (mul_nonneg (mul_nonneg measureReal_nonneg H.hA)
      (Real.rpow_nonneg hT.le _)) (H.hrowR μ) τ (hsubT τ hτ)).trans
      (hmono (le_max_right _ _) τ hτ)
  -- the `y`-side identity on the core, in operator form
  have hycore : ∀ p ∈ S, ∀ τ ∈ Ioo 0 (T / 2), HasDerivAt (fun τ => opHat μ Q H.hQc τ p.1)
      (-opHat μ Q H.hQc τ p.2 + opHat μ R' D.hR'c τ p.1) τ := by
    intro p hp τ hτ
    refine GraphDuhamel.hasDerivAt_of_eval (𝔅 := X →ᵇ V) (W := V) (T := T / 2)
      (fun x => BoundedContinuousFunction.evalCLM ℝ x)
      (fun _ hv => BoundedContinuousFunction.ext fun x => hv x)
      ((((continuousOn_opHat μ H.hQc).clm_apply continuousOn_const).neg.add
        ((continuousOn_opHat μ D.hR'c).clm_apply continuousOn_const)).mono
          fun _ (h : _ ∈ Ioo (0 : ℝ) (T / 2)) => h.1) (fun x σ hσ => ?_) hτ
    have e1 : (fun r => BoundedContinuousFunction.evalCLM ℝ x (opHat μ Q H.hQc r p.1)) =ᶠ[𝓝 σ]
        fun r => ∫ z, Q r x z (p.1 z) ∂μ := by
      filter_upwards [Ioi_mem_nhds hσ.1] with r hr
      rw [BoundedContinuousFunction.evalCLM_apply, opHat_apply μ H.hQc hr]
    have e2 : BoundedContinuousFunction.evalCLM ℝ x
        (-opHat μ Q H.hQc σ p.2 + opHat μ R' D.hR'c σ p.1) =
        -(∫ z, Q σ x z (p.2 z) ∂μ) + ∫ z, R' σ x z (p.1 z) ∂μ := by
      rw [map_add, map_neg, BoundedContinuousFunction.evalCLM_apply, BoundedContinuousFunction.evalCLM_apply,
        opHat_apply μ H.hQc hσ.1, opHat_apply μ D.hR'c hσ.1]
    exact ((D.hy p hp σ (hsubT σ hσ) x).congr_of_eventuallyEq e1).congr_deriv e2.symm
  -- the operator hypotheses of the Duhamel step
  have H𝒬 : GraphDuhamel.Hyp 𝒢 (opHat μ Q H.hQc) (opHat μ R H.hRc) (opHat μ R' D.hR'c)
      (fun τ => opHat μ QL D.hQLc τ) (T / 2) A₂ β :=
    { hT := hT2
      hA := hA₂0
      hβ := H.hβ1
      hG := hG
      hQG := fun τ hτ g => kOp_mem μ 𝒢 hG _ _ (fun z v => hS𝒢 _ (D.hQS τ (hsubT τ hτ) z v)) g
      hx := fun τ hτ g => by
        have h := hasDerivAt_opHat_apply μ H.hQc (K' := fun t x z => R t x z - QL t x z)
          (H.hRc.sub D.hQLc) (T := T) (fun τ hτ x z => D.hQd τ hτ x z) g (hsubT τ hτ)
        rw [opHat_sub μ H.hRc D.hQLc hτ.1] at h
        exact h
      hy := fun τ hτ p hp => GraphDuhamel.hy_closure
        ((continuousOn_opHat μ H.hQc).mono fun _ h => h.1)
        ((continuousOn_opHat μ D.hR'c).mono fun _ h => h.1) hycore hp τ hτ
      hQb := hQb
      hRb := hRb
      hQc := (continuousOn_opHat μ H.hQc).mono fun _ h => h.1
      hRc := (continuousOn_opHat μ H.hRc).mono fun _ h => h.1
      hR'c := (continuousOn_opHat μ D.hR'c).mono fun _ h => h.1 }
  -- the Volterra columns and their `L`-values
  have hRcont : Continuous (opHat μ R H.hRc) :=
    (kOp μ).continuous.comp (Volterra.continuous_kernelHat H.hT H.hA H.ha H.hR)
  have hRLcont : Continuous (opHat μ RL D.hRLc) :=
    (kOp μ).continuous.comp (continuous_kernelHat_of_decay D.hRLc D.hRL0)
  set c : X → V → ℝ → X →ᵇ V := fun y b s => kcolL y b (Volterra.kernelSeries μ R H.hRc s)
    with hc_def
  set w : X → V → ℝ → X →ᵇ V := fun y b t => -kcolL y b (Volterra.kernelHat RL D.hRLc t) -
    ∫ s in (0 : ℝ)..t, opHat μ RL D.hRLc (t - s) (c y b s) with hw_def
  have hcc : ∀ y b, ContinuousOn (c y b) (Icc 0 T) := fun y b => continuousOn_seriesCol μ H y b
  have hS0 : Volterra.kernelSeries μ R H.hRc 0 = 0 := kernelSeries_zero μ H
  have hR'v : ∀ y b, ∃ B', ∀ s ∈ Icc 0 (T / 2), ∀ τ ∈ Ioo 0 (T / 2),
      ‖opHat μ R' D.hR'c τ (c y b s)‖ ≤ B' * τ ^ (-β) := by
    intro y b
    obtain ⟨B', hB'⟩ := exists_norm_opHat_seriesCol_le μ H D.hR'c D.hA' D.hR'R y b
    exact ⟨B', fun s hs τ hτ => hB' s ⟨hs.1, hs.2.trans_lt (by linarith)⟩ τ
      ⟨hτ.1, hτ.2.le.trans hT2T⟩⟩
  have hwc : ∀ y b, ContinuousOn (w y b) (Icc 0 (T / 2)) := by
    intro y b
    set pr : ℝ → ℝ := fun s => (projIcc 0 T H.hT.le s : ℝ) with hpr_def
    have hpr : Continuous pr := continuous_subtype_val.comp continuous_projIcc
    have hct : Continuous fun s => c y b (pr s) :=
      (hcc y b).comp_continuous hpr (fun s => (projIcc 0 T H.hT.le s).2)
    have hF : Continuous (Function.uncurry fun t s => opHat μ RL D.hRLc (t - s) (c y b (pr s))) :=
      (hRLcont.comp (continuous_fst.sub continuous_snd)).clm_apply (hct.comp continuous_snd)
    have hI := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (a₀ := 0)
      (μ := volume) hF continuous_id
    have h1 : Continuous fun t => kcolL y b (Volterra.kernelHat RL D.hRLc t) :=
      (kcolL y b).continuous.comp (continuous_kernelHat_of_decay D.hRLc D.hRL0)
    refine (h1.neg.sub hI).continuousOn.congr fun t ht => ?_
    show -kcolL y b (Volterra.kernelHat RL D.hRLc t) -
        ∫ s in (0 : ℝ)..t, opHat μ RL D.hRLc (t - s) (c y b s) =
      -kcolL y b (Volterra.kernelHat RL D.hRLc t) -
        ∫ s in (0 : ℝ)..id t, opHat μ RL D.hRLc (t - s) (c y b (pr s))
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.1] at hs
    simp only [hpr_def, projIcc_of_mem H.hT.le ⟨hs.1, hs.2.trans (ht.2.trans hT2T)⟩]
  have hcw : ∀ y b, ∀ s ∈ Icc 0 (T / 2), (c y b s, w y b s) ∈ 𝒢 := by
    intro y b s hs
    rcases hs.1.eq_or_lt with h0 | hpos
    · subst h0
      have e1 : c y b 0 = 0 := by
        simp only [hc_def, hS0, map_zero]
      have e2 : w y b 0 = 0 := by
        simp only [hw_def, Volterra.kernelHat_of_nonpos (le_refl (0 : ℝ)), map_zero, neg_zero,
          intervalIntegral.integral_same, sub_zero]
      rw [e1, e2]
      exact 𝒢.zero_mem
    · have hsT : s ∈ Ioo 0 T := ⟨hpos, hs.2.trans_lt (by linarith)⟩
      have hsub : uIcc 0 s ⊆ Icc 0 T := by
        rw [uIcc_of_le hpos.le]
        exact Icc_subset_Icc le_rfl hsT.2.le
      have hi1 : IntervalIntegrable (fun r => opHat μ R H.hRc (s - r) (c y b r)) volume 0 s :=
        ((hRcont.comp_continuousOn (continuous_const.sub continuous_id).continuousOn).clm_apply
          ((hcc y b).mono hsub)).intervalIntegrable
      have hi2 : IntervalIntegrable (fun r => opHat μ RL D.hRLc (s - r) (c y b r)) volume 0 s :=
        ((hRLcont.comp_continuousOn (continuous_const.sub continuous_id).continuousOn).clm_apply
          ((hcc y b).mono hsub)).intervalIntegrable
      exact GraphDuhamel.volterra_mem (𝒢 := 𝒢) (ℛ := opHat μ R H.hRc)
        (ℛL := fun τ => opHat μ RL D.hRLc τ) (c := c y b)
        (r := fun t => kcolL y b (Volterra.kernelHat R H.hRc t))
        (rL := fun t => kcolL y b (Volterra.kernelHat RL D.hRLc t)) hG hpos.le
        (hS𝒢 _ (D.hRS s hsT y b))
        (fun τ hτ g => kOp_mem μ 𝒢 hG _ _
          (fun z v => hS𝒢 _ (D.hRS τ ⟨hτ.1, hτ.2.trans hsT.2⟩ z v)) g)
        hi1 hi2 (volterra_col μ H y b hsT)
  -- the strong initial condition, by the density route
  obtain ⟨N, hNQ, hNR, hsepN⟩ := D.hsep
  set Λ0 : Set ((X →ᵇ V) →L[ℝ] ℝ) := {ℓ | ∃ p ∈ S, ℓ = pairCLM μ D.hP p.1.continuous} with hΛ0
  set Λ1 : Set ((X →ᵇ V) →L[ℝ] ℝ) := {ℓ | ∃ (x : X) (φ : StrongDual ℝ V),
    ℓ = φ.comp ((N x).comp (BoundedContinuousFunction.evalCLM ℝ x))} with hΛ1
  have hsep' : ∀ v, (∀ ℓ ∈ Λ0 ∪ Λ1, ℓ v = 0) → v = 0 := fun v hv => by
    refine hsepN v (fun x => ?_) fun p hp => ?_
    · refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun φ => ?_
      exact hv _ (Or.inr ⟨x, φ, rfl⟩)
    · have := hv _ (Or.inl ⟨p, hp, rfl⟩)
      rwa [pairCLM_apply] at this
  have hNc : ∀ y b s x, N x (c y b s x) = 0 := by
    intro y b s x
    have h := comp_kernelSeries_eq_zero μ H.hRc hNR s x y
    have := congrArg (fun L : V →L[ℝ] V => L b) h
    simpa [hc_def, kcolL, kcol_apply] using this
  have hNop : ∀ τ, 0 < τ → ∀ (g : X →ᵇ V) x, N x (opHat μ Q H.hQc τ g x) = 0 := by
    intro τ hτ g x
    rw [opHat_apply μ H.hQc hτ]
    by_cases hi : Integrable (fun z => Q τ x z (g z)) μ
    · rw [← (N x).integral_comp_comm hi]
      have h0 : ∀ z, N x (Q τ x z (g z)) = 0 := fun z => by
        have := congrArg (fun L : V →L[ℝ] V => L (g z)) (hNQ τ hτ x z)
        simpa using this
      simp only [h0, integral_zero]
    · rw [integral_undef hi, map_zero]
  have h0 : ∀ y b, ∀ s ∈ Icc 0 (T / 2),
      Tendsto (fun τ => opHat μ Q H.hQc τ (c y b s)) (𝓝[>] 0) (𝓝 (c y b s)) := by
    intro y b s hs
    obtain ⟨B', hB'⟩ := hR'v y b
    refine H𝒬.tendsto_of_weak (p := (c y b s, w y b s)) (hcw y b s hs) (hB' s hs) hsep' ?_
    rintro ℓ (⟨p, hp, rfl⟩ | ⟨x, φ, rfl⟩)
    · exact tendsto_pairCLM_opHat μ H D.hP (D.hSt p hp) (c y b s)
    · have hc0 : (φ.comp ((N x).comp (BoundedContinuousFunction.evalCLM ℝ x))) (c y b s) = 0 := by
        simp [hNc y b s x]
      rw [hc0]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      simp [hNop τ hτ]
  -- the weak identities of `E` on the core
  have e_ell : ∀ (y : X) (b : V) (k : X →ᵇ V) (r : ℝ), r ≤ T / 2 →
      HeatSymmetry.ell μ P (leviT μ H) y b r k =
        Volterra.colPair μ P (Volterra.levi μ Q R H.hRc) k r y b := by
    intro y b k r hr
    simp only [HeatSymmetry.ell, Volterra.colPair, leviT_eq μ H hr]
  have hSW : ∀ (y : X) (b : V), ∀ p ∈ S, ∀ r ∈ Ioo 0 (T / 2),
      HasDerivAt (fun r => HeatSymmetry.ell μ P (leviT μ H) y b r p.1)
        (-HeatSymmetry.ell μ P (leviT μ H) y b r p.2) r := by
    intro y b p hp r hr
    have h := H.levi_hasDerivAt μ D.hP (D.hSt p hp) y b (hsubT r hr)
    rw [e_ell y b p.2 r hr.2.le]
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hr.2] with r' hr'
    exact e_ell y b p.1 r' (le_of_lt hr')
  have hSI : ∀ (y : X) (b : V), ∀ p ∈ S,
      Tendsto (fun r => HeatSymmetry.ell μ P (leviT μ H) y b r p.1) (𝓝[>] 0)
        (𝓝 (P y b (p.1 y))) := by
    intro y b p hp
    refine (H.levi_tendsto μ D.hP (D.hSt p hp) y b).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hT2] with r hr
    exact (e_ell y b p.1 r hr.2.le).symm
  -- the parametrix columns
  have hq : ∀ (y : X) (b : V), ∀ t ∈ Ioo 0 (T / 2),
      (kcolL y b (Volterra.kernelHat Q H.hQc t), kcolL y b (Volterra.kernelHat QL D.hQLc t)) ∈ 𝒢 :=
    fun y b t ht => hS𝒢 _ (D.hQS t (hsubT t ht) y b)
  have hqd : ∀ (y : X) (b : V), ∀ t ∈ Ioo 0 (T / 2),
      HasDerivAt (fun t => kcolL y b (Volterra.kernelHat Q H.hQc t))
        (kcolL y b (Volterra.kernelHat R H.hRc t) - kcolL y b (Volterra.kernelHat QL D.hQLc t)) t := by
    intro y b t ht
    have h := hasDerivAt_kcolL_kernelHat (K := Q) (K' := fun t x z => R t x z - QL t x z) H.hQc
      (H.hRc.sub D.hQLc) (T := T) (fun τ hτ x z => D.hQd τ hτ x z) y b (hsubT t ht)
    refine h.congr_deriv (BoundedContinuousFunction.ext fun x => ?_)
    simp only [kcolL_apply, BoundedContinuousFunction.coe_sub, Pi.sub_apply,
      Volterra.kernelHat_apply ht.1, sub_apply]
  have hqL : ∀ (y : X) (b : V),
      ContinuousOn (fun t => kcolL y b (Volterra.kernelHat QL D.hQLc t)) (Ioo 0 (T / 2)) :=
    fun y b => (kcolL y b).continuous.comp_continuousOn
      ((continuousOn_kernelHat D.hQLc).mono fun _ (h : _ ∈ Ioo (0 : ℝ) (T / 2)) => h.1)
  have hcol : ∀ (y : X) (b : V), ∀ t ∈ Ioo 0 (T / 2),
      HeatSymmetry.col (continuousOn_leviT μ H) t y b =
        kcolL y b (Volterra.kernelHat Q H.hQc t) + GraphDuhamel.duh (opHat μ Q H.hQc) (c y b) t :=
    fun y b t ht => BoundedContinuousFunction.ext fun x => by
      rw [HeatSymmetry.col_apply ht.1, leviT_eq μ H ht.2.le]
      exact levi_col_eq μ H y b (hsubT t ht) x
  obtain ⟨C, hC0, hcolb⟩ := exists_colb μ H
  exact ⟨C, _, HeatSymmetry.hyp_of_levi μ (continuousOn_leviT μ H) hT2 H.hβ1 hC0 D.hP D.hPs
    hcolb hSW hSI H𝒬 (fun y b => (hcc y b).mono (Icc_subset_Icc le_rfl hT2T)) hwc hcw hR'v h0 hq hqd
    hqL (fun y b t ht => volterra_col μ H y b (hsubT t ht)) hcol⟩

/-- **The Levi correction satisfies the hypotheses of the energy argument** on `(0, T/2)`. -/
theorem exists_heatHyp (H : Volterra.ParametrixHyp μ Q R T A a β)
    {QL R' RL : ℝ → X → X → (V →L[ℝ] V)} {S : Set ((X →ᵇ V) × (X →ᵇ V))} {A' : ℝ}
    (D : CoreHyp μ H P QL R' RL S A') :
    ∃ (C : ℝ) (𝒢 : Set ((X →ᵇ V) × (X →ᵇ V))) (Λ : X → V → ℝ → X →ᵇ V),
      HeatSymmetry.Hyp μ P (continuousOn_leviT μ H) (T / 2) β C 𝒢 Λ := by
  obtain ⟨C, Λ, h⟩ := exists_heatHyp_closure μ H D
  exact ⟨C, _, Λ, h⟩

/-- **Symmetry of the Levi heat kernel** on `(0, T/2)`. -/
theorem levi_symmetry (H : Volterra.ParametrixHyp μ Q R T A a β)
    {QL R' RL : ℝ → X → X → (V →L[ℝ] V)} {S : Set ((X →ᵇ V) × (X →ᵇ V))} {A' : ℝ}
    (D : CoreHyp μ H P QL R' RL S A') (y y' : X) (b b' : V) {t : ℝ} (ht : t ∈ Ioo 0 (T / 2)) :
    P y b (Volterra.levi μ Q R H.hRc t y y' b') = P y' b' (Volterra.levi μ Q R H.hRc t y' y b) := by
  obtain ⟨C, 𝒢, Λ, HH⟩ := exists_heatHyp μ H D
  have h := HeatSymmetry.symmetry μ HH y y' b b' ht
  rwa [leviT_eq μ H ht.2.le, leviT_eq μ H ht.2.le] at h

/-- **The semigroup law of the Levi heat kernel** in pairing form, for `s, t > 0`, `t + s < T/2`. -/
theorem levi_pairing_semigroup (H : Volterra.ParametrixHyp μ Q R T A a β)
    {QL R' RL : ℝ → X → X → (V →L[ℝ] V)} {S : Set ((X →ᵇ V) × (X →ᵇ V))} {A' : ℝ}
    (D : CoreHyp μ H P QL R' RL S A') (y y' : X) (b b' : V) {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (hts : t + s < T / 2) :
    P y b (Volterra.levi μ Q R H.hRc (t + s) y y' b') =
      ∫ x, P x (Volterra.levi μ Q R H.hRc s x y b) (Volterra.levi μ Q R H.hRc t x y' b') ∂μ := by
  obtain ⟨C, 𝒢, Λ, HH⟩ := exists_heatHyp μ H D
  have h := HeatSymmetry.pairing_semigroup μ HH y y' b b' ht hs hts
  have hs' : s ≤ T / 2 := by linarith
  have ht' : t ≤ T / 2 := by linarith
  rw [leviT_eq μ H hts.le] at h
  rw [h]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [leviT_eq μ H hs', leviT_eq μ H ht']

end LeviHeat

end IndexTheory
