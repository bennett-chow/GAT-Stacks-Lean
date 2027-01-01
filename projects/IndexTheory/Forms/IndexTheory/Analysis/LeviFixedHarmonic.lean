import IndexTheory.Analysis.LeviHeatComposition

/-!
# Fixed vectors of the heat operators are weakly harmonic

If `P_τ f = f` (`0 < τ < T/2`), then `f` has a continuous representative `u` (`V`-valued, through
`B⁻¹`), and `∫ P_x(u(x), Lh(x)) dμ(x) = 0` for every core pair `(h, Lh)`.

Proof: `f` is fixed by `P_{τ/2ⁿ}` (`fixed_iff_half`), hence by `P_{τ + τ/2ⁿ} = P_{τ/2ⁿ} ∘ P_τ`. The function
`ψ(s) = ⟨P_s f, B h⟩ = ∫ ℓ_s^{(y, B_y⁻¹ f(y))}(h) dμ(y)` is differentiable at `τ` with derivative
`−⟨P_τ f, B Lh⟩` (the weak heat identity, differentiated under the integral), and it is constant
along `τ + τ/2ⁿ → τ`; so the derivative is `0`.
-/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped BoundedContinuousFunction InnerProductSpace

namespace IndexTheory

namespace LeviL2

open FibreTransport

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {P : X → V →L[ℝ] V →L[ℝ] ℝ} (hP : PosPairing P) {Q R QL R' RL : ℝ → X → X → (V →L[ℝ] V)}
  {T A a β A' : ℝ} {S : Set ((X →ᵇ V) × (X →ᵇ V))}

/-- Fixed vectors at `τ` are fixed at every `τ/2ⁿ`. -/
theorem fixed_pow (H : Volterra.ParametrixHyp μ Q R T A a β)
    (D : LeviHeat.CoreHyp μ H P QL R' RL S A') {τ : ℝ} (hτ : τ ∈ Ioo 0 (T / 2))
    (hτT : τ ∈ Ioo 0 T) {f : Lp (Fib V) 2 μ} (hf : heatOp μ hP H hτT f = f) (n : ℕ) :
    heatOp μ hP H (LeviMcKeanSinger.pow_mem hτT n) f = f := by
  induction n with
  | zero =>
    rw [heatOp_congr μ hP H (by simp : τ / 2 ^ 0 = τ) _ hτT]
    exact hf
  | succ n ih =>
    have e : τ / 2 ^ (n + 1) = τ / 2 ^ n / 2 := by rw [pow_succ, div_div]
    rw [heatOp_congr μ hP H e _ (LeviMcKeanSinger.mem_Ioo_half (LeviMcKeanSinger.pow_mem hτT n))]
    exact (LeviMcKeanSinger.fixed_iff_half μ hP H D (LeviMcKeanSinger.pow_mem hτ n)
      (LeviMcKeanSinger.pow_mem hτT n) f).mp ih

/-- `⟨P_s f, B g⟩ = ∫ ℓ_s^{(y, B_y⁻¹ f(y))}(g) dμ(y)`. -/
theorem inner_heatOp_bcfB (H : Volterra.ParametrixHyp μ Q R T A a β) {s : ℝ}
    (hs : s ∈ Ioo 0 (T / 2)) (hsT : s ∈ Ioo 0 T) (f : Lp (Fib V) 2 μ) (g : X →ᵇ V) :
    ⟪heatOp μ hP H hsT f, BoundedContinuousFunction.toLp (E := Fib V) 2 μ ℝ (bcfB hP g)⟫_ℝ =
      ∫ y, HeatSymmetry.ell μ P (LeviHeat.leviT μ H) y (Binv hP y (f y)) s g ∂μ := by
  set G := BoundedContinuousFunction.toLp (E := Fib V) 2 μ ℝ (bcfB hP g)
  rw [heatOp, KernelOp.inner_kernelOp,
    integral_integral_swap (KernelOp.integrable_pairing μ (continuous_kE μ hP H hsT) f G)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  show ∫ x, ⟪kE μ hP H s x y (f y), G x⟫_ℝ ∂μ = ∫ x, P x (LeviHeat.leviT μ H s x y
    (Binv hP y (f y))) (g x) ∂μ
  refine integral_congr_ae ?_
  filter_upwards [BoundedContinuousFunction.coeFn_toLp (E := Fib V) 2 μ ℝ (bcfB hP g)] with x hx
  rw [hx, bcfB_apply, LeviHeat.leviT_eq μ H hs.2.le]
  exact inner_B hP x _ _

/-- **Fixed vectors of the heat operators are weakly harmonic** (Z1(a), weak form). -/
theorem fixed_weakHarmonic (H : Volterra.ParametrixHyp μ Q R T A a β)
    (D : LeviHeat.CoreHyp μ H P QL R' RL S A') {τ : ℝ} (hτ : τ ∈ Ioo 0 (T / 2))
    (hτT : τ ∈ Ioo 0 T) (f : Lp (Fib V) 2 μ) (hf : heatOp μ hP H hτT f = f) :
    ∃ u : X →ᵇ V, f = BoundedContinuousFunction.toLp (E := Fib V) 2 μ ℝ (bcfB hP u) ∧
      ∀ p ∈ S, ∫ x, P x (u x) (p.2 x) ∂μ = 0 := by
  have hT := H.hT
  have hβ0 := H.hβ0
  have hT2 : 0 < T / 2 := by linarith
  -- the continuous representative
  set v : X →ᵇ Fib V := KernelOp.kApplyCLM μ (continuous_kE μ hP H hτT) f with hv
  set u : X →ᵇ V := BoundedContinuousFunction.mkOfCompact ⟨fun x => Binv hP x (v x),
    (continuous_Binv hP).clm_apply v.continuous⟩ with hu
  have hbu : bcfB hP u = v := BoundedContinuousFunction.ext fun x => by
    rw [bcfB_apply]
    exact B_Binv hP x (v x)
  have hfu : f = BoundedContinuousFunction.toLp (E := Fib V) 2 μ ℝ (bcfB hP u) := by
    rw [hbu]
    exact hf.symm
  refine ⟨u, hfu, fun p hp => ?_⟩
  -- `⟨f, B g⟩ = ∫ P(u, g)`
  have hpair : ∀ g : X →ᵇ V, ⟪f, BoundedContinuousFunction.toLp (E := Fib V) 2 μ ℝ (bcfB hP g)⟫_ℝ =
      ∫ x, P x (u x) (g x) ∂μ := by
    intro g
    conv_lhs => rw [hfu]
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [BoundedContinuousFunction.coeFn_toLp (E := Fib V) 2 μ ℝ (bcfB hP u),
      BoundedContinuousFunction.coeFn_toLp (E := Fib V) 2 μ ℝ (bcfB hP g)] with x h1 h2
    rw [h1, h2, bcfB_apply, bcfB_apply]
    exact inner_B hP x _ _
  rw [← hpair]
  -- the weak identities of `E` for the core pair `p`
  obtain ⟨MP, hMP⟩ := isCompact_univ.exists_bound_of_continuousOn (E := V →L[ℝ] V →L[ℝ] ℝ)
    D.hP.continuousOn
  have hM : ∀ x, ‖P x‖ ≤ max MP 0 := fun x => (hMP x (mem_univ x)).trans (le_max_left _ _)
  obtain ⟨CB, hCB⟩ := isCompact_univ.exists_bound_of_continuousOn (continuous_Binv hP).continuousOn
  have hCB' : ∀ x, ‖Binv hP x‖ ≤ max CB 0 := fun x => (hCB x (mem_univ x)).trans (le_max_left _ _)
  obtain ⟨C, hC0, hcolb⟩ := LeviHeat.exists_colb μ H
  have e_ell : ∀ (y : X) (b : V) (k : X →ᵇ V) (r : ℝ), r ≤ T / 2 →
      HeatSymmetry.ell μ P (LeviHeat.leviT μ H) y b r k =
        Volterra.colPair μ P (Volterra.levi μ Q R H.hRc) k r y b := by
    intro y b k r hr
    simp only [HeatSymmetry.ell, Volterra.colPair, LeviHeat.leviT_eq μ H hr]
  have hW : ∀ (y : X) (b : V), ∀ r ∈ Ioo 0 (T / 2),
      HasDerivAt (fun r => HeatSymmetry.ell μ P (LeviHeat.leviT μ H) y b r p.1)
        (-HeatSymmetry.ell μ P (LeviHeat.leviT μ H) y b r p.2) r := by
    intro y b r hr
    have h := H.levi_hasDerivAt μ D.hP (D.hSt p hp) y b ⟨hr.1, hr.2.trans (by linarith)⟩
    rw [e_ell y b p.2 r hr.2.le]
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hr.2] with r' hr'
    exact e_ell y b p.1 r' (le_of_lt hr')
  -- measurability of `y ↦ ℓ_s^{(y, b(y))}(k)`
  obtain ⟨b, hb⟩ : ∃ b : X → V, b = fun y => Binv hP y (f y) := ⟨_, rfl⟩
  have hbm : AEStronglyMeasurable b μ := by
    rw [hb]
    exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      ((continuous_Binv hP).aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable f))
  have hbnorm : ∀ y, ‖b y‖ ≤ max CB 0 * ‖f y‖ := fun y => by
    rw [hb]
    exact ((Binv hP y).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hCB' y) (norm_nonneg _))
  have hinner : ∀ (s : ℝ) (hs : s ∈ Ioo 0 (T / 2)) (hsT : s ∈ Ioo 0 T) (g : X →ᵇ V),
      ⟪heatOp μ hP H hsT f, BoundedContinuousFunction.toLp (E := Fib V) 2 μ ℝ (bcfB hP g)⟫_ℝ =
        ∫ y, HeatSymmetry.ell μ P (LeviHeat.leviT μ H) y (b y) s g ∂μ := by
    intro s hs hsT g
    rw [hb]
    exact inner_heatOp_bcfB μ hP H hs hsT f g
  have hf1 : Integrable (fun y => ‖f y‖) μ := ((Lp.memLp f).integrable (by norm_num)).norm
  have hmeas : ∀ (k : X →ᵇ V) (s : ℝ), 0 < s →
      AEStronglyMeasurable (fun y => HeatSymmetry.ell μ P (LeviHeat.leviT μ H) y (b y) s k) μ := by
    intro k s hs
    have hG : Continuous fun q : X × V =>
        ∫ x, P x (LeviHeat.leviT μ H s x q.1 q.2) (k x) ∂μ := by
      have hc : Continuous (Function.uncurry fun (q : X × V) (x : X) =>
          P x (LeviHeat.leviT μ H s x q.1 q.2) (k x)) := by
        have hE : Continuous fun r : (X × V) × X => LeviHeat.leviT μ H s r.2 r.1.1 :=
          (LeviHeat.continuousOn_leviT μ H).comp_continuous
            (f := fun r : (X × V) × X => ((s, r.2, r.1.1) : ℝ × X × X))
            (continuous_const.prodMk (continuous_snd.prodMk continuous_fst.fst))
            (fun _ => ⟨hs, mem_univ _⟩)
        exact ((D.hP.comp continuous_snd).clm_apply (hE.clm_apply continuous_fst.snd)).clm_apply
          (k.continuous.comp continuous_snd)
      have := continuous_parametric_integral_of_continuous (μ := μ) hc isCompact_univ
      simpa only [Measure.restrict_univ] using this
    have h := hG.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk hbm)
    simp only [HeatSymmetry.ell]
    exact h
  -- the function `ψ` and its derivative at `τ`
  set ψ : ℝ → ℝ := fun s => ∫ y, HeatSymmetry.ell μ P (LeviHeat.leviT μ H) y (b y) s p.1 ∂μ
    with hψ
  set U : Set ℝ := Ioo (τ / 2) (τ / 2 + T / 4) with hU
  have hUsub : ∀ s ∈ U, s ∈ Ioo 0 (T / 2) := fun s hs =>
    ⟨(half_pos hτ.1).trans hs.1, hs.2.trans (by linarith [hτ.2])⟩
  have hτU : U ∈ 𝓝 τ := Ioo_mem_nhds (half_lt_self hτ.1) (by linarith [hτ.2])
  set K := max MP 0 * ‖p.2‖ * (C * (τ / 2) ^ (-β)) * max CB 0 with hK
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := τ)
    (F := fun s y => HeatSymmetry.ell μ P (LeviHeat.leviT μ H) y (b y) s p.1)
    (F' := fun s y => -HeatSymmetry.ell μ P (LeviHeat.leviT μ H) y (b y) s p.2)
    (bound := fun y => K * ‖f y‖) hτU
    (by filter_upwards [Ioi_mem_nhds hτ.1] with s hs; exact hmeas p.1 s hs)
    (by
      refine Integrable.mono' (hf1.const_mul (max MP 0 * ‖p.1‖ * (C * τ ^ (-β)) * max CB 0))
        (hmeas p.1 τ hτ.1) (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs]
      refine (HeatSymmetry.abs_ell_le μ (LeviHeat.continuousOn_leviT μ H) hM hcolb
        ⟨hτ.1, hτ.2.le⟩ y (b y) p.1).trans ?_
      have h1 := hbnorm y
      have : 0 ≤ C * τ ^ (-β) := mul_nonneg hC0 (Real.rpow_nonneg hτ.1.le _)
      calc max MP 0 * ‖b y‖ * ‖p.1‖ * (C * τ ^ (-β))
          = (max MP 0 * ‖p.1‖ * (C * τ ^ (-β))) * ‖b y‖ := by ring
        _ ≤ (max MP 0 * ‖p.1‖ * (C * τ ^ (-β))) * (max CB 0 * ‖f y‖) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by ring)
    ((hmeas p.2 τ hτ.1).neg)
    (Eventually.of_forall fun y s hs => by
      rw [norm_neg, Real.norm_eq_abs]
      have hsU := hUsub s hs
      refine (HeatSymmetry.abs_ell_le μ (LeviHeat.continuousOn_leviT μ H) hM hcolb
        ⟨hsU.1, hsU.2.le⟩ y (b y) p.2).trans ?_
      have hpow : s ^ (-β) ≤ (τ / 2) ^ (-β) :=
        Real.rpow_le_rpow_of_nonpos (half_pos hτ.1) hs.1.le (by linarith)
      have h1 := hbnorm y
      have h2 : C * s ^ (-β) ≤ C * (τ / 2) ^ (-β) := mul_le_mul_of_nonneg_left hpow hC0
      have h3 : 0 ≤ C * s ^ (-β) := mul_nonneg hC0 (Real.rpow_nonneg hsU.1.le _)
      calc max MP 0 * ‖b y‖ * ‖p.2‖ * (C * s ^ (-β))
          = (max MP 0 * ‖p.2‖) * ‖b y‖ * (C * s ^ (-β)) := by ring
        _ ≤ (max MP 0 * ‖p.2‖) * (max CB 0 * ‖f y‖) * (C * (τ / 2) ^ (-β)) := by
            gcongr
        _ = K * ‖f y‖ := by rw [hK]; ring)
    (hf1.const_mul K)
    (Eventually.of_forall fun y s hs => hW y (b y) s (hUsub s hs))
  -- the derivative is `−⟨f, B Lh⟩`
  have hval : ∫ y, -HeatSymmetry.ell μ P (LeviHeat.leviT μ H) y (b y) τ p.2 ∂μ =
      -⟪f, BoundedContinuousFunction.toLp (E := Fib V) 2 μ ℝ (bcfB hP p.2)⟫_ℝ := by
    rw [MeasureTheory.integral_neg, ← hinner τ hτ hτT p.2, hf]
  -- `ψ` is constant along `τ + τ/2ⁿ → τ`
  have hsn : Tendsto (fun n : ℕ => τ + τ / 2 ^ n) atTop (𝓝[≠] τ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul τ
      rw [mul_zero] at h
      have h' := h.const_add τ
      rw [add_zero] at h'
      refine h'.congr fun n => ?_
      rw [one_div_pow, mul_one_div]
    · show τ + τ / 2 ^ n ≠ τ
      have : 0 < τ / 2 ^ n := div_pos hτ.1 (pow_pos two_pos n)
      linarith
  have hsmall : ∀ᶠ n : ℕ in atTop, τ + τ / 2 ^ n < T / 2 := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul τ
    rw [mul_zero] at h
    filter_upwards [h.eventually (gt_mem_nhds (by linarith [hτ.2] : (0 : ℝ) < T / 2 - τ))] with n hn
    have e : τ * (1 / 2) ^ n = τ / 2 ^ n := by rw [one_div_pow, mul_one_div]
    rw [e] at hn
    linarith
  have hslope : ∀ᶠ n : ℕ in atTop, slope ψ τ (τ + τ / 2 ^ n) = 0 := by
    filter_upwards [hsmall] with n hn
    have hpos : 0 < τ / 2 ^ n := div_pos hτ.1 (pow_pos two_pos n)
    have h2 : τ / 2 ^ n ∈ Ioo 0 T := LeviMcKeanSinger.pow_mem hτT n
    have h3 : τ + τ / 2 ^ n ∈ Ioo 0 T := ⟨by linarith [hτ.1], hn.trans (by linarith)⟩
    have hfix : heatOp μ hP H h3 f = f := by
      rw [heatOp_add μ hP H D hτ.1 hpos hn hτT h2 h3, ContinuousLinearMap.comp_apply, hf]
      exact fixed_pow μ hP H D hτ hτT hf n
    have e1 : ψ (τ + τ / 2 ^ n) = ψ τ := by
      rw [hψ]
      simp only
      rw [← hinner _ ⟨by linarith [hτ.1], hn⟩ h3 p.1, ← hinner τ hτ hτT p.1, hfix, hf]
    rw [slope_def_field, e1, sub_self, zero_div]
  have hlim := (hasDerivAt_iff_tendsto_slope.mp hderiv.2).comp hsn
  have h0 : Tendsto (slope ψ τ ∘ fun n : ℕ => τ + τ / 2 ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (by filter_upwards [hslope] with n hn; exact hn.symm)
  have heq := tendsto_nhds_unique hlim h0
  rw [hval] at heq
  linarith

end LeviL2

end IndexTheory
