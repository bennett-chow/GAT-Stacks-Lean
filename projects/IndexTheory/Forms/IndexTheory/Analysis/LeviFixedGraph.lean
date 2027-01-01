import IndexTheory.Analysis.HeatGraphIntegral
import IndexTheory.Analysis.LeviFixedRepresentative

/-!
# Fixed heat vectors lie in the closed operator graph

The strong heat equation and shrinking time averages give the graph-domain part of the
fixed-space comparison. The second component is proved to vanish, not assumed to do so.
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped BoundedContinuousFunction

namespace IndexTheory.LeviL2

open FibreTransport

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {P : X → V →L[ℝ] V →L[ℝ] ℝ} (hP : PosPairing P) {Q R QL R' RL : ℝ → X → X → (V →L[ℝ] V)}
  {T A a β A' : ℝ} {S : Set ((X →ᵇ V) × (X →ᵇ V))}

private theorem opHat_fixed (H : Volterra.ParametrixHyp μ Q R T A a β)
    (D : LeviHeat.CoreHyp μ H P QL R' RL S A') {τ : ℝ} (hτ : τ ∈ Ioo 0 (T / 2))
    (hτT : τ ∈ Ioo 0 T) (u : X →ᵇ V)
    (hu : ∀ N : X → V →L[ℝ] V, (∀ t, 0 < t → ∀ x z, (N x).comp (Q t x z) = 0) →
      ∀ x, N x (u x) = 0)
    (hf : heatOp μ hP H hτT (BoundedContinuousFunction.toLp (E := Fib V) 2 μ ℝ (bcfB hP u)) =
      BoundedContinuousFunction.toLp (E := Fib V) 2 μ ℝ (bcfB hP u)) :
    KernelBCF.opHat μ (LeviHeat.leviT μ H) (LeviHeat.continuousOn_leviT μ H) τ u = u := by
  set w := KernelBCF.opHat μ (LeviHeat.leviT μ H) (LeviHeat.continuousOn_leviT μ H) τ u with hw
  have hwx : ∀ x, w x = ∫ y, Volterra.levi μ Q R H.hRc τ x y (u y) ∂μ := by
    intro x
    rw [hw, KernelBCF.opHat_apply μ _ hτ.1]
    simp only [LeviHeat.leviT_eq μ H hτ.2.le]
  have hi : ∀ x, Integrable (fun y => Volterra.levi μ Q R H.hRc τ x y (u y)) μ := fun x =>
    integrable_of_continuous'' μ
      (((continuous_levi μ H hτT).comp (continuous_const.prodMk continuous_id)).clm_apply u.continuous)
  have hval : KernelOp.kApplyCLM μ (continuous_kE μ hP H hτT)
      (BoundedContinuousFunction.toLp (E := Fib V) 2 μ ℝ (bcfB hP u)) = bcfB hP w := by
    refine BoundedContinuousFunction.ext fun x => ?_
    rw [KernelOp.kApplyCLM_apply, bcfB_apply, hwx, ← (B hP x).integral_comp_comm (hi x)]
    refine integral_congr_ae ?_
    filter_upwards [BoundedContinuousFunction.coeFn_toLp (E := Fib V) 2 μ ℝ (bcfB hP u)] with y hy
    rw [hy, bcfB_apply]
    show B hP x (Volterra.levi μ Q R H.hRc τ x y (Binv hP y (B hP y (u y)))) = _
    rw [Binv_B]
  have hlp : BoundedContinuousFunction.toLp (E := Fib V) 2 μ ℝ (bcfB hP w) =
      BoundedContinuousFunction.toLp (E := Fib V) 2 μ ℝ (bcfB hP u) := by
    rw [← hval]
    exact hf
  have hae : ∀ᵐ x ∂μ, w x = u x := by
    have h1 := BoundedContinuousFunction.coeFn_toLp (E := Fib V) 2 μ ℝ (bcfB hP w)
    have h2 := BoundedContinuousFunction.coeFn_toLp (E := Fib V) 2 μ ℝ (bcfB hP u)
    rw [hlp] at h1
    filter_upwards [h1, h2] with x hx₁ hx₂
    exact B_injective hP x (hx₁.symm.trans hx₂)
  obtain ⟨N, hNQ, _, hsep⟩ := D.hsep
  have hwN : ∀ x, N x (w x) = 0 := by
    intro x
    rw [hwx, ← (N x).integral_comp_comm (hi x)]
    have hz : ∀ y, N x (Volterra.levi μ Q R H.hRc τ x y (u y)) = 0 := by
      intro y
      have h := congrArg (fun L : V →L[ℝ] V => L (u y)) (comp_levi_eq_zero μ H N hNQ hτ.1 x y)
      exact h
    simp only [hz, integral_zero]
  exact sub_eq_zero.mp (hsep (w - u) (fun x => by
    change N x (w x - u x) = 0
    rw [map_sub, hwN, hu N hNQ, sub_self]) fun p _ => by
      apply integral_eq_zero_of_ae
      filter_upwards [hae] with x hx
      change P x (w x - u x) (p.1 x) = 0
      rw [hx, sub_self, map_zero, zero_apply])

/-- A fixed heat vector has a continuous representative in the closed operator graph with zero
second component. The strong heat equation and dyadic fixed times supply graph membership. -/
theorem fixed_rep_mem_closed_core (H : Volterra.ParametrixHyp μ Q R T A a β)
    (D : LeviHeat.CoreHyp μ H P QL R' RL S A') {τ : ℝ} (hτ : τ ∈ Ioo 0 (T / 2))
    (hτT : τ ∈ Ioo 0 T) (f : Lp (Fib V) 2 μ) (hf : heatOp μ hP H hτT f = f) :
    ∃ u : X →ᵇ V, f = BoundedContinuousFunction.toLp (E := Fib V) 2 μ ℝ (bcfB hP u) ∧
      (u, 0) ∈ (Submodule.span ℝ S).topologicalClosure := by
  obtain ⟨u, hfu, _, _, huN⟩ := fixed_rep μ hP H D hτ hτT f hf
  refine ⟨u, hfu, ?_⟩
  set F : ℝ → (X →ᵇ V) →L[ℝ] (X →ᵇ V) := KernelBCF.opHat μ (LeviHeat.leviT μ H)
    (LeviHeat.continuousOn_leviT μ H) with hF
  have hfix : ∀ (s : ℝ) (hs : s ∈ Ioo 0 (T / 2)) (hsT : s ∈ Ioo 0 T),
      heatOp μ hP H hsT f = f → F s u = u := by
    intro s hs hsT hsf
    exact opHat_fixed μ hP H D hs hsT u huN (by rw [← hfu]; exact hsf)
  have hFτ : F τ u = u := hfix τ hτ hτT hf
  have hFc : ContinuousOn (fun s => F s u) (Ioi 0) :=
    (KernelBCF.continuousOn_opHat μ (LeviHeat.continuousOn_leviT μ H)).clm_apply continuousOn_const
  have hderiv := intervalIntegral.integral_hasDerivAt_right
    (f := fun s => F s u) (a := τ) (b := τ) (by simp)
    (hFc.stronglyMeasurableAtFilter isOpen_Ioi τ hτ.1)
    (hFc.continuousAt (Ioi_mem_nhds hτ.1))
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
    exact (hsn.mono_right nhdsWithin_le_nhds).eventually (Iio_mem_nhds hτ.2)
  have hlim := hderiv.tendsto_slope.comp hsn
  rw [hFτ] at hlim
  have hG := (Submodule.span ℝ S).isClosed_topologicalClosure
  apply hG.mem_of_tendsto (hlim.prodMk_nhds tendsto_const_nhds)
  filter_upwards [hsmall] with n hn
  have hpos : 0 < τ / 2 ^ n := div_pos hτ.1 (pow_pos two_pos n)
  have h2 : τ / 2 ^ n ∈ Ioo 0 T := LeviMcKeanSinger.pow_mem hτT n
  have h3 : τ + τ / 2 ^ n ∈ Ioo 0 T := ⟨by linarith [hτ.1], by linarith [H.hT]⟩
  have hfixn : heatOp μ hP H h3 f = f := by
    rw [heatOp_add μ hP H D hτ.1 hpos hn hτT h2 h3, ContinuousLinearMap.comp_apply, hf]
    exact fixed_pow μ hP H D hτ hτT hf n
  have hFn : F (τ + τ / 2 ^ n) u = u := hfix _ ⟨by linarith [hτ.1], hn⟩ h3 hfixn
  obtain ⟨C, Λ, HH⟩ := LeviHeat.exists_heatHyp_closure μ H D
  have hm := HeatSymmetry.integral_opHat_mem HH hG hτ.1 (by linarith : τ ≤ τ + τ / 2 ^ n) hn u
  change (∫ s in τ..τ + τ / 2 ^ n, F s u, F τ u - F (τ + τ / 2 ^ n) u) ∈ _ at hm
  rw [hFτ, hFn, sub_self] at hm
  have hsm := (Submodule.span ℝ S).topologicalClosure.smul_mem (τ / 2 ^ n)⁻¹ hm
  simp only [slope_def_module, Function.comp_apply, intervalIntegral.integral_same, sub_zero,
    add_sub_cancel_left]
  convert hsm using 1; simp only [Prod.smul_mk, smul_zero]
  rfl

end IndexTheory.LeviL2
