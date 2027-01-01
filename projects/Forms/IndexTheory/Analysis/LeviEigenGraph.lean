import IndexTheory.Analysis.HeatGraphIntegral
import IndexTheory.Analysis.LeviHeatRepresentative
import IndexTheory.Analysis.LeviEigenScale

/-! # Heat eigenvectors belong to the closed squared-operator graph -/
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

omit [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] in
private theorem bcfB_smul (m : ℝ) (u : X →ᵇ V) :
    bcfB hP (m • u) = m • bcfB hP u := by
  apply BoundedContinuousFunction.ext
  intro x
  exact map_smul (B hP x) m (u x)

private theorem opHat_eigen (H : Volterra.ParametrixHyp μ Q R T A a β)
    (D : LeviHeat.CoreHyp μ H P QL R' RL S A') {τ : ℝ} (hτ : τ ∈ Ioo 0 (T / 2))
    (hτT : τ ∈ Ioo 0 T) (u : X →ᵇ V) (m : ℝ)
    (hu : ∀ N : X → V →L[ℝ] V, (∀ t, 0 < t → ∀ x z, (N x).comp (Q t x z) = 0) →
      ∀ x, N x (u x) = 0)
    (hf : heatOp μ hP H hτT (BoundedContinuousFunction.toLp (E := Fib V) 2 μ ℝ (bcfB hP u)) =
      m • BoundedContinuousFunction.toLp (E := Fib V) 2 μ ℝ (bcfB hP u)) :
    KernelBCF.opHat μ (LeviHeat.leviT μ H) (LeviHeat.continuousOn_leviT μ H) τ u = m • u := by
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
      BoundedContinuousFunction.toLp (E := Fib V) 2 μ ℝ (bcfB hP (m • u)) := by
    rw [← hval, bcfB_smul, map_smul]
    exact hf
  have hae : ∀ᵐ x ∂μ, w x = (m • u) x := by
    have h1 := BoundedContinuousFunction.coeFn_toLp (E := Fib V) 2 μ ℝ (bcfB hP w)
    have h2 := BoundedContinuousFunction.coeFn_toLp (E := Fib V) 2 μ ℝ (bcfB hP (m • u))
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
  exact sub_eq_zero.mp (hsep (w - m • u) (fun x => by
    change N x (w x - m • u x) = 0
    rw [map_sub, map_smul, hwN, hu N hNQ, smul_zero, sub_self]) fun p _ => by
      apply integral_eq_zero_of_ae
      filter_upwards [hae] with x hx
      change P x (w x - (m • u) x) (p.1 x) = 0
      rw [hx, sub_self, map_zero, zero_apply])

/-- A heat eigenvector for a nonzero eigenvalue has a continuous representative in the same
closed core graph, with generator eigenvalue `-log m / τ`. -/
theorem eigen_rep_mem_closed_core (H : Volterra.ParametrixHyp μ Q R T A a β)
    (D : LeviHeat.CoreHyp μ H P QL R' RL S A') {τ : ℝ} (hτ : τ ∈ Ioo 0 (T / 2))
    (hτT : τ ∈ Ioo 0 T) (f : Lp (Fib V) 2 μ) {m : ℝ} (hm : m ≠ 0)
    (hf : heatOp μ hP H hτT f = m • f) :
    ∃ u : X →ᵇ V, f = BoundedContinuousFunction.toLp (E := Fib V) 2 μ ℝ (bcfB hP u) ∧
      (u, (-Real.log m / τ) • u) ∈ (Submodule.span ℝ S).topologicalClosure := by
  by_cases hf0 : f = 0
  · refine ⟨0, ?_, ?_⟩
    · rw [hf0]
      have hz : bcfB hP 0 = 0 := BoundedContinuousFunction.ext fun x => map_zero (B hP x)
      rw [hz, map_zero]
    · simpa only [smul_zero] using (show (0, 0) ∈ (Submodule.span ℝ S).topologicalClosure from
        (Submodule.span ℝ S).topologicalClosure.zero_mem)
  have hmpos := LeviMcKeanSinger.eigenvalue_pos μ hP H D hτ hτT hf0 hm hf
  obtain ⟨v, hfv, hvN⟩ := heatOp_rep μ hP H hτT f
  let u : X →ᵇ V := m⁻¹ • v
  have hfu : f = BoundedContinuousFunction.toLp (E := Fib V) 2 μ ℝ (bcfB hP u) := by
    change f = BoundedContinuousFunction.toLp (E := Fib V) 2 μ ℝ (bcfB hP (m⁻¹ • v))
    rw [bcfB_smul, map_smul, ← hfv, hf, smul_smul, inv_mul_cancel₀ hm, one_smul]
  have huN : ∀ N : X → V →L[ℝ] V,
      (∀ t, 0 < t → ∀ x z, (N x).comp (Q t x z) = 0) → ∀ x, N x (u x) = 0 := by
    intro N hN x
    change N x (m⁻¹ • v x) = 0
    rw [map_smul, hvN N hN, smul_zero]
  refine ⟨u, hfu, ?_⟩
  set F : ℝ → (X →ᵇ V) →L[ℝ] (X →ᵇ V) := KernelBCF.opHat μ (LeviHeat.leviT μ H)
    (LeviHeat.continuousOn_leviT μ H) with hF
  have heig : ∀ (s : ℝ) (hs : s ∈ Ioo 0 (T / 2)) (hsT : s ∈ Ioo 0 T) (r : ℝ),
      heatOp μ hP H hsT f = r • f → F s u = r • u := by
    intro s hs hsT r hsf
    exact opHat_eigen μ hP H D hs hsT u r huN (by rw [← hfu]; exact hsf)
  have hFτ : F τ u = m • u := heig τ hτ hτT m hf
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
  have hsmall : ∀ᶠ n : ℕ in atTop, τ + τ / 2 ^ n < T / 2 :=
    (hsn.mono_right nhdsWithin_le_nhds).eventually (Iio_mem_nhds hτ.2)
  let c := Real.log m / τ
  let G : ℝ → X →ᵇ V := fun s => (m * Real.exp (c * (s - τ))) • u
  have hGderiv : HasDerivAt G ((m * c) • u) τ := by
    convert (((((hasDerivAt_id τ).sub_const τ).const_mul c).exp).const_mul m).smul_const u using 1 <;>
      simp [G]
  have hlim := hderiv.tendsto_slope.comp hsn
  rw [hFτ] at hlim
  have hlim₂ := hGderiv.tendsto_slope.neg.comp hsn
  have hclosed := (Submodule.span ℝ S).isClosed_topologicalClosure
  have hmem : (m • u, -((m * c) • u)) ∈ (Submodule.span ℝ S).topologicalClosure := by
    apply hclosed.mem_of_tendsto (hlim.prodMk_nhds hlim₂)
    filter_upwards [hsmall] with n hn
    have hpos : 0 < τ / 2 ^ n := div_pos hτ.1 (pow_pos two_pos n)
    have h2 : τ / 2 ^ n ∈ Ioo 0 T := LeviMcKeanSinger.pow_mem hτT n
    have h3 : τ + τ / 2 ^ n ∈ Ioo 0 T := ⟨by linarith [hτ.1], by linarith [H.hT]⟩
    have hcf : c * (τ / 2 ^ n) = Real.log m / 2 ^ n := by
      dsimp [c]
      field_simp [ne_of_gt hτ.1]
    have heign : heatOp μ hP H h3 f = (m * Real.exp (c * (τ / 2 ^ n))) • f := by
      rw [heatOp_add μ hP H D hτ.1 hpos hn hτT h2 h3, ContinuousLinearMap.comp_apply,
        hf, map_smul, LeviMcKeanSinger.eigen_dyadic μ hP H D hτ hτT f hmpos hf n,
        smul_smul, hcf]
    have hFn : F (τ + τ / 2 ^ n) u = (m * Real.exp (c * (τ / 2 ^ n))) • u :=
      heig _ ⟨by linarith [hτ.1], hn⟩ h3 _ heign
    obtain ⟨C, Λ, HH⟩ := LeviHeat.exists_heatHyp_closure μ H D
    have hm := HeatSymmetry.integral_opHat_mem HH hclosed hτ.1
      (by linarith : τ ≤ τ + τ / 2 ^ n) hn u
    change (∫ s in τ..τ + τ / 2 ^ n, F s u, F τ u - F (τ + τ / 2 ^ n) u) ∈ _ at hm
    rw [hFτ, hFn] at hm
    have hsm := (Submodule.span ℝ S).topologicalClosure.smul_mem (τ / 2 ^ n)⁻¹ hm
    change (slope (fun z => ∫ s in τ..z, F s u) τ (τ + τ / 2 ^ n),
      -slope G τ (τ + τ / 2 ^ n)) ∈ (Submodule.span ℝ S).topologicalClosure
    have heq : (slope (fun z => ∫ s in τ..z, F s u) τ (τ + τ / 2 ^ n),
        -slope G τ (τ + τ / 2 ^ n)) =
        (τ / 2 ^ n)⁻¹ • (∫ s in τ..τ + τ / 2 ^ n, F s u,
          m • u - (m * Real.exp (c * (τ / 2 ^ n))) • u) := by
      apply Prod.ext <;>
        simp only [slope_def_module, intervalIntegral.integral_same, sub_zero,
          add_sub_cancel_left, G, sub_self, mul_zero, Real.exp_zero, mul_one, Prod.smul_mk]
      module
    rw [heq]
    exact hsm
  have hscaled := (Submodule.span ℝ S).topologicalClosure.smul_mem m⁻¹ hmem
  simpa only [Prod.smul_mk, smul_neg, smul_smul, mul_neg, ← mul_assoc, inv_mul_cancel₀ hm,
    one_mul, one_smul, ← neg_smul, c, neg_div] using hscaled

end IndexTheory.LeviL2
