import IndexTheory.Analysis.LeviFixedHarmonic
import IndexTheory.Analysis.LeviColumnConditions

/-!
# The continuous representative of a fixed vector

For `f = P_τ f` (`0 < τ < T/2`) the continuous representative `u` of `f` (`f = B u` in `L²`) is the
Bochner integral of heat-kernel columns, `u = ∫ E_τ(·, y) B_y⁻¹ f(y) dμ(y)` in `X →ᵇ V`. Hence:
* `fixed_rep`: `u` is weakly harmonic against the core, every sup-continuous linear condition `ℓ` that
  vanishes on the first components of the core vanishes on `u` (e.g. an APS slice condition), and
  every pointwise annihilator `N` of the parametrix and its error (`N_x ∘ Q = N_x ∘ R = 0`) kills `u`
  (e.g. `N = 1 − π` or `N = 1 − Π⁺`, giving `u(x) ∈ im π_x`, resp. `u(x) ∈ Ω⁺`).
-/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped BoundedContinuousFunction InnerProductSpace Interval

namespace IndexTheory

namespace LeviL2

open FibreTransport

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {P : X → V →L[ℝ] V →L[ℝ] ℝ} (hP : PosPairing P) {Q R QL R' RL : ℝ → X → X → (V →L[ℝ] V)}
  {T A a β A' : ℝ} {S : Set ((X →ᵇ V) × (X →ᵇ V))}

omit [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] [FiniteDimensional ℝ V] in
/-- The columns `(y, b) ↦ k(·, y) b` of a continuous kernel, jointly continuous into `X →ᵇ V`. -/
theorem continuous_colMap {k : X → X → (V →L[ℝ] V)} (hk : Continuous fun p : X × X => k p.1 p.2) :
    Continuous fun p : X × V => (ContinuousMap.isometryEquivBoundedOfCompact X V)
      (ContinuousMap.curry ⟨fun q : (X × V) × X => k q.2 q.1.1 q.1.2,
        (hk.comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst))).clm_apply
          (continuous_snd.comp continuous_fst)⟩ p) :=
  (ContinuousMap.isometryEquivBoundedOfCompact X V).continuous.comp
    (ContinuousMap.curry _).continuous

omit [SecondCountableTopology X] in
/-- An annihilator of the parametrix and its error annihilates the Levi kernel. -/
theorem comp_levi_eq_zero (H : Volterra.ParametrixHyp μ Q R T A a β) (N : X → V →L[ℝ] V)
    (hNQ : ∀ τ, 0 < τ → ∀ x z, (N x).comp (Q τ x z) = 0) {τ : ℝ} (hτ : 0 < τ) (x y : X) :
    (N x).comp (Volterra.levi μ Q R H.hRc τ x y) = 0 := by
  set L := ContinuousLinearMap.compL ℝ V V V (N x) with hL
  have hLa : ∀ K : V →L[ℝ] V, (N x).comp K = L K := fun K => rfl
  have hinner : ∀ s, s < τ → L (∫ z, (Q (τ - s) x z).comp
      (Volterra.kernelSeries μ R H.hRc s (z, y)) ∂μ) = 0 := by
    intro s hs
    by_cases hi : Integrable (fun z => (Q (τ - s) x z).comp
        (Volterra.kernelSeries μ R H.hRc s (z, y))) μ
    · rw [← L.integral_comp_comm hi]
      have h0 : ∀ z, L ((Q (τ - s) x z).comp (Volterra.kernelSeries μ R H.hRc s (z, y))) = 0 := by
        intro z
        rw [← hLa, ← ContinuousLinearMap.comp_assoc, hNQ (τ - s) (sub_pos.mpr hs) x z,
          ContinuousLinearMap.zero_comp]
      simp only [h0, integral_zero]
    · rw [integral_undef hi, map_zero]
  rw [Volterra.levi, ContinuousLinearMap.comp_add, hNQ τ hτ x y, zero_add, hLa]
  by_cases hi : IntervalIntegrable (fun s => ∫ z, (Q (τ - s) x z).comp
      (Volterra.kernelSeries μ R H.hRc s (z, y)) ∂μ) volume 0 τ
  · rw [← L.intervalIntegral_comp_comm hi]
    have hae : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ι (0 : ℝ) τ →
        L (∫ z, (Q (τ - s) x z).comp (Volterra.kernelSeries μ R H.hRc s (z, y)) ∂μ) = 0 := by
      filter_upwards [show ∀ᵐ s ∂(volume : Measure ℝ), s ≠ τ by rw [ae_iff]; simp] with s hst hs
      rw [uIoc_of_le hτ.le] at hs
      exact hinner s (lt_of_le_of_ne hs.2 hst)
    rw [intervalIntegral.integral_congr_ae (hae.mono fun s h hs => h hs)]
    exact intervalIntegral.integral_zero
  · rw [intervalIntegral.integral_undef hi, map_zero]

/-- **The continuous representative of a fixed vector** is weakly harmonic, satisfies every closed
linear condition of the core, and is killed by every annihilator of the parametrix. -/
theorem fixed_rep (H : Volterra.ParametrixHyp μ Q R T A a β)
    (D : LeviHeat.CoreHyp μ H P QL R' RL S A') {τ : ℝ} (hτ : τ ∈ Ioo 0 (T / 2))
    (hτT : τ ∈ Ioo 0 T) (f : Lp (Fib V) 2 μ) (hf : heatOp μ hP H hτT f = f) :
    ∃ u : X →ᵇ V, f = BoundedContinuousFunction.toLp (E := Fib V) 2 μ ℝ (bcfB hP u) ∧
      (∀ p ∈ S, ∫ x, P x (u x) (p.2 x) ∂μ = 0) ∧
      (∀ ℓ : (X →ᵇ V) →L[ℝ] ℝ, (∀ p ∈ S, ℓ p.1 = 0) → ℓ u = 0) ∧
      (∀ N : X → V →L[ℝ] V, (∀ t, 0 < t → ∀ x z, (N x).comp (Q t x z) = 0) →
        ∀ x, N x (u x) = 0) := by
  have hk := continuous_levi μ H hτT
  set k : X → X → (V →L[ℝ] V) := fun x y => Volterra.levi μ Q R H.hRc τ x y with hk_def
  set b : X → V := fun y => Binv hP y (f y) with hb_def
  have hbm : AEStronglyMeasurable b μ :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      ((continuous_Binv hP).aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable f))
  set Φ := fun p : X × V => (ContinuousMap.isometryEquivBoundedOfCompact X V)
      (ContinuousMap.curry ⟨fun q : (X × V) × X => k q.2 q.1.1 q.1.2,
        (hk.comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst))).clm_apply
          (continuous_snd.comp continuous_fst)⟩ p) with hΦ_def
  have hΦ : Continuous Φ := continuous_colMap hk
  have hΦx : ∀ p x, Φ p x = k x p.1 p.2 := fun p x => rfl
  set F : X → X →ᵇ V := fun y => Φ (y, b y) with hF_def
  -- bounds
  obtain ⟨Kk, hKk⟩ := isCompact_univ.exists_bound_of_continuousOn hk.continuousOn
  obtain ⟨CB, hCB⟩ := isCompact_univ.exists_bound_of_continuousOn (continuous_Binv hP).continuousOn
  set K₁ := max Kk 0 with hK₁
  set K₂ := max CB 0 with hK₂
  have hK₁0 : 0 ≤ K₁ := le_max_right _ _
  have hK₂0 : 0 ≤ K₂ := le_max_right _ _
  have hkb : ∀ x y, ‖k x y‖ ≤ K₁ := fun x y => (hKk (x, y) (mem_univ _)).trans (le_max_left _ _)
  have hbb : ∀ y, ‖b y‖ ≤ K₂ * ‖f y‖ := fun y =>
    ((Binv hP y).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ((hCB y (mem_univ _)).trans (le_max_left _ _)) (norm_nonneg _))
  have hfi : Integrable (fun y => ‖f y‖) μ :=
    ((Lp.memLp f).integrable (by norm_num)).norm
  have hFb : ∀ y, ‖F y‖ ≤ K₁ * (K₂ * ‖f y‖) := by
    intro y
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x => ?_
    rw [hF_def, hΦx]
    exact ((k x y).le_opNorm _).trans (mul_le_mul (hkb x y) (hbb y) (norm_nonneg _) hK₁0)
  have hFi : Integrable F μ :=
    Integrable.mono' ((hfi.const_mul K₂).const_mul K₁)
      (hΦ.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk hbm))
      (Eventually.of_forall hFb)
  have hkbi : ∀ x, Integrable (fun y => k x y (b y)) μ := by
    intro x
    have h := (BoundedContinuousFunction.evalCLM ℝ x).integrable_comp hFi
    exact h
  set U : X →ᵇ V := ∫ y, F y ∂μ with hU_def
  have hUx : ∀ x, U x = ∫ y, k x y (b y) ∂μ := by
    intro x
    rw [hU_def, ← BoundedContinuousFunction.evalCLM_apply ℝ x,
      ← (BoundedContinuousFunction.evalCLM ℝ x).integral_comp_comm hFi]
    rfl
  -- `B U` is the kernel application of `f`
  have hBU : bcfB hP U = KernelOp.kApplyCLM μ (continuous_kE μ hP H hτT) f := by
    refine BoundedContinuousFunction.ext fun x => ?_
    rw [bcfB_apply, KernelOp.kApplyCLM_apply, hUx, ← (B hP x).integral_comp_comm (hkbi x)]
    rfl
  have hfU : f = BoundedContinuousFunction.toLp (E := Fib V) 2 μ ℝ (bcfB hP U) := by
    rw [hBU]
    exact hf.symm
  refine ⟨U, hfU, ?_, ?_, ?_⟩
  · -- weak harmonicity, through an a.e. equal representative
    obtain ⟨u', hfu', hw⟩ := fixed_weakHarmonic μ hP H D hτ hτT f hf
    have hae : (fun x => bcfB hP U x) =ᵐ[μ] fun x => bcfB hP u' x := by
      have h1 := BoundedContinuousFunction.coeFn_toLp (E := Fib V) 2 μ ℝ (bcfB hP U)
      have h2 := BoundedContinuousFunction.coeFn_toLp (E := Fib V) 2 μ ℝ (bcfB hP u')
      rw [← hfU] at h1
      rw [← hfu'] at h2
      exact h1.symm.trans h2
    intro p hp
    rw [← hw p hp]
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [bcfB_apply, bcfB_apply] at hx
    have hx' : U x = u' x := by
      have := congrArg (Binv hP x) hx
      rwa [Binv_B, Binv_B] at this
    rw [hx']
  · intro ℓ hℓ
    rw [hU_def, ← ℓ.integral_comp_comm hFi]
    have h0 : ∀ y, ℓ (F y) = 0 := by
      intro y
      have hcol : F y = HeatSymmetry.col (LeviHeat.continuousOn_leviT μ H) τ y (b y) := by
        refine BoundedContinuousFunction.ext fun x => ?_
        rw [LeviHeat.col_leviT_apply μ H hτ]
        rfl
      rw [hcol]
      exact LeviHeat.col_eq_zero_of_core μ H D ℓ hℓ hτ y (b y)
    simp only [h0, integral_zero]
  · intro N hNQ x
    rw [hUx, ← (N x).integral_comp_comm (hkbi x)]
    have h0 : ∀ y, N x (k x y (b y)) = 0 := by
      intro y
      have := congrArg (fun L : V →L[ℝ] V => L (b y))
        (comp_levi_eq_zero μ H N hNQ hτ.1 x y)
      simpa using this
    simp only [h0, integral_zero]

end LeviL2

end IndexTheory
