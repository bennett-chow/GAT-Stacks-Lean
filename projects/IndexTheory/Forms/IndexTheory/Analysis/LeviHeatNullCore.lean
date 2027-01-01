import IndexTheory.Analysis.LeviL2

/-! # A null heat vector is orthogonal to the actual core -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BoundedContinuousFunction InnerProductSpace
namespace IndexTheory.LeviL2
open FibreTransport
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {P : X → V →L[ℝ] V →L[ℝ] ℝ} (hP : PosPairing P) {Q R QL R' RL : ℝ → X → X → (V →L[ℝ] V)}
  {T A a β A' : ℝ} {S : Set ((X →ᵇ V) × (X →ᵇ V))}

/-- The heat kernel can have a null complement to the physical core; every null vector is
orthogonal to that core without requiring density in the entire ambient L² space. -/
theorem inner_core_eq_zero_of_heatOp_eq_zero (H : Volterra.ParametrixHyp μ Q R T A a β)
    (D : LeviHeat.CoreHyp μ H P QL R' RL S A')
    {τ : ℝ} (hτ : τ ∈ Ioo 0 (T / 2)) (hτT : τ ∈ Ioo 0 T)
    (f : Lp (Fib V) 2 μ) (hf : heatOp μ hP H hτT f = 0) :
    ∀ p ∈ S, ⟪f, BoundedContinuousFunction.toLp (E := Fib V) 2 μ ℝ (bcfB hP p.1)⟫_ℝ = 0 := by
  have hT := H.hT
  have hβ1 := H.hβ1
  set s : ℕ → ℝ := fun n => τ * (1 / 2) ^ n with hs
  have hs_pos : ∀ n, 0 < s n := fun n => mul_pos hτ.1 (pow_pos (by norm_num) n)
  have hs_le : ∀ n, s n ≤ τ := fun n =>
    mul_le_of_le_one_right hτ.1.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hsT2 : ∀ n, s n ∈ Ioo 0 (T / 2) := fun n => ⟨hs_pos n, (hs_le n).trans_lt hτ.2⟩
  have hsT : ∀ n, s n ∈ Ioo 0 T := fun n => ⟨hs_pos n, (hsT2 n).2.trans (by linarith)⟩
  have hsucc : ∀ n, s (n + 1) + s (n + 1) = s n := fun n => by
    simp only [hs, pow_succ]
    ring
  have hsymm : ∀ n (f g : Lp (Fib V) 2 μ),
      ⟪heatOp μ hP H (hsT n) f, g⟫_ℝ = ⟪f, heatOp μ hP H (hsT n) g⟫_ℝ := fun n f g =>
    KernelOp.kernelOp_isSymmetric μ (continuous_kE μ hP H (hsT n)) (kE_symm μ hP H D (hsT2 n)) f g
  -- `P_{τ/2ⁿ} f = 0`
  have hzero : ∀ n, heatOp μ hP H (hsT n) f = 0 := by
    intro n
    induction n with
    | zero =>
      rw [heatOp_congr μ hP H (by simp [hs] : s 0 = τ) (hsT 0) hτT]
      exact hf
    | succ n ih =>
      have hd := heatOp_double μ hP H D (hs_pos (n + 1)) (by rw [hsucc]; exact (hsT2 n).2)
        (hsT (n + 1)) (by rw [hsucc]; exact hsT n)
      rw [← heatOp_congr μ hP H (hsucc n) (by rw [hsucc]; exact hsT n) (hsT n), hd,
        ContinuousLinearMap.comp_apply] at ih
      have h2 : ‖heatOp μ hP H (hsT (n + 1)) f‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, hsymm (n + 1) f, ih, inner_zero_right]
      exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2)
  -- `f` is orthogonal to the core
  have horth : ∀ p ∈ S,
      ⟪f, BoundedContinuousFunction.toLp (E := Fib V) 2 μ ℝ (bcfB hP p.1)⟫_ℝ = 0 := by
    intro p hp
    set G := BoundedContinuousFunction.toLp (E := Fib V) 2 μ ℝ (bcfB hP p.1) with hG
    obtain ⟨K, hK⟩ := exists_norm_heat_sub_le μ hP H D hp
    set c : ℝ := ‖(BoundedContinuousFunction.toLp (E := Fib V) 2 μ ℝ :
      (X →ᵇ Fib V) →L[ℝ] Lp (Fib V) 2 μ)‖ with hc
    have hbd : ∀ n, ‖heatOp μ hP H (hsT n) G - G‖ ≤ c * max (K * s n ^ (1 - β)) 0 := by
      intro n
      have e : heatOp μ hP H (hsT n) G - G = BoundedContinuousFunction.toLp (E := Fib V) 2 μ ℝ
          (KernelOp.kApplyCLM μ (continuous_kE μ hP H (hsT n)) G - bcfB hP p.1) := by
        rw [map_sub]
        rfl
      rw [e]
      refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      refine (BoundedContinuousFunction.norm_le (le_max_right _ _)).mpr fun x => ?_
      exact (hK (s n) (hsT2 n) x).trans (le_max_left _ _)
    have hs0 : Tendsto s atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul τ
      rwa [mul_zero] at this
    have hpow : Tendsto (fun n => s n ^ (1 - β)) atTop (𝓝 0) := by
      have h := (Real.continuousAt_rpow_const 0 (1 - β) (Or.inr (by linarith))).tendsto.comp hs0
      rwa [Real.zero_rpow (by linarith)] at h
    have hlim0 : Tendsto (fun n => c * max (K * s n ^ (1 - β)) 0) atTop (𝓝 0) := by
      have h := ((hpow.const_mul K).max (tendsto_const_nhds (x := (0 : ℝ)))).const_mul c
      rw [mul_zero, max_self, mul_zero] at h
      exact h
    have hconv : Tendsto (fun n => heatOp μ hP H (hsT n) G) atTop (𝓝 G) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun n => norm_nonneg _) hbd hlim0
    have h1 : Tendsto (fun n => ⟪f, heatOp μ hP H (hsT n) G⟫_ℝ) atTop (𝓝 ⟪f, G⟫_ℝ) :=
      tendsto_const_nhds.inner hconv
    have h2 : ∀ n, ⟪f, heatOp μ hP H (hsT n) G⟫_ℝ = 0 := fun n => by
      rw [← hsymm n, hzero n, inner_zero_left]
    simp only [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  exact horth

end IndexTheory.LeviL2
