import IndexTheory.Analysis.LeviFixedRepresentative

/-! # Continuous representatives of heat images -/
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

/-- A heat image has a continuous representative killed by every pointwise annihilator of the parametrix. -/
theorem heatOp_rep (H : Volterra.ParametrixHyp μ Q R T A a β)
    {τ : ℝ} (hτT : τ ∈ Ioo 0 T) (f : Lp (Fib V) 2 μ) :
    ∃ u : X →ᵇ V, heatOp μ hP H hτT f =
      BoundedContinuousFunction.toLp (E := Fib V) 2 μ ℝ (bcfB hP u) ∧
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
  refine ⟨U, ?_, ?_⟩
  · rw [hBU]
    rfl
  · intro N hNQ x
    rw [hUx, ← (N x).integral_comp_comm (hkbi x)]
    have h0 : ∀ y, N x (k x y (b y)) = 0 := by
      intro y
      have := congrArg (fun L : V →L[ℝ] V => L (b y))
        (comp_levi_eq_zero μ H N hNQ hτT.1 x y)
      simpa using this
    simp only [h0, integral_zero]

end LeviL2
end IndexTheory
