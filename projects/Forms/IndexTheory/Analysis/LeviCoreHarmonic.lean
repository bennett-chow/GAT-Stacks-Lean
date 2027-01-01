import IndexTheory.Analysis.LeviFixedRepresentative

/-!
# Harmonic sections in the closed heat core are fixed by the Levi heat operators

The closed graph, rather than a supplied fixed-space equality, is the input: if `(u, 0)` lies in
its closed linear span, weak heat evolution and the initial condition show that every heat
operator fixes the represented section. This supplies the reverse analytic direction of the
APS kernel comparison once geometric domain membership has been established.
-/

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

include hP in
/-- A section with zero second component in the closed core is fixed by the corrected heat
kernel, pointwise. -/
theorem integral_levi_eq_of_mem_closed_core (H : Volterra.ParametrixHyp μ Q R T A a β)
    (D : LeviHeat.CoreHyp μ H P QL R' RL S A') (u : X →ᵇ V)
    (hu : (u, 0) ∈ (Submodule.span ℝ S).topologicalClosure)
    {τ : ℝ} (hτ : τ ∈ Ioo 0 (T / 2)) (x : X) :
    (∫ y, Volterra.levi μ Q R H.hRc τ x y (u y) ∂μ) = u x := by
  obtain ⟨C, Λ, HH⟩ := LeviHeat.exists_heatHyp_closure μ H D
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (E := V →L[ℝ] V →L[ℝ] ℝ) D.hP.continuousOn
  have hpair : ∀ b : V, HeatSymmetry.ell μ P (LeviHeat.leviT μ H) x b τ u = P x b (u x) := by
    intro b
    have hbound := HeatSymmetry.abs_ell_sub_le μ HH (fun y => hM y (mem_univ y)) x b hu hτ
    simp only [norm_zero, mul_zero, zero_mul] at hbound
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hbound (abs_nonneg _)))
  have hτT : τ ∈ Ioo 0 T := ⟨hτ.1, by linarith [hτ.2, H.hT]⟩
  have hi : Integrable (fun y => Volterra.levi μ Q R H.hRc τ x y (u y)) μ :=
    integrable_of_continuous'' μ
      (((continuous_levi μ H hτT).comp (continuous_const.prodMk continuous_id)).clm_apply u.continuous)
  have heq : ∀ b : V, P x b (∫ y, Volterra.levi μ Q R H.hRc τ x y (u y) ∂μ) = P x b (u x) := by
    intro b
    rw [← hpair b, ← (P x b).integral_comp_comm hi]
    unfold HeatSymmetry.ell
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change P x b (Volterra.levi μ Q R H.hRc τ x y (u y)) =
      P y (LeviHeat.leviT μ H τ y x b) (u y)
    rw [LeviHeat.leviT_eq μ H hτ.2.le]
    exact (LeviHeat.levi_symmetry μ H D x y b (u y) hτ).trans (hP.symm y _ _)
  set v := (∫ y, Volterra.levi μ Q R H.hRc τ x y (u y) ∂μ) - u x with hv
  have hv0 : P x v v = 0 := by
    rw [hv, map_sub, heq, sub_self]
  by_contra hne
  exact (ne_of_gt (hP.pos x v (sub_ne_zero.mpr hne))) hv0

/-- A section with zero second component in the closed core represents a fixed vector of
all sufficiently small corrected heat operators. -/
theorem heatOp_fixed_of_mem_closed_core (H : Volterra.ParametrixHyp μ Q R T A a β)
    (D : LeviHeat.CoreHyp μ H P QL R' RL S A') (u : X →ᵇ V)
    (hu : (u, 0) ∈ (Submodule.span ℝ S).topologicalClosure)
    {τ : ℝ} (hτ : τ ∈ Ioo 0 (T / 2)) (hτT : τ ∈ Ioo 0 T) :
    heatOp μ hP H hτT (BoundedContinuousFunction.toLp (E := Fib V) 2 μ ℝ (bcfB hP u)) =
      BoundedContinuousFunction.toLp (E := Fib V) 2 μ ℝ (bcfB hP u) := by
  have hval : KernelOp.kApplyCLM μ (continuous_kE μ hP H hτT)
      (BoundedContinuousFunction.toLp (E := Fib V) 2 μ ℝ (bcfB hP u)) = bcfB hP u := by
    refine BoundedContinuousFunction.ext fun x => ?_
    have hi : Integrable (fun y => Volterra.levi μ Q R H.hRc τ x y (u y)) μ :=
      integrable_of_continuous'' μ
        (((continuous_levi μ H hτT).comp (continuous_const.prodMk continuous_id)).clm_apply u.continuous)
    rw [KernelOp.kApplyCLM_apply, bcfB_apply,
      ← integral_levi_eq_of_mem_closed_core μ hP H D u hu hτ x,
      ← (B hP x).integral_comp_comm hi]
    refine integral_congr_ae ?_
    filter_upwards [BoundedContinuousFunction.coeFn_toLp (E := Fib V) 2 μ ℝ (bcfB hP u)] with y hy
    rw [hy, bcfB_apply]
    show B hP x (Volterra.levi μ Q R H.hRc τ x y (Binv hP y (B hP y (u y)))) = _
    rw [Binv_B]
  change BoundedContinuousFunction.toLp (E := Fib V) 2 μ ℝ
    (KernelOp.kApplyCLM μ (continuous_kE μ hP H hτT)
      (BoundedContinuousFunction.toLp (E := Fib V) 2 μ ℝ (bcfB hP u))) = _
  rw [hval]

end IndexTheory.LeviL2
