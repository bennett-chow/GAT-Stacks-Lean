import Continuation.SignatureEndpointTransport.LocalRegularity

/-! Invertible parallel transport for a C1 curve contained in one actual bundle chart. -/
noncomputable section
open Bundle Set Filter
open scoped Manifold ContDiff Topology
namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

/-- A C1 curve in one bundle chart has actual invertible parallel transport on the
whole closed interval. The connection and fibers are unchanged. -/
theorem exists_differentiable_parallel_transport_in_trivialization_on_Icc_of_local
    (cov : CovariantDerivative I F V) (hcov : ∀ ⦃u : Set M⦄, IsOpen u →
      ContMDiffCovariantDerivativeOn F ∞ cov.toFun u)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
    [MemTrivializationAtlas e] {γ : ℝ → M} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc a b))
    (he : ∀ t ∈ Icc a b, γ t ∈ e.baseSet) :
    ∃ T : ∀ t : ℝ, V (γ t₀) ≃L[ℝ] V (γ t),
      (∀ v : V (γ t₀), T t₀ v = v) ∧
      (∀ v : V (γ t₀), MDifferentiableOn 𝓘(ℝ) (I.prod 𝓘(ℝ, F))
        (fun t => (⟨γ t, T t v⟩ : TotalSpace F V)) (Icc a b)) ∧
      ∀ v : V (γ t₀), ∀ t ∈ Icc a b,
        cov.derivAlongWithin γ (fun r => T r v) (Icc a b) t = 0 := by
  classical
  rcases lt_or_eq_of_le (ht₀.1.trans ht₀.2) with hab | hab
  swap
  · subst b
    have hta : t₀ = a := le_antisymm ht₀.2 ht₀.1
    subst t₀
    let T (t : ℝ) : V (γ a) ≃L[ℝ] V (γ t) :=
      (VectorBundle.continuousLinearEquivAt ℝ F V (γ a)).trans
        (VectorBundle.continuousLinearEquivAt ℝ F V (γ t)).symm
    refine ⟨T, ?_, ?_, ?_⟩
    · intro v
      exact (VectorBundle.continuousLinearEquivAt ℝ F V (γ a)).symm_apply_apply v
    · intro v t ht
      have hta : t = a := le_antisymm ht.2 ht.1
      subst t
      apply (mdifferentiableWithinAt_const (c := (⟨γ a, T a v⟩ : TotalSpace F V))).congr
      · intro r hr
        have hra : r = a := le_antisymm hr.2 hr.1
        subst r
        rfl
      · rfl
    · intro v t ht
      have hta : t = a := le_antisymm ht.2 ht.1
      subst t
      simpa only [Icc_self] using cov.derivAlongWithin_singleton γ (fun r => T r v) a
  let A : ℝ → F →L[ℝ] F := fun t => -cov.connectionForm e (γ t)
    (mfderivWithin 𝓘(ℝ) I γ (Icc a b) t ((NormedSpace.fromTangentSpace t).symm 1))
  have hA : ContinuousOn A (Icc a b) :=
    (continuousOn_connectionForm_curve_of_local cov hcov e (uniqueDiffOn_Icc hab) hγ he).neg
  obtain ⟨Φ, hΦ₀, hΦ, hinv⟩ :=
    DifferentialGeometry.Analysis.ODE.Flow.exists_linear_ode_fundamental_on_Icc ht₀ hA
  let T (t : ℝ) : V (γ t₀) ≃L[ℝ] V (γ t) := if ht : t ∈ Icc a b then
    ((e.continuousLinearEquivAt ℝ (γ t₀) (he t₀ ht₀)).trans
      (hinv t ht).choose).trans (e.continuousLinearEquivAt ℝ (γ t) (he t ht)).symm
    else (VectorBundle.continuousLinearEquivAt ℝ F V (γ t₀)).trans
      (VectorBundle.continuousLinearEquivAt ℝ F V (γ t)).symm
  have hT (t : ℝ) (ht : t ∈ Icc a b) (v : V (γ t₀)) :
      T t v = e.symmL ℝ (γ t) (Φ t (e.continuousLinearMapAt ℝ (γ t₀) v)) := by
    have hΦeq := congrArg (fun L : F →L[ℝ] F => L
      (e.continuousLinearMapAt ℝ (γ t₀) v)) (hinv t ht).choose_spec
    simp only [T, dite_eq_left ht, ContinuousLinearEquiv.trans_apply]
    rw [e.coe_continuousLinearEquivAt_eq (he t₀ ht₀)]
    rw [← hΦeq, e.symm_continuousLinearEquivAt_eq (he t ht)]
    rfl
  have hΦv (v : F) (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (fun r => Φ r v) (A t (Φ t v)) (Icc a b) t := by
    simpa only [ContinuousLinearMap.comp_apply, map_zero, add_zero] using
      (hΦ t ht).clm_apply (hasDerivWithinAt_const t (Icc a b) v)
  have hdiff (v : V (γ t₀)) : MDifferentiableOn 𝓘(ℝ) (I.prod 𝓘(ℝ, F))
      (fun t => (⟨γ t, T t v⟩ : TotalSpace F V)) (Icc a b) := by
    let v₀ := e.continuousLinearMapAt ℝ (γ t₀) v
    have hY : MDifferentiableOn 𝓘(ℝ) 𝓘(ℝ, F) (fun t => Φ t v₀) (Icc a b) := by
      intro t ht
      rw [mdifferentiableWithinAt_iff_differentiableWithinAt]
      exact (hΦv v₀ t ht).differentiableWithinAt
    have h := (e.contMDiffOn_symm (n := ∞)).mdifferentiableOn (by simp) |>.comp
      ((hγ.mdifferentiableOn one_ne_zero).prodMk hY)
      (fun t ht => e.mem_target.mpr (he t ht))
    apply h.congr
    intro t ht
    dsimp only [Function.comp_apply]
    rw [hT t ht, e.symmL_apply (he t ht), e.mk_symm (he t ht)]
  refine ⟨T, ?_, hdiff, ?_⟩
  · intro v
    rw [hT t₀ ht₀, hΦ₀, ContinuousLinearMap.id_apply,
      e.symmL_continuousLinearMapAt (he t₀ ht₀)]
  · intro v t ht
    let v₀ := e.continuousLinearMapAt ℝ (γ t₀) v
    have hcoord (r : ℝ) (hr : r ∈ Icc a b) :
        e.continuousLinearMapAt ℝ (γ r) (T r v) = Φ r v₀ := by
      rw [hT r hr, e.continuousLinearMapAt_symmL (he r hr)]
    have hD := (hΦv v₀ t ht).congr hcoord (hcoord t ht)
    rw [cov.derivAlongWithin_eq e (he t ht) (hdiff v t ht),
      hD.derivWithin (uniqueDiffOn_Icc hab t ht), hcoord t ht]
    simp only [A, neg_apply, neg_add_cancel, map_zero]

end CovariantDerivative
