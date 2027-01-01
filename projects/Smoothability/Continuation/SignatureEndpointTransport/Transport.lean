import Continuation.SignatureEndpointTransport.LocalTransport
import Continuation.SignatureEndpointTransport.Uniqueness

/-! Actual parallel transport across a finite chart subdivision, with endpoint gluing. -/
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

private theorem exists_parallel_transport_on_Icc_of_left_endpoint
    (cov : CovariantDerivative I F V) (hcov : ∀ ⦃u : Set M⦄, IsOpen u →
      ContMDiffCovariantDerivativeOn F ∞ cov.toFun u)
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b)) :
    ∃ T : ∀ t : ℝ, V (γ a) ≃L[ℝ] V (γ t),
      (∀ v : V (γ a), T a v = v) ∧
      (∀ v : V (γ a), MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
        (fun t => (⟨γ t, T t v⟩ : TotalSpace F V)) (Icc a b)) ∧
      ∀ v : V (γ a), ∀ t ∈ Icc a b,
        cov.derivAlongWithin γ (fun s => T s v) (Icc a b) t = 0 := by
  classical
  let cover : M → Set (Icc a b) := fun x =>
    (fun t : Icc a b => γ t) ⁻¹' (trivializationAt F V x).baseSet
  have hcoverOpen : ∀ x, IsOpen (cover x) := fun x =>
    (trivializationAt F V x).open_baseSet.preimage hγ.continuousOn.domRestrict
  have hcover : (univ : Set (Icc a b)) ⊆ ⋃ x, cover x := by
    intro t _
    exact mem_iUnion.mpr ⟨γ t, mem_baseSet_trivializationAt F V (γ t)⟩
  obtain ⟨τ, hτ₀, hmono, ⟨N, hN⟩, hτ⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc hab hcoverOpen hcover
  have hstep (n : ℕ) :
      ∃ T : ∀ t : ℝ, V (γ a) ≃L[ℝ] V (γ t),
        (∀ v : V (γ a), T a v = v) ∧
        (∀ v : V (γ a), MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
          (fun t => (⟨γ t, T t v⟩ : TotalSpace F V)) (Icc a (τ n : ℝ))) ∧
        ∀ v : V (γ a), ∀ t ∈ Icc a (τ n : ℝ),
          cov.derivAlongWithin γ (fun s => T s v) (Icc a (τ n : ℝ)) t = 0 := by
    induction n with
    | zero =>
      rw [hτ₀, Icc_self]
      let T (t : ℝ) : V (γ a) ≃L[ℝ] V (γ t) :=
        (VectorBundle.continuousLinearEquivAt ℝ F V (γ a)).trans
          (VectorBundle.continuousLinearEquivAt ℝ F V (γ t)).symm
      refine ⟨T, ?_, ?_, ?_⟩
      · intro v
        simp only [T, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_apply_apply]
      · intro v t ht
        have hta : t = a := ht
        subst t
        apply (mdifferentiableWithinAt_const (c := (⟨γ a, T a v⟩ : TotalSpace F V))).congr
        · intro s hs
          have hsa : s = a := hs
          subst s
          rfl
        · rfl
      · intro v t ht
        have hta : t = a := ht
        subst t
        exact cov.derivAlongWithin_singleton γ (fun s => T s v) a
    | succ n ih =>
      obtain ⟨T, hT₀, hTdiff, hTpar⟩ := ih
      obtain ⟨x, hx⟩ := hτ n
      let e := trivializationAt F V x
      have hle : (τ n : ℝ) ≤ τ (n + 1) := hmono (Nat.le_succ n)
      have hsub : Icc (τ n : ℝ) (τ (n + 1) : ℝ) ⊆ Icc a b := fun t ht =>
        ⟨(τ n).property.1.trans ht.1, ht.2.trans (τ (n + 1)).property.2⟩
      have he : ∀ t ∈ Icc (τ n : ℝ) (τ (n + 1) : ℝ), γ t ∈ e.baseSet := by
        intro t ht
        exact hx (show (⟨t, hsub ht⟩ : Icc a b) ∈ Icc (τ n) (τ (n + 1)) from ht)
      obtain ⟨S, hS₀, hSdiff, hSpar⟩ :=
        cov.exists_differentiable_parallel_transport_in_trivialization_on_Icc_of_local
          hcov e (left_mem_Icc.mpr hle) (hγ.mono hsub) he
      let R (t : ℝ) : V (γ a) ≃L[ℝ] V (γ t) := (T (τ n)).trans (S t)
      have hR₀ (v : V (γ a)) : R (τ n) v = T (τ n) v := hS₀ (T (τ n) v)
      have hRdiff (v : V (γ a)) : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
          (fun t => (⟨γ t, R t v⟩ : TotalSpace F V)) (Icc (τ n : ℝ) (τ (n + 1) : ℝ)) := by
        exact hSdiff (T (τ n) v)
      let U (t : ℝ) : V (γ a) ≃L[ℝ] V (γ t) := if t ≤ τ n then T t else R t
      have hU (v : V (γ a)) :
          MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
            (fun t => (⟨γ t, U t v⟩ : TotalSpace F V)) (Icc a (τ (n + 1) : ℝ)) ∧
          ∀ t ∈ Icc a (τ (n + 1) : ℝ),
            cov.derivAlongWithin γ (fun s => U s v) (Icc a (τ (n + 1) : ℝ)) t = 0 := by
        have hγsmall := hγ.mono (Icc_subset_Icc_right (τ (n + 1)).property.2)
        have h := cov.parallel_piecewise_on_Icc ⟨(τ n).property.1, hle⟩
          (hγsmall.mdifferentiableOn (by simp)) (hTdiff v) (hRdiff v) (hTpar v)
          (hSpar (T (τ n) v)) (hR₀ v).symm
        have hUapply (t : ℝ) : U t v = if t ≤ τ n then T t v else R t v := by
          dsimp only [U]
          split_ifs <;> rfl
        simp_rw [hUapply]
        exact h
      refine ⟨U, ?_, fun v => (hU v).1, fun v => (hU v).2⟩
      intro v
      dsimp only [U]
      rw [ite_eq_left (τ n).property.1]
      exact hT₀ v
  have h := hstep N
  simpa only [hN N le_rfl] using h

/-- A C1 curve has actual invertible parallel transport on every closed interval. -/
theorem exists_differentiable_parallel_transport_on_Icc_of_local
    (cov : CovariantDerivative I F V) (hcov : ∀ ⦃u : Set M⦄, IsOpen u →
      ContMDiffCovariantDerivativeOn F ∞ cov.toFun u)
    {γ : ℝ → M} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b)) :
    ∃ T : ∀ t : ℝ, V (γ t₀) ≃L[ℝ] V (γ t),
      (∀ v : V (γ t₀), T t₀ v = v) ∧
      (∀ v : V (γ t₀), MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
        (fun t => (⟨γ t, T t v⟩ : TotalSpace F V)) (Icc a b)) ∧
      ∀ v : V (γ t₀), ∀ t ∈ Icc a b,
        cov.derivAlongWithin γ (fun s => T s v) (Icc a b) t = 0 := by
  obtain ⟨S, _, hSdiff, hSpar⟩ :=
    exists_parallel_transport_on_Icc_of_left_endpoint cov hcov (ht₀.1.trans ht₀.2) hγ
  let T (t : ℝ) : V (γ t₀) ≃L[ℝ] V (γ t) := (S t₀).symm.trans (S t)
  exact ⟨T, fun v => (S t₀).apply_symm_apply v,
    fun v => hSdiff ((S t₀).symm v), fun v => hSpar ((S t₀).symm v)⟩


end CovariantDerivative
