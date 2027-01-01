import Continuation.SignatureEndpointTransport.LocalRegularity

/-! Uniqueness of actual parallel sections across charts on any interval. -/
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

private theorem parallel_section_eq_in_trivialization_on_Icc
    (cov : CovariantDerivative I F V) (hcov : ∀ ⦃u : Set M⦄, IsOpen u →
      ContMDiffCovariantDerivativeOn F ∞ cov.toFun u)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
    [MemTrivializationAtlas e] {γ : ℝ → M} {a b t₀ : ℝ}
    {Z W : ∀ t : ℝ, V (γ t)} (ht₀ : t₀ ∈ Icc a b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b))
    (he : ∀ t ∈ Icc a b, γ t ∈ e.baseSet)
    (hZ : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun t => (⟨γ t, Z t⟩ : TotalSpace F V)) (Icc a b))
    (hW : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun t => (⟨γ t, W t⟩ : TotalSpace F V)) (Icc a b))
    (hZpar : ∀ t ∈ Icc a b, cov.derivAlongWithin γ Z (Icc a b) t = 0)
    (hWpar : ∀ t ∈ Icc a b, cov.derivAlongWithin γ W (Icc a b) t = 0)
    (hinit : Z t₀ = W t₀) : ∀ t ∈ Icc a b, Z t = W t := by
  rcases lt_or_eq_of_le (ht₀.1.trans ht₀.2) with hab | hab
  swap
  · intro t ht
    have htt₀ : t = t₀ := by linarith [ht.1, ht.2, ht₀.1, ht₀.2]
    subst t
    exact hinit
  let A : ℝ → F →L[ℝ] F := fun t => -cov.connectionForm e (γ t)
    (mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc a b) t ((NormedSpace.fromTangentSpace t).symm 1))
  have hA : ContinuousOn A (Icc a b) :=
    (continuousOn_connectionForm_curve_of_local cov hcov e (uniqueDiffOn_Icc hab) hγ he).neg
  have hode (U : ∀ t : ℝ, V (γ t))
      (hU : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
        (fun t => (⟨γ t, U t⟩ : TotalSpace F V)) (Icc a b))
      (hUpar : ∀ t ∈ Icc a b, cov.derivAlongWithin γ U (Icc a b) t = 0)
      (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (fun s => e.continuousLinearMapAt ℝ (γ s) (U s))
        (A t (e.continuousLinearMapAt ℝ (γ t) (U t))) (Icc a b) t := by
    have hc := (e.mdifferentiableWithinAt_totalSpace_iff I
      (fun s => (⟨γ s, U s⟩ : TotalSpace F V)) (e.mem_source.mpr (he t ht))).mp (hU t ht)
    have hcoord : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F)
        (fun s => e.continuousLinearMapAt ℝ (γ s) (U s)) (Icc a b) t := by
      apply hc.2.congr_of_eventuallyEq
      · filter_upwards [hc.1.continuousWithinAt.preimage_mem_nhdsWithin
          (e.open_baseSet.mem_nhds (he t ht))] with s hs
        exact e.continuousLinearMapAt_apply_of_mem ℝ hs (U s)
      · exact e.continuousLinearMapAt_apply_of_mem ℝ (he t ht) (U t)
    rw [mdifferentiableWithinAt_iff_differentiableWithinAt] at hcoord
    have hd := cov.derivAlongWithin_coord e (he t ht) (hU t ht)
    rw [hUpar t ht, map_zero] at hd
    have hv : derivWithin (fun s => e.continuousLinearMapAt ℝ (γ s) (U s)) (Icc a b) t =
        A t (e.continuousLinearMapAt ℝ (γ t) (U t)) := by
      exact eq_neg_of_add_eq_zero_left hd.symm
    rw [← hv]
    exact hcoord.hasDerivWithinAt
  have hunique := DifferentialGeometry.Analysis.ODE.Flow.linear_ode_unique_on_Icc ht₀ hA
    (hode Z hZ hZpar) (hode W hW hWpar)
    (congrArg (e.continuousLinearMapAt ℝ (γ t₀)) hinit)
  intro t ht
  have h := congrArg (e.symmL ℝ (γ t)) (hunique ht)
  simpa only [e.symmL_continuousLinearMapAt (he t ht)] using h

private theorem parallel_endpoint_eq_iff_on_Icc
    (cov : CovariantDerivative I F V) (hcov : ∀ ⦃u : Set M⦄, IsOpen u →
      ContMDiffCovariantDerivativeOn F ∞ cov.toFun u)
    {γ : ℝ → M} {a b : ℝ} {Z W : ∀ t : ℝ, V (γ t)} (hab : a ≤ b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b))
    (hZ : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun t => (⟨γ t, Z t⟩ : TotalSpace F V)) (Icc a b))
    (hW : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun t => (⟨γ t, W t⟩ : TotalSpace F V)) (Icc a b))
    (hZpar : ∀ t ∈ Icc a b, cov.derivAlongWithin γ Z (Icc a b) t = 0)
    (hWpar : ∀ t ∈ Icc a b, cov.derivAlongWithin γ W (Icc a b) t = 0) :
    (Z b = W b) ↔ Z a = W a := by
  let cover : M → Set (Icc a b) := fun x =>
    (fun t : Icc a b => γ t) ⁻¹' (trivializationAt F V x).baseSet
  have hcoverOpen : ∀ x, IsOpen (cover x) := fun x =>
    (trivializationAt F V x).open_baseSet.preimage hγ.continuousOn.domRestrict
  have hcover : (univ : Set (Icc a b)) ⊆ ⋃ x, cover x := by
    intro t _
    exact mem_iUnion.mpr ⟨γ t, mem_baseSet_trivializationAt F V (γ t)⟩
  obtain ⟨τ, hτ₀, hmono, ⟨N, hN⟩, hτ⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc hab hcoverOpen hcover
  have hstep (n : ℕ) : (Z (τ (n + 1)) = W (τ (n + 1))) ↔ Z (τ n) = W (τ n) := by
    obtain ⟨x, hx⟩ := hτ n
    let e := trivializationAt F V x
    have hsub : Icc (τ n : ℝ) (τ (n + 1) : ℝ) ⊆ Icc a b := fun t ht =>
      ⟨(τ n).property.1.trans ht.1, ht.2.trans (τ (n + 1)).property.2⟩
    have he : ∀ t ∈ Icc (τ n : ℝ) (τ (n + 1) : ℝ), γ t ∈ e.baseSet := by
      intro t ht
      exact hx (show (⟨t, hsub ht⟩ : Icc a b) ∈ Icc (τ n) (τ (n + 1)) from ht)
    have hZsmall : ∀ t ∈ Icc (τ n : ℝ) (τ (n + 1) : ℝ),
        cov.derivAlongWithin γ Z (Icc (τ n : ℝ) (τ (n + 1) : ℝ)) t = 0 := fun t ht =>
      cov.derivAlongWithin_eq_zero_mono (hZ t (hsub ht)) hsub (hZpar t (hsub ht))
    have hWsmall : ∀ t ∈ Icc (τ n : ℝ) (τ (n + 1) : ℝ),
        cov.derivAlongWithin γ W (Icc (τ n : ℝ) (τ (n + 1) : ℝ)) t = 0 := fun t ht =>
      cov.derivAlongWithin_eq_zero_mono (hW t (hsub ht)) hsub (hWpar t (hsub ht))
    have hle : (τ n : ℝ) ≤ τ (n + 1) := hmono (Nat.le_succ n)
    constructor
    · intro hi
      exact cov.parallel_section_eq_in_trivialization_on_Icc hcov e (right_mem_Icc.mpr hle)
        (hγ.mono hsub) he (hZ.mono hsub) (hW.mono hsub) hZsmall hWsmall hi
        (τ n) (left_mem_Icc.mpr hle)
    · intro hi
      exact cov.parallel_section_eq_in_trivialization_on_Icc hcov e (left_mem_Icc.mpr hle)
        (hγ.mono hsub) he (hZ.mono hsub) (hW.mono hsub) hZsmall hWsmall hi
        (τ (n + 1)) (right_mem_Icc.mpr hle)
  have hall (n : ℕ) : (Z (τ n) = W (τ n)) ↔ Z (τ 0) = W (τ 0) := by
    induction n with
    | zero => rfl
    | succ n ih => exact (hstep n).trans ih
  have hb := congrArg (fun t : ℝ => Z t = W t) (hN N le_rfl)
  have ha := congrArg (fun t : ℝ => Z t = W t) hτ₀
  exact (Iff.of_eq hb).symm.trans ((hall N).trans (Iff.of_eq ha))

theorem parallel_section_eq_on_interval_of_local
    (cov : CovariantDerivative I F V) (hcov : ∀ ⦃u : Set M⦄, IsOpen u →
      ContMDiffCovariantDerivativeOn F ∞ cov.toFun u)
    {γ : ℝ → M} {J : Set ℝ} {t₀ : ℝ} {Z W : ∀ t : ℝ, V (γ t)}
    (hJ : J.OrdConnected) (ht₀ : t₀ ∈ J)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ J)
    (hZ : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun t => (⟨γ t, Z t⟩ : TotalSpace F V)) J)
    (hW : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun t => (⟨γ t, W t⟩ : TotalSpace F V)) J)
    (hZpar : ∀ t ∈ J, cov.derivAlongWithin γ Z J t = 0)
    (hWpar : ∀ t ∈ J, cov.derivAlongWithin γ W J t = 0)
    (hinit : Z t₀ = W t₀) : ∀ t ∈ J, Z t = W t := by
  have hpair {c d : ℝ} (hcd : c ≤ d) (hc : c ∈ J) (hd : d ∈ J) :
      (Z d = W d) ↔ Z c = W c := by
    have hsub : Icc c d ⊆ J := hJ.out' hc hd
    exact parallel_endpoint_eq_iff_on_Icc cov hcov hcd (hγ.mono hsub)
      (hZ.mono hsub) (hW.mono hsub)
      (fun t ht => cov.derivAlongWithin_eq_zero_mono (hZ t (hsub ht)) hsub (hZpar t (hsub ht)))
      (fun t ht => cov.derivAlongWithin_eq_zero_mono (hW t (hsub ht)) hsub (hWpar t (hsub ht)))
  intro t ht
  rcases le_total t t₀ with htt₀ | ht₀t
  · exact (hpair htt₀ ht ht₀).mp hinit
  · exact (hpair ht₀t ht₀ ht).mpr hinit

theorem parallel_section_eq_on_Icc_of_local
    (cov : CovariantDerivative I F V) (hcov : ∀ ⦃u : Set M⦄, IsOpen u →
      ContMDiffCovariantDerivativeOn F ∞ cov.toFun u)
    {γ : ℝ → M} {a b t₀ : ℝ} {Z W : ∀ t : ℝ, V (γ t)} (ht₀ : t₀ ∈ Icc a b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b))
    (hZ : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun t => (⟨γ t, Z t⟩ : TotalSpace F V)) (Icc a b))
    (hW : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun t => (⟨γ t, W t⟩ : TotalSpace F V)) (Icc a b))
    (hZpar : ∀ t ∈ Icc a b, cov.derivAlongWithin γ Z (Icc a b) t = 0)
    (hWpar : ∀ t ∈ Icc a b, cov.derivAlongWithin γ W (Icc a b) t = 0)
    (hinit : Z t₀ = W t₀) : ∀ t ∈ Icc a b, Z t = W t :=
  cov.parallel_section_eq_on_interval_of_local hcov ordConnected_Icc ht₀ hγ hZ hW hZpar hWpar hinit


end CovariantDerivative
