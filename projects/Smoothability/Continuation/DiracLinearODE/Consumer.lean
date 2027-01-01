import Continuation.DiracLinearODE.All

/-! An unbounded parameter family with a nonzero value at a retained closed endpoint. -/

noncomputable section
open Set Function
open scoped ContDiff

example : ∃ Z : ℝ → ℝ → ℝ,
    ContDiffOn ℝ ∞ (uncurry Z) (univ ×ˢ Ioo (-1 : ℝ) 2) ∧
    (∀ p, Z p 0 = 1) ∧
    (∀ p, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (Z p) ((p * t) * Z p t) t) ∧
    ∀ p, Z p 1 ≠ 0 := by
  let A : ℝ → ℝ → ℝ →L[ℝ] ℝ :=
    fun p t => (p * t) • ContinuousLinearMap.id ℝ ℝ
  have hA : ContDiffOn ℝ ∞ (uncurry A) (univ ×ˢ Ioo (-1 : ℝ) 2) :=
    ((contDiff_fst.mul contDiff_snd).smul contDiff_const).contDiffOn
  obtain ⟨Z, hZsmooth, hZ₀, hZ⟩ := ODE.exists_contDiffOn_linearODE_solution
    isOpen_univ (by norm_num : (0 : ℝ) ∈ Ioo (-1 : ℝ) 2) hA
    (contDiffOn_const (c := (1 : ℝ)))
  refine ⟨Z, hZsmooth, fun p => hZ₀ p (mem_univ p), ?_, ?_⟩
  · intro p t ht
    have ht' : t ∈ Ioo (-1 : ℝ) 2 := by constructor <;> linarith [ht.1, ht.2]
    simpa only [A, smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul] using hZ p (mem_univ p) t ht'
  · intro p hp
    have hAc : ContinuousOn (A p) (Ioo (-1 : ℝ) 2) :=
      ContinuousOn.uncurry_left (a := p) (mem_univ p) hA.continuousOn
    have hzero (t : ℝ) (_ht : t ∈ Ioo (-1 : ℝ) 2) :
        HasDerivAt (fun _ : ℝ => (0 : ℝ)) (A p t 0) t := by
      simpa only [map_zero] using hasDerivAt_const t (0 : ℝ)
    have heq := ODE.linearODE_unique_on_Ioo
      (by norm_num : (1 : ℝ) ∈ Ioo (-1 : ℝ) 2) hAc
      (hZ p (mem_univ p)) hzero hp
      (by norm_num : (0 : ℝ) ∈ Ioo (-1 : ℝ) 2)
    rw [hZ₀ p (mem_univ p)] at heq
    exact one_ne_zero heq

/-- The original four-component complex model retains both actual inverse laws. -/
example {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {U : Set P} (hU : IsOpen U)
    {A : P → ℝ → (Fin 4 → ℂ) →L[ℝ] (Fin 4 → ℂ)}
    (hA : ContDiffOn ℝ ∞ (uncurry A) (U ×ˢ Ioo (-1 : ℝ) 2)) :
    ∃ Φ : P → ℝ → (Fin 4 → ℂ) →L[ℝ] (Fin 4 → ℂ),
      ContDiffOn ℝ ∞ (fun q : P × ℝ => (Φ q.1 q.2).inverse) (U ×ˢ Ioo (-1 : ℝ) 2) ∧
      (∀ p ∈ U, Φ p 0 = ContinuousLinearMap.id ℝ (Fin 4 → ℂ)) ∧
      ∀ p ∈ U, ∀ v : Fin 4 → ℂ,
        (Φ p 1).inverse (Φ p 1 v) = v ∧ Φ p 1 ((Φ p 1).inverse v) = v := by
  obtain ⟨Φ, _, hinit, _, hinv, hsmooth⟩ := ODE.exists_contDiffOn_linearODE_fundamental hU
    (by norm_num : (0 : ℝ) ∈ Ioo (-1 : ℝ) 2) hA
  refine ⟨Φ, hsmooth, hinit, ?_⟩
  intro p hp v
  have h := hinv p hp 1 (by norm_num)
  exact ⟨h.inverse_apply_self v, h.self_apply_inverse v⟩
