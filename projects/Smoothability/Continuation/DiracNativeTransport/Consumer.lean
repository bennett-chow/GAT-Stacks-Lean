import Continuation.DiracNativeTransport.All

/-! Actual local producers agree on overlaps, preserve both chiral sectors and have
both inverse laws on the closed interval. Constant curves give the original identity. -/

noncomputable section
open Bundle Set Function
open scoped Manifold ContDiff

namespace Smoothability.TangentSpinLift
local notation "S" => Fin 4 → ℂ

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  (s : TangentSpinLift I M)

private local instance spinorAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
private local instance spinorRealSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
private local instance spinorBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
private local instance spinorRealVector :
    VectorBundle ℝ S s.spinorCore.Fiber := s.spinorSmoothAtlas_realVectorBundle
private local instance spinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

example {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {U : Set P} (hU : IsOpen U) {γ : P → ℝ → M} (a b : M)
    (hγ : ContMDiffOn 𝓘(ℝ, P × ℝ) I ∞ (uncurry γ) (U ×ˢ Ioo (-1 : ℝ) 2))
    (ha : MapsTo (uncurry γ) (U ×ˢ Ioo (-1 : ℝ) 2) (s.smoothFrameLiftCover.cover a))
    (hb : MapsTo (uncurry γ) (U ×ˢ Ioo (-1 : ℝ) 2) (s.smoothFrameLiftCover.cover b)) :
    ∃ T R : ∀ (p : P) (t : ℝ),
        s.spinorCore.Fiber (γ p 0) →L[ℂ] s.spinorCore.Fiber (γ p t),
      (∀ p ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, T p t = R p t) ∧
      ∀ p ∈ U, ∀ t ∈ Icc (0 : ℝ) 1,
        (∀ v, (T p t).inverse (T p t v) = v) ∧
        (∀ w, T p t ((T p t).inverse w) = w) ∧
        (∀ v, T p t (s.chiralSpinorInclusion 1
            (s.positiveSpinorProjection ⟨γ p 0, v⟩)).2 =
          (s.chiralSpinorInclusion 1 (s.positiveSpinorProjection ⟨γ p t, T p t v⟩)).2) ∧
        ∀ v, T p t (s.chiralSpinorInclusion (-1)
            (s.negativeSpinorProjection ⟨γ p 0, v⟩)).2 =
          (s.chiralSpinorInclusion (-1) (s.negativeSpinorProjection ⟨γ p t, T p t v⟩)).2 := by
  have ht₀ : (0 : ℝ) ∈ Ioo (-1 : ℝ) 2 := by norm_num
  obtain ⟨T, hTi, hTinv, hTs, hTp, -, -⟩ :=
    s.exists_contMDiffOn_spinor_chart_transport a hU ht₀ hγ ha
  obtain ⟨R, hRi, -, hRs, hRp, -, -⟩ :=
    s.exists_contMDiffOn_spinor_chart_transport b hU ht₀ hγ hb
  have hTd (p : P) (hp : p ∈ U) (v : s.spinorCore.Fiber (γ p 0)) :
      MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S))
        (fun t => (⟨γ p t, T p t v⟩ : Bundle.TotalSpace S s.spinorCore.Fiber))
        (Ioo (-1 : ℝ) 2) :=
    fun t ht => (hTs p hp v t ht).mdifferentiableWithinAt (by simp)
  have hRd (p : P) (hp : p ∈ U) (v : s.spinorCore.Fiber (γ p 0)) :
      MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S))
        (fun t => (⟨γ p t, R p t v⟩ : Bundle.TotalSpace S s.spinorCore.Fiber))
        (Ioo (-1 : ℝ) 2) :=
    fun t ht => (hRs p hp v t ht).mdifferentiableWithinAt (by simp)
  have hsub : Icc (0 : ℝ) 1 ⊆ Ioo (-1 : ℝ) 2 := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  refine ⟨T, R, ?_, ?_⟩
  · intro p hp t ht
    exact s.spinor_parallel_maps_eq_of_initial (convex_Ioo (-1 : ℝ) 2) ht₀
      (hTd p hp) (hRd p hp) (hTp p hp) (hRp p hp)
      ((hTi p hp).trans (hRi p hp).symm) t (hsub ht)
  · intro p hp t ht
    have hinv := hTinv p hp t (hsub ht)
    exact ⟨hinv.inverse_apply_self, hinv.self_apply_inverse,
      s.spinor_parallel_transport_positiveProjection (convex_Ioo (-1 : ℝ) 2)
        ht₀ (hTd p hp) (hTp p hp) (hTi p hp) t (hsub ht),
      s.spinor_parallel_transport_negativeProjection (convex_Ioo (-1 : ℝ) 2)
        ht₀ (hTd p hp) (hTp p hp) (hTi p hp) t (hsub ht)⟩

-- The actual producer, rather than a supplied identity map, gives identity transport.
example (x : M) : ∃ T : ℝ → ℝ → s.spinorCore.Fiber x →L[ℂ] s.spinorCore.Fiber x,
    ∀ p : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, T p t = ContinuousLinearMap.id ℂ (s.spinorCore.Fiber x) := by
  have ht₀ : (0 : ℝ) ∈ Ioo (-1 : ℝ) 2 := by norm_num
  obtain ⟨T, hTi, -, hTs, hTp, -, -⟩ :=
    s.exists_contMDiffOn_spinor_chart_transport (P := ℝ) (γ := fun _ _ => x)
      x isOpen_univ ht₀ contMDiffOn_const
      (fun _ _ => s.smoothFrameLiftCover.mem_cover x)
  refine ⟨T, ?_⟩
  intro p t ht
  ext v
  have hti : t ∈ Ioo (-1 : ℝ) 2 := by constructor <;> linarith [ht.1, ht.2]
  have h := s.spinor_parallel_const_curve_eq (convex_Ioo (-1 : ℝ) 2) ht₀
    (fun r hr => (hTs p (mem_univ p) v r hr).mdifferentiableWithinAt (by simp))
    (hTp p (mem_univ p) v) t hti
  rw [hTi p (mem_univ p)] at h
  exact h

end Smoothability.TangentSpinLift
