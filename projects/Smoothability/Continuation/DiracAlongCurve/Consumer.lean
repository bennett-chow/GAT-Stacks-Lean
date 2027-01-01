import Continuation.DiracAlongCurve.All

/-! Independent consumers on actual closed time intervals and original fibers. -/

noncomputable section
open Bundle Set TauCeti TauCeti.Manifold
open scoped Manifold ContDiff

namespace Smoothability.TangentSpinLift
local notation "S" => Fin 4 → ℂ

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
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

-- A nonzero parallel spinor cannot become zero, including at the other endpoint.
example {γ : ℝ → M} {Z : ∀ t : ℝ, s.spinorCore.Fiber (γ t)} {a b : ℝ}
    (hab : a ≤ b)
    (hZ : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S))
      (fun r => (⟨γ r, Z r⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) (Icc a b))
    (hZp : ∀ t ∈ Icc a b, s.spinConnection.derivAlongWithin γ Z (Icc a b) t = 0)
    (ha : Z a ≠ 0) : Z b ≠ 0 := by
  have h := s.spinorHermitianFiber_eq_of_parallel (convex_Icc a b) hZ hZ hZp hZp
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  intro hb
  have hp := s.spinorHermitianFiber_pos (γ a) (Z a) ha
  rw [h, hb] at hp
  simp only [map_zero, Complex.zero_re, lt_self_iff_false] at hp

-- Complex scalar multiplication stays in the original parallel solution space.
example {γ : ℝ → M} {Z : ∀ t : ℝ, s.spinorCore.Fiber (γ t)} {J : Set ℝ}
    (hZ : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S))
      (fun r => (⟨γ r, Z r⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) J)
    (hZp : ∀ t ∈ J, s.spinConnection.derivAlongWithin γ Z J t = 0) (z : ℂ) :
    MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S))
        (fun r => (⟨γ r, z • Z r⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) J ∧
      ∀ t ∈ J, s.spinConnection.derivAlongWithin γ (fun r => z • Z r) J t = 0 := by
  refine ⟨fun t ht => s.mdifferentiableWithinAt_spinor_complex_smul_along z (hZ t ht), ?_⟩
  intro t ht
  rw [s.spinConnection_derivAlongWithin_complex_smul z (hZ t ht), hZp t ht, smul_zero]

end Smoothability.TangentSpinLift
