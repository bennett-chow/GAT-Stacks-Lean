import Continuation.DiracAlongCurve.SpinorHermitian

/-! # Uniqueness of original parallel spinor fields

Conservation of the actual positive Hermitian form gives uniqueness in the original
fibers without a chosen norm identification or an ambient extension of the fields.
-/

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

/-- Parallel fields for the original spinor connection that agree at one time agree
throughout the convex time domain, including both endpoints of a closed interval. -/
theorem spinor_parallel_eq_of_initial {γ : ℝ → M}
    {Z W : ∀ t : ℝ, s.spinorCore.Fiber (γ t)} {J : Set ℝ}
    (hJ : Convex ℝ J)
    (hZ : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S))
      (fun r => (⟨γ r, Z r⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) J)
    (hW : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S))
      (fun r => (⟨γ r, W r⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) J)
    (hZp : ∀ t ∈ J, s.spinConnection.derivAlongWithin γ Z J t = 0)
    (hWp : ∀ t ∈ J, s.spinConnection.derivAlongWithin γ W J t = 0)
    {a : ℝ} (ha : a ∈ J) (hinitial : Z a = W a) :
    ∀ t ∈ J, Z t = W t := by
  intro t ht
  have hZZ := s.spinorHermitianFiber_eq_of_parallel hJ hZ hZ hZp hZp ht ha
  have hZW := s.spinorHermitianFiber_eq_of_parallel hJ hZ hW hZp hWp ht ha
  have hWZ := s.spinorHermitianFiber_eq_of_parallel hJ hW hZ hWp hZp ht ha
  have hWW := s.spinorHermitianFiber_eq_of_parallel hJ hW hW hWp hWp ht ha
  have hzero : s.spinorHermitianFiber (γ t) (Z t - W t) (Z t - W t) = 0 := by
    simp only [map_sub, LinearMap.sub_apply]
    rw [hZZ, hZW, hWZ, hWW, hinitial]
    ring
  have heq : Z t - W t = 0 := by
    by_contra hne
    have hp := s.spinorHermitianFiber_pos (γ t) (Z t - W t) hne
    rw [hzero, Complex.zero_re] at hp
    exact (lt_irrefl 0) hp
  exact sub_eq_zero.mp heq

end Smoothability.TangentSpinLift
