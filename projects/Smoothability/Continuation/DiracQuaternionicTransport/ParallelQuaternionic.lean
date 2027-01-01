import Continuation.DiracQuaternionicTransport.AlongQuaternionic
import Continuation.DiracAlongCurve.SpinorUniqueness

/-! Quaternionic preservation by the same original parallel fields. -/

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

/-- A quaternionic relation between two original parallel fields propagates
from any one time to the entire convex domain. -/
theorem spinor_parallel_quaternionic_of_initial {γ : ℝ → M}
    {Z W : ∀ t : ℝ, s.spinorCore.Fiber (γ t)} {J : Set ℝ}
    (hJ : Convex ℝ J)
    (hZ : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S))
      (fun r => (⟨γ r, Z r⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) J)
    (hW : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S))
      (fun r => (⟨γ r, W r⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) J)
    (hZp : ∀ t ∈ J, s.spinConnection.derivAlongWithin γ Z J t = 0)
    (hWp : ∀ t ∈ J, s.spinConnection.derivAlongWithin γ W J t = 0)
    {a : ℝ} (ha : a ∈ J) (hinitial : W a = s.spinorQuaternionicFiber (γ a) (Z a)) :
    ∀ t ∈ J, W t = s.spinorQuaternionicFiber (γ t) (Z t) := by
  have hJZ : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S))
      (fun r => (⟨γ r, s.spinorQuaternionicFiber (γ r) (Z r)⟩ :
        Bundle.TotalSpace S s.spinorCore.Fiber)) J :=
    fun t ht => s.mdifferentiableWithinAt_spinor_quaternionic_along (hZ t ht)
  have hJp (t : ℝ) (ht : t ∈ J) :
      s.spinConnection.derivAlongWithin γ (fun r => s.spinorQuaternionicFiber (γ r) (Z r))
        J t = 0 := by
    rw [s.spinConnection_derivAlongWithin_quaternionic (hZ t ht), hZp t ht, map_zero]
  exact s.spinor_parallel_eq_of_initial hJ hW hJZ hWp hJp ha hinitial

/-- Any family of original parallel fields whose initial map intertwines quaternionic
symmetry continues to intertwine it throughout the convex time domain. -/
theorem spinor_parallel_family_quaternionic {x : M} {γ : ℝ → M}
    (T : ∀ t : ℝ, s.spinorCore.Fiber x → s.spinorCore.Fiber (γ t))
    {J : Set ℝ} (hJ : Convex ℝ J)
    (hT : ∀ u, MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S))
      (fun r => (⟨γ r, T r u⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) J)
    (hTp : ∀ u, ∀ t ∈ J, s.spinConnection.derivAlongWithin γ (fun r => T r u) J t = 0)
    {a : ℝ} (ha : a ∈ J)
    (hinitial : ∀ u, T a (s.spinorQuaternionicFiber x u) =
      s.spinorQuaternionicFiber (γ a) (T a u)) :
    ∀ t ∈ J, ∀ u, T t (s.spinorQuaternionicFiber x u) =
      s.spinorQuaternionicFiber (γ t) (T t u) := by
  intro t ht u
  exact s.spinor_parallel_quaternionic_of_initial hJ (hT u)
    (hT (s.spinorQuaternionicFiber x u)) (hTp u)
    (hTp (s.spinorQuaternionicFiber x u)) ha (hinitial u) t ht

end Smoothability.TangentSpinLift
