import Continuation.DiracIntrinsicTransport.GenericReparameterization
import Continuation.DiracAlongCurve.SpinorUniqueness

/-! # Uniqueness for reparameterized original parallel spinors -/

noncomputable section
open Bundle Set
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

/-- A parallel original spinor field agrees with a reparameterized parallel field
when their initial values agree. The parameter map may reverse time or be constant;
neither time set needs a unique differential. -/
theorem spinor_parallel_eq_reparameterized_of_initial
    {γ : ℝ → M} {α : ℝ → ℝ} {J K : Set ℝ} {a : ℝ}
    {Z : ∀ t : ℝ, s.spinorCore.Fiber (γ t)}
    {W : ∀ t : ℝ, s.spinorCore.Fiber ((γ ∘ α) t)}
    (hK : Convex ℝ K) (ha : a ∈ K)
    (hZ : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S))
      (fun t => (⟨γ t, Z t⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) J)
    (hα : DifferentiableOn ℝ α K) (hMaps : MapsTo α K J)
    (hW : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S))
      (fun t => (⟨(γ ∘ α) t, W t⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) K)
    (hZp : ∀ t ∈ J, s.spinConnection.derivAlongWithin γ Z J t = 0)
    (hWp : ∀ t ∈ K, s.spinConnection.derivAlongWithin (γ ∘ α) W K t = 0)
    (hi : W a = Z (α a)) : ∀ t ∈ K, W t = Z (α t) := by
  have hcomp : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S))
      (fun t => (⟨(γ ∘ α) t, Z (α t)⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) K := by
    intro t ht
    exact (hZ (α t) (hMaps ht)).comp t
      (mdifferentiableWithinAt_iff_differentiableWithinAt.mpr (hα t ht)) hMaps
  have hpar (t : ℝ) (ht : t ∈ K) :
      s.spinConnection.derivAlongWithin (γ ∘ α) (fun r => Z (α r)) K t = 0 := by
    rw [s.spinConnection.derivAlongWithin_comp (hZ (α t) (hMaps ht)) (hα t ht) hMaps,
      hZp (α t) (hMaps ht), smul_zero]
  exact s.spinor_parallel_eq_of_initial hK hW hcomp hWp hpar ha hi

end Smoothability.TangentSpinLift
