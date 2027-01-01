import Continuation.DiracNativeTransport.ParallelChirality
import Continuation.DiracNativeTransport.ConstantCurve

/-! # Uniqueness and chiral laws for actual parallel transport maps

These laws concern maps between the original fibers. The hypotheses specify the
original parallel equation and initial value, so native uniqueness determines all
values on the convex time domain.
-/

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

/-- Actual parallel maps with the same initial operator agree throughout a convex
time domain. No chosen charts or field existence are assumed in the conclusion. -/
theorem spinor_parallel_maps_eq_of_initial {γ : ℝ → M} {a : ℝ} {J : Set ℝ}
    {T R : ∀ t : ℝ, s.spinorCore.Fiber (γ a) →L[ℂ] s.spinorCore.Fiber (γ t)}
    (hJ : Convex ℝ J) (ha : a ∈ J)
    (hT : ∀ v, MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S))
      (fun t => (⟨γ t, T t v⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) J)
    (hR : ∀ v, MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S))
      (fun t => (⟨γ t, R t v⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) J)
    (hTp : ∀ v, ∀ t ∈ J,
      s.spinConnection.derivAlongWithin γ (fun r => T r v) J t = 0)
    (hRp : ∀ v, ∀ t ∈ J,
      s.spinConnection.derivAlongWithin γ (fun r => R r v) J t = 0)
    (hi : T a = R a) : ∀ t ∈ J, T t = R t := by
  intro t ht
  ext v
  exact s.spinor_parallel_eq_of_initial hJ (hT v) (hR v) (hTp v) (hRp v) ha
    (congrArg (fun A => A v) hi) t ht

variable {γ : ℝ → M} {a : ℝ} {J : Set ℝ}
  {T : ∀ t : ℝ, s.spinorCore.Fiber (γ a) →L[ℂ] s.spinorCore.Fiber (γ t)}

/-- Original parallel transport commutes with the actual positive projection and
inclusion, as a fiber-to-fiber equality on the whole convex time domain. -/
theorem spinor_parallel_transport_positiveProjection
    (hJ : Convex ℝ J) (ha : a ∈ J)
    (hT : ∀ v, MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S))
      (fun t => (⟨γ t, T t v⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) J)
    (hTp : ∀ v, ∀ t ∈ J,
      s.spinConnection.derivAlongWithin γ (fun r => T r v) J t = 0)
    (hi : T a = ContinuousLinearMap.id ℂ (s.spinorCore.Fiber (γ a))) :
    ∀ t ∈ J, ∀ v : s.spinorCore.Fiber (γ a),
      T t (s.chiralSpinorInclusion 1 (s.positiveSpinorProjection ⟨γ a, v⟩)).2 =
        (s.chiralSpinorInclusion 1 (s.positiveSpinorProjection ⟨γ t, T t v⟩)).2 := by
  intro t ht v
  apply s.spinor_parallel_positiveProjection_eq_of_initial hJ (hT v)
    (hT _) (hTp v) (hTp _) ha _ t ht
  rw [hi]
  rfl

/-- The original negative projection and inclusion satisfy the corresponding
transport identity for the same map and time domain. -/
theorem spinor_parallel_transport_negativeProjection
    (hJ : Convex ℝ J) (ha : a ∈ J)
    (hT : ∀ v, MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S))
      (fun t => (⟨γ t, T t v⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) J)
    (hTp : ∀ v, ∀ t ∈ J,
      s.spinConnection.derivAlongWithin γ (fun r => T r v) J t = 0)
    (hi : T a = ContinuousLinearMap.id ℂ (s.spinorCore.Fiber (γ a))) :
    ∀ t ∈ J, ∀ v : s.spinorCore.Fiber (γ a),
      T t (s.chiralSpinorInclusion (-1) (s.negativeSpinorProjection ⟨γ a, v⟩)).2 =
        (s.chiralSpinorInclusion (-1) (s.negativeSpinorProjection ⟨γ t, T t v⟩)).2 := by
  intro t ht v
  apply s.spinor_parallel_negativeProjection_eq_of_initial hJ (hT v)
    (hT _) (hTp v) (hTp _) ha _ t ht
  rw [hi]
  rfl

/-- A parallel original spinor field along a constant curve is constant on its
convex time domain, including any retained endpoints. -/
theorem spinor_parallel_const_curve_eq {x : M} {Z : ℝ → s.spinorCore.Fiber x}
    (hJ : Convex ℝ J) (ha : a ∈ J)
    (hZ : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S))
      (fun t => (⟨x, Z t⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) J)
    (hZp : ∀ t ∈ J,
      s.spinConnection.derivAlongWithin (fun _ : ℝ => x) Z J t = 0) :
    ∀ t ∈ J, Z t = Z a := by
  exact s.spinor_parallel_eq_of_initial hJ hZ (fun _ _ => mdifferentiableWithinAt_const)
    hZp (fun t _ => s.spinConnection.derivAlongWithin_const x (Z a) J t) ha rfl

end Smoothability.TangentSpinLift
