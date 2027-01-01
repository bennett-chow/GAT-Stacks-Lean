import Continuation.DiracAlongCurve.SpinorNaturality
import Continuation.DiracAlongCurve.SpinorUniqueness
import Smoothability.Topology.TangentSmoothSpinorMaps

/-! # Chiral compatibility of original parallel fields

The actual positive and negative projections followed by their actual inclusions
preserve parallel fields. Native uniqueness propagates the initial comparison.
-/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff

namespace Smoothability.TangentSpinLift
open PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ
local notation "E(" r ")" => Module.End.eigenspace (Matrix.toLin' chirality) r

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

/-- An initial positive-projection comparison of actual parallel fields propagates
through the whole convex time domain, including its endpoints. -/
theorem spinor_parallel_positiveProjection_eq_of_initial {γ : ℝ → M}
    {Z W : ∀ t : ℝ, s.spinorCore.Fiber (γ t)} {J : Set ℝ}
    (hJ : Convex ℝ J)
    (hZ : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S))
      (fun t => (⟨γ t, Z t⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) J)
    (hW : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S))
      (fun t => (⟨γ t, W t⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) J)
    (hZp : ∀ t ∈ J, s.spinConnection.derivAlongWithin γ Z J t = 0)
    (hWp : ∀ t ∈ J, s.spinConnection.derivAlongWithin γ W J t = 0)
    {a : ℝ} (ha : a ∈ J)
    (hi : W a = (s.chiralSpinorInclusion 1 (s.positiveSpinorProjection ⟨γ a, Z a⟩)).2) :
    ∀ t ∈ J, W t =
      (s.chiralSpinorInclusion 1 (s.positiveSpinorProjection ⟨γ t, Z t⟩)).2 := by
  let _ : FiberBundle E(1) (s.chiralSpinorCore 1).Fiber := s.chiralSpinorSmoothAtlas 1
  let P : ∀ t : ℝ, s.spinorCore.Fiber (γ t) := fun t =>
    (s.chiralSpinorInclusion 1 (s.positiveSpinorProjection ⟨γ t, Z t⟩)).2
  have hP : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S))
      (fun t => (⟨γ t, P t⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) J := by
    intro t ht
    have hmap := (s.contMDiff_positiveSpinorInclusion.comp
      s.contMDiff_positiveSpinorProjection).mdifferentiable (by simp)
    exact (hmap ⟨γ t, Z t⟩).comp_mdifferentiableWithinAt t (hZ t ht)
  have hPp : ∀ t ∈ J, s.spinConnection.derivAlongWithin γ P J t = 0 := by
    intro t ht
    rw [s.spinConnection_derivAlongWithin_positiveProjection (hZ t ht), hZp t ht]
    change (positiveChiralProjection (0 : S) : S) = 0
    simp only [map_zero, Submodule.coe_zero]
  exact s.spinor_parallel_eq_of_initial hJ hW hP hWp hPp ha hi

/-- The corresponding comparison for the original negative projection propagates
on the same convex domain, with no change of connection or spinor carrier. -/
theorem spinor_parallel_negativeProjection_eq_of_initial {γ : ℝ → M}
    {Z W : ∀ t : ℝ, s.spinorCore.Fiber (γ t)} {J : Set ℝ}
    (hJ : Convex ℝ J)
    (hZ : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S))
      (fun t => (⟨γ t, Z t⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) J)
    (hW : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S))
      (fun t => (⟨γ t, W t⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) J)
    (hZp : ∀ t ∈ J, s.spinConnection.derivAlongWithin γ Z J t = 0)
    (hWp : ∀ t ∈ J, s.spinConnection.derivAlongWithin γ W J t = 0)
    {a : ℝ} (ha : a ∈ J)
    (hi : W a =
      (s.chiralSpinorInclusion (-1) (s.negativeSpinorProjection ⟨γ a, Z a⟩)).2) :
    ∀ t ∈ J, W t =
      (s.chiralSpinorInclusion (-1) (s.negativeSpinorProjection ⟨γ t, Z t⟩)).2 := by
  let _ : FiberBundle E(-1) (s.chiralSpinorCore (-1)).Fiber := s.chiralSpinorSmoothAtlas (-1)
  let P : ∀ t : ℝ, s.spinorCore.Fiber (γ t) := fun t =>
    (s.chiralSpinorInclusion (-1) (s.negativeSpinorProjection ⟨γ t, Z t⟩)).2
  have hP : MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S))
      (fun t => (⟨γ t, P t⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) J := by
    intro t ht
    have hmap := (s.contMDiff_negativeSpinorInclusion.comp
      s.contMDiff_negativeSpinorProjection).mdifferentiable (by simp)
    exact (hmap ⟨γ t, Z t⟩).comp_mdifferentiableWithinAt t (hZ t ht)
  have hPp : ∀ t ∈ J, s.spinConnection.derivAlongWithin γ P J t = 0 := by
    intro t ht
    rw [s.spinConnection_derivAlongWithin_negativeProjection (hZ t ht), hZp t ht]
    change (negativeChiralProjection (0 : S) : S) = 0
    simp only [map_zero, Submodule.coe_zero]
  exact s.spinor_parallel_eq_of_initial hJ hW hP hWp hPp ha hi

end Smoothability.TangentSpinLift
