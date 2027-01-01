import Continuation.DiracNativeTransport.TransportLaws

/-! # Gluing original parallel spinor maps over parameter covers -/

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

/-- Original parallel families with identity initial maps glue over any parameter cover.
The glued maps agree with every local map on the specified convex time domain;
there is no assertion of uniqueness or agreement outside that time domain. -/
theorem exists_spinor_parallel_transport_iUnion {Q ι : Type*}
    (U : ι → Set Q) {γ : Q → ℝ → M} {J : Set ℝ} {a : ℝ}
    (hJ : Convex ℝ J) (ha : a ∈ J)
    (A : ι → ∀ (q : Q) (t : ℝ),
      s.spinorCore.Fiber (γ q a) →L[ℂ] s.spinorCore.Fiber (γ q t))
    (hinit : ∀ i, ∀ q ∈ U i,
      A i q a = ContinuousLinearMap.id ℂ (s.spinorCore.Fiber (γ q a)))
    (hfield : ∀ i, ∀ q ∈ U i, ∀ v : s.spinorCore.Fiber (γ q a),
      MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S))
        (fun t => (⟨γ q t, A i q t v⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) J)
    (hpar : ∀ i, ∀ q ∈ U i, ∀ v : s.spinorCore.Fiber (γ q a), ∀ t ∈ J,
      s.spinConnection.derivAlongWithin (γ q) (fun r => A i q r v) J t = 0) :
    ∃ T : ∀ (q : Q) (t : ℝ),
        s.spinorCore.Fiber (γ q a) →L[ℂ] s.spinorCore.Fiber (γ q t),
      (∀ i, ∀ q ∈ U i, ∀ t ∈ J, T q t = A i q t) ∧
      (∀ q ∈ ⋃ i, U i, T q a = ContinuousLinearMap.id ℂ (s.spinorCore.Fiber (γ q a))) ∧
      ∀ q ∈ ⋃ i, U i, ∀ v : s.spinorCore.Fiber (γ q a),
        MDifferentiableOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, S))
          (fun t => (⟨γ q t, T q t v⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) J ∧
        ∀ t ∈ J, s.spinConnection.derivAlongWithin (γ q) (fun r => T q r v) J t = 0 := by
  classical
  have hover (i j : ι) (q : Q) (hi : q ∈ U i) (hj : q ∈ U j) :
      ∀ t ∈ J, A i q t = A j q t :=
    s.spinor_parallel_maps_eq_of_initial hJ ha (hfield i q hi) (hfield j q hj)
      (hpar i q hi) (hpar j q hj) ((hinit i q hi).trans (hinit j q hj).symm)
  let idx (q : Q) (hq : q ∈ ⋃ i, U i) : ι := Classical.choose (mem_iUnion.mp hq)
  have hidx (q : Q) (hq : q ∈ ⋃ i, U i) : q ∈ U (idx q hq) :=
    Classical.choose_spec (mem_iUnion.mp hq)
  let T (q : Q) (t : ℝ) :
      s.spinorCore.Fiber (γ q a) →L[ℂ] s.spinorCore.Fiber (γ q t) :=
    if hq : q ∈ ⋃ i, U i then A (idx q hq) q t else 0
  have hlocal (i : ι) (q : Q) (hq : q ∈ U i) (t : ℝ) (ht : t ∈ J) :
      T q t = A i q t := by
    have hq' : q ∈ ⋃ i, U i := mem_iUnion.mpr ⟨i, hq⟩
    dsimp only [T]
    rw [dite_eq_left hq']
    exact hover (idx q hq') i q (hidx q hq') hq t ht
  refine ⟨T, hlocal, ?_, ?_⟩
  · intro q hq
    obtain ⟨i, hi⟩ := mem_iUnion.mp hq
    exact (hlocal i q hi a ha).trans (hinit i q hi)
  · intro q hq v
    obtain ⟨i, hi⟩ := mem_iUnion.mp hq
    refine ⟨?_, ?_⟩
    · apply (hfield i q hi v).congr
      intro t ht
      exact congrArg (fun B : s.spinorCore.Fiber (γ q a) →L[ℂ]
        s.spinorCore.Fiber (γ q t) =>
          (⟨γ q t, B v⟩ : Bundle.TotalSpace S s.spinorCore.Fiber)) (hlocal i q hi t ht)
    · intro t ht
      exact (s.spinConnection.derivAlongWithin_congr
        (γ := γ q) (Z := fun r => T q r v) (W := fun r => A i q r v)
        (fun r hr => congrArg
          (fun B : s.spinorCore.Fiber (γ q a) →L[ℂ] s.spinorCore.Fiber (γ q r) => B v)
          (hlocal i q hi r hr))
        (congrArg
          (fun B : s.spinorCore.Fiber (γ q a) →L[ℂ] s.spinorCore.Fiber (γ q t) => B v)
          (hlocal i q hi t ht))).trans (hpar i q hi v t ht)

end Smoothability.TangentSpinLift
