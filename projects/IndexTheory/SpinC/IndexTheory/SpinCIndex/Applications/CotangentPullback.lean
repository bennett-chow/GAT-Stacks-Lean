import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Hom

noncomputable section
open Bundle Filter
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.CotangentPullback
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : M → N} {x : M} {α : ∀ y : N, TangentSpace J y →L[ℝ] V}

/-- Pullback along the actual derivative preserves smooth vector-valued covectors. -/
theorem contMDiffAt_cotangent_pullback
    (hf : ContMDiffAt I J ∞ f x)
    (hα : ContMDiffAt J (J.prod 𝓘(ℝ, F →L[ℝ] V)) ∞
      (fun y => (⟨y, α y⟩ : TotalSpace (F →L[ℝ] V)
        (fun y => TangentSpace J y →L[ℝ] Bundle.Trivial N V y))) (f x)) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] V)) ∞
      (fun y => (⟨y, (α (f y)).comp (mfderiv I J f y)⟩ :
        TotalSpace (E →L[ℝ] V)
          (fun y => TangentSpace I y →L[ℝ] Bundle.Trivial M V y))) x := by
  rw [contMDiffAt_hom_bundle] at hα ⊢
  refine ⟨contMDiffAt_id, ?_⟩
  have h := (hα.2.comp x hf).clm_comp (hf.mfderiv_const (m := ∞) (by simp))
  apply h.congr_of_eventuallyEq
  have hx := mem_baseSet_trivializationAt F (TangentSpace J) (f x)
  filter_upwards [hf.continuousAt
    ((trivializationAt F (TangentSpace J) (f x)).open_baseSet.mem_nhds hx)] with y hy
  ext v
  simp only [ContinuousLinearMap.inCoordinates,
    Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.continuousLinearMapAt_trivialization,
    ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_id', id_eq, inTangentCoordinates]
  congr 1
  exact ((trivializationAt F (TangentSpace J) (f x)).symmL_continuousLinearMapAt hy _).symm

/-- A fixed continuous linear map preserves smooth covector sections. -/
theorem contMDiffAt_cotangent_postcomp
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : V →L[ℝ] W)
    {β : ∀ y : M, TangentSpace I y →L[ℝ] V}
    (hβ : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] V)) ∞
      (fun y => (⟨y, β y⟩ : TotalSpace (E →L[ℝ] V)
        (fun y => TangentSpace I y →L[ℝ] Bundle.Trivial M V y))) x) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] W)) ∞
      (fun y => (⟨y, L.comp (β y)⟩ : TotalSpace (E →L[ℝ] W)
        (fun y => TangentSpace I y →L[ℝ] Bundle.Trivial M W y))) x := by
  rw [contMDiffAt_hom_bundle] at hβ ⊢
  refine ⟨contMDiffAt_id, ?_⟩
  have h := (contMDiffAt_const (c := L)).clm_comp hβ.2
  convert h using 1
  ext y v
  simp only [ContinuousLinearMap.inCoordinates,
    Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.continuousLinearMapAt_trivialization,
    ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_id', id_eq]

end IndexTheory.SpinCIndex.CotangentPullback
