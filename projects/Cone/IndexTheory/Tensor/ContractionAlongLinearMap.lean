import IndexTheory.Bundle.PullbackNormed
import DifferentialGeometry.Tensor.RSTensor.Defs
import DifferentialGeometry.Tensor.Alternating.BundleCompSmooth
import DifferentialGeometry.Tensor.Exterior.Defs

/-! # Smooth contraction followed by a bundle map along a base map -/

open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology
noncomputable section

namespace DifferentialGeometry.DifferentialForm

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N] {k : ℕ}

omit [IsManifold IM ∞ M] in
private theorem contMDiff_alternatingAlong
    (f : ContMDiffMap IM IN M N ∞)
    (η : (x : M) → TangentSpace IN (f x) [⋀^Fin k]→L[ℝ] ℝ)
    (hη : ContMDiff IM (IN.prod 𝓘(ℝ, EN [⋀^Fin k]→L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (EN [⋀^Fin k]→L[ℝ] ℝ)
        (E := Bundle.continuousAlternatingMap ℝ (Fin k) EN (TangentSpace IN)
          ℝ (Bundle.Trivial N ℝ)) (f x) (η x))) :
    ContMDiff IM (IM.prod 𝓘(ℝ, EN [⋀^Fin k]→L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (EN [⋀^Fin k]→L[ℝ] ℝ)
        (E := Bundle.continuousAlternatingMap ℝ (Fin k) EN
          (f *ᵖ (TangentSpace IN : N → Type _)) ℝ (Bundle.Trivial M ℝ)) x (η x)) := by
  intro x
  apply (contMDiffAt_section (F := EN [⋀^Fin k]→L[ℝ] ℝ)
    (E := Bundle.continuousAlternatingMap ℝ (Fin k) EN
      (f *ᵖ (TangentSpace IN : N → Type _)) ℝ (Bundle.Trivial M ℝ)) x).mpr
  have h := (contMDiffAt_totalSpace.mp (hη x)).2
  convert h using 1
  funext y
  rw [FiberBundle.trivializationAt_continuousAlternatingMap_apply,
    FiberBundle.trivializationAt_continuousAlternatingMap_apply]
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [ContinuousAlternatingMap.inCoordinates,
    ContinuousLinearMap.compContinuousAlternatingMap_coe,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,
    Function.comp_apply]
  change (Bundle.Trivial.trivialization M ℝ).continuousLinearMapAt ℝ y _ =
    (Bundle.Trivial.trivialization N ℝ).continuousLinearMapAt ℝ (f y) _
  rw [Bundle.Trivial.continuousLinearMapAt_trivialization,
    Bundle.Trivial.continuousLinearMapAt_trivialization]
  apply congrArg (η y)
  funext i
  change ((trivializationAt EN (TangentSpace IN) (f x)).pullback f).symmL ℝ y (v i) =
    (trivializationAt EN (TangentSpace IN) (f x)).symmL ℝ (f y) (v i)
  by_cases hy : f y ∈ (trivializationAt EN (TangentSpace IN) (f x)).baseSet
  · rw [Trivialization.symmL_apply (R := ℝ)
      ((trivializationAt EN (TangentSpace IN) (f x)).pullback f) hy,
      Trivialization.symmL_apply (R := ℝ) (trivializationAt EN (TangentSpace IN) (f x)) hy]
    rw [Trivialization.symm_apply
      ((trivializationAt EN (TangentSpace IN) (f x)).pullback f) hy]
    rfl
  · rw [Trivialization.symmL_apply_of_notMem (R := ℝ)
      ((trivializationAt EN (TangentSpace IN) (f x)).pullback f) hy,
      Trivialization.symmL_apply_of_notMem (R := ℝ)
        (trivializationAt EN (TangentSpace IN) (f x)) hy]
    rfl


/-- Insert a smooth section along `f`, then apply a smooth tangent-to-pullback
bundle map to the remaining arguments. The result is a smooth scalar form. -/
def contractionAlongLinearMap
    (f : ContMDiffMap IM IN M N ∞)
    (X : ContMDiffSection IM EN ∞ (f *ᵖ (TangentSpace IN : N → Type _)))
    (A : ContMDiffSection IM (EM →L[ℝ] EN) ∞
      (fun x => TangentSpace IM x →L[ℝ] (f *ᵖ (TangentSpace IN : N → Type _)) x))
    (α : DifferentialForm IN N (k + 1)) : DifferentialForm IM M k :=
  ⟨fun x => ((α (f x)).curryLeft (X x)).compContinuousLinearMap (A x), by
    let : FiberBundle EN (f *ᵖ (TangentSpace IN : N → Type _)) :=
      FiberBundle.pullback (F := EN) (E := TangentSpace IN) f
    let : VectorBundle ℝ EN (f *ᵖ (TangentSpace IN : N → Type _)) :=
      VectorBundle.pullback (𝕜 := ℝ) (F := EN) (E := TangentSpace IN) f
    let : ContMDiffVectorBundle ∞ EN (f *ᵖ (TangentSpace IN : N → Type _)) IM :=
      ContMDiffVectorBundle.pullback EN (TangentSpace IN) IM f
    have hα := contMDiff_alternatingAlong f (fun x => α (f x)) (α.contMDiff.comp f.contMDiff)
    have hc : ContMDiff IM (IM.prod 𝓘(ℝ, EN [⋀^Fin k]→L[ℝ] ℝ)) ∞
        (fun x => TotalSpace.mk' (EN [⋀^Fin k]→L[ℝ] ℝ)
          (E := Bundle.continuousAlternatingMap ℝ (Fin k) EN
            (f *ᵖ (TangentSpace IN : N → Type _)) ℝ (Bundle.Trivial M ℝ))
          x ((α (f x)).curryLeft (X x))) := by
      apply contMDiffOn_univ.mp
      exact (ContinuousAlternatingMap.contMDiffOn_curryLeft (I := IM)
          (F := EN) (V := f *ᵖ (TangentSpace IN : N → Type _))
          (fiberBundle := FiberBundle.pullback (F := EN) (E := TangentSpace IN) f)
          (vectorBundle := VectorBundle.pullback (𝕜 := ℝ) (F := EN) (E := TangentSpace IN) f)
          (smoothVectorBundle := ContMDiffVectorBundle.pullback EN (TangentSpace IN) IM f)
          (fun x => α (f x)) hα.contMDiffOn).clm_bundle_apply
            (E₁ := f *ᵖ (TangentSpace IN : N → Type _))
            (E₂ := Bundle.continuousAlternatingMap ℝ (Fin k) EN
              (f *ᵖ (TangentSpace IN : N → Type _)) ℝ (Bundle.Trivial M ℝ))
            X.contMDiff.contMDiffOn
    exact hc.alternating_bundle_comp
      (V₁ := TangentSpace IM) (V₂ := f *ᵖ (TangentSpace IN : N → Type _)) A.contMDiff⟩

@[simp]
theorem contractionAlongLinearMap_apply
    (f : ContMDiffMap IM IN M N ∞)
    (X : ContMDiffSection IM EN ∞ (f *ᵖ (TangentSpace IN : N → Type _)))
    (A : ContMDiffSection IM (EM →L[ℝ] EN) ∞
      (fun x => TangentSpace IM x →L[ℝ] (f *ᵖ (TangentSpace IN : N → Type _)) x))
    (α : DifferentialForm IN N (k + 1)) (x : M) (v : Fin k → TangentSpace IM x) :
    contractionAlongLinearMap f X A α x v = α (f x) (Matrix.vecCons (X x) (fun i => A x (v i))) := rfl

end DifferentialGeometry.DifferentialForm
