import IndexTheory.Bundle.PullbackNormed
import DifferentialGeometry.Tensor.RSTensor.Defs
import DifferentialGeometry.Tensor.Multilinear.BundleCurry
import DifferentialGeometry.Tensor.Multilinear.BundleComp
import DifferentialGeometry.Tensor.Multilinear.Bundle.Section

/-! # Contraction and slotwise composition of tensors along a smooth map -/

open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology

noncomputable section

namespace DifferentialGeometry.MultilinearSection

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N] {k : ℕ}

omit [IsManifold IM ∞ M] in
private theorem contMDiff_multilinearAlong
    (f : ContMDiffMap IM IN M N ∞)
    (η : (x : M) → ContinuousMultilinearMap ℝ (fun _ : Fin k => TangentSpace IN (f x)) ℝ)
    (hη : ContMDiff IM (IN.prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : Fin k => EN) ℝ)) ∞
      (fun x => TotalSpace.mk' (ContinuousMultilinearMap ℝ (fun _ : Fin k => EN) ℝ)
        (E := Bundle.continuousMultilinearMap ℝ k EN (TangentSpace IN)) (f x) (η x))) :
    ContMDiff IM (IM.prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : Fin k => EN) ℝ)) ∞
      (fun x => TotalSpace.mk' (ContinuousMultilinearMap ℝ (fun _ : Fin k => EN) ℝ)
        (E := Bundle.continuousMultilinearMap ℝ k EN
          (f *ᵖ (TangentSpace IN : N → Type _))) x (η x)) := by
  intro x
  apply (contMDiffAt_section
    (F := ContinuousMultilinearMap ℝ (fun _ : Fin k => EN) ℝ)
    (E := Bundle.continuousMultilinearMap ℝ k EN
      (f *ᵖ (TangentSpace IN : N → Type _))) x).mpr
  have h := (contMDiffAt_totalSpace.mp (hη x)).2
  convert h using 1
  funext y
  apply ContinuousMultilinearMap.ext
  intro v
  change η y (fun i =>
    ((trivializationAt EN (TangentSpace IN) (f x)).pullback f).symmL ℝ y (v i)) =
    η y (fun i => (trivializationAt EN (TangentSpace IN) (f x)).symmL ℝ (f y) (v i))
  congr 1
  funext i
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

/-- Insert a section along a smooth map, then compose the remaining slots
with independently chosen smooth bundle maps. -/
def contractionAlongLinearMaps
    (f : ContMDiffMap IM IN M N ∞)
    (X : ContMDiffSection IM EN ∞ (f *ᵖ (TangentSpace IN : N → Type _)))
    (A : Fin k → ContMDiffSection IM (EM →L[ℝ] EN) ∞
      (fun x => TangentSpace IM x →L[ℝ] (f *ᵖ (TangentSpace IN : N → Type _)) x))
    (T : MultilinearSection ℝ EN IN (TangentSpace IN : N → Type _) ∞ (k + 1)) :
    MultilinearSection ℝ EM IM (TangentSpace IM : M → Type _) ∞ k :=
  ⟨fun x => ((T (f x)).curryLeft (X x)).compContinuousLinearMap (fun i => A i x), by
    have hT := contMDiff_multilinearAlong f (fun x => T (f x)) (T.contMDiff.comp f.contMDiff)
    have hc := (hT.multilinear_bundle_curry_left
      (V := f *ᵖ (TangentSpace IN : N → Type _))).clm_bundle_apply
        (E₁ := f *ᵖ (TangentSpace IN : N → Type _))
        (E₂ := Bundle.continuousMultilinearMap ℝ k EN
          (f *ᵖ (TangentSpace IN : N → Type _))) X.contMDiff
    exact hc.multilinear_bundle_comp (V₁ := TangentSpace IM)
      (V₂ := f *ᵖ (TangentSpace IN : N → Type _)) (fun i => (A i).contMDiff)⟩

@[simp]
theorem contractionAlongLinearMaps_apply
    (f : ContMDiffMap IM IN M N ∞)
    (X : ContMDiffSection IM EN ∞ (f *ᵖ (TangentSpace IN : N → Type _)))
    (A : Fin k → ContMDiffSection IM (EM →L[ℝ] EN) ∞
      (fun x => TangentSpace IM x →L[ℝ] (f *ᵖ (TangentSpace IN : N → Type _)) x))
    (T : MultilinearSection ℝ EN IN (TangentSpace IN : N → Type _) ∞ (k + 1))
    (x : M) (v : Fin k → TangentSpace IM x) :
    contractionAlongLinearMaps f X A T x v = T (f x) (Fin.cons (X x) (fun i => A i x (v i))) := rfl

end DifferentialGeometry.MultilinearSection
