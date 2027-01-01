/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.RawTensorRegularity
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.HeatResidual
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.RegularizedHeat

/-! # Actual ordered differential heat inequality on closed time faces

The smooth tensor is constructed from the supplied caloric coordinates.
The right side is the explicit ordered Hessian-pair sum, obtained from the
actual covariant heat equation. Neither smoothness of a separate tensor nor
a residual estimate is a caller hypothesis. Estimating this pair sum by the
coordinate Hessian energies is a separate algebraic step.
-/
set_option autoImplicit false
noncomputable section
open Bundle Set Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]

/-- The original ordered pair sum of the covariant Hessian rows. -/
def orderedDifferentialPairSum (g : ℝ → SmoothRiemannianMetric I M)
    {l : ℕ} (f : Fin l → ℝ → M → ℝ) (t : ℝ) (x : M) :
    (TangentSpace I x) [⋀^Fin l]→L[ℝ] ℝ :=
  let df : (z : M) → Fin l → Tensor0SSpace 1 I z :=
    fun z i => differential1FormFun (I := I) (f i t) z
  let nablaDf : Fin l → TangentSpace I x → Tensor0SSpace 1 I x :=
    fun i v => ((LeviCivita (g t)).multilinear 1) (fun z => df z i) x v
  ∑ m : Fin (Module.finrank ℝ E),
    ∑ p ∈ (Finset.univ : Finset (Fin l × Fin l)).filter (fun p => p.1 < p.2),
      orderedCotangentForm x l (Function.update
        (Function.update (df x) p.1 (nablaDf p.1 (smoothOrthoFrame (g t) x m x)))
          p.2 (nablaDf p.2 (smoothOrthoFrame (g t) x m x)))

/-- A genuine heat inequality for the factorial-normalized positive length
of the actual differential wedge, on both original closed time faces. -/
theorem regularized_orderedDifferentialTensor_heat_le_pairSum
    (g : ℝ → SmoothRiemannianMetric I M) {l : ℕ}
    (f : Fin l → ℝ → M → ℝ) (c d : ℝ) (hcd : c < d)
    (hg : RicciFlow.Geometry.Flow.IsRicciFlowOn g (Icc c d))
    (hf : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (f i)) (Icc c d ×ˢ (univ : Set M)))
    (hheat : ∀ i s, s ∈ Icc c d → ∀ z : M,
      HasDerivWithinAt (fun r => f i r z)
        (laplacian (LeviCivita (g s)) (g s) (f i s) z) (Icc c d) s)
    (x : M) (t : ℝ) (ht : t ∈ Icc c d) {η : ℝ} (hη : 0 < η) :
    derivWithin (fun r => Real.sqrt
        (normSq0S (g r) x l (orderedDifferentialTensor f r x) /
          (l.factorial : ℝ) + η)) (Icc c d) t -
      laplacian (LeviCivita (g t)) (g t)
        (fun z => Real.sqrt (normSq0S (g t) z l (orderedDifferentialTensor f t z) /
          (l.factorial : ℝ) + η)) x ≤
      Real.sqrt (normSq0S (g t) x l
        ((-2 : ℝ) • (tensor0SSpaceFiberContinuousLinearEquiv (I := I) l x).symm
          (orderedDifferentialPairSum g f t x).toContinuousMultilinearMap) /
        (l.factorial : ℝ)) := by
  have hA := contMDiffOn_orderedDifferentialTensor isOpen_univ f hf
  have hK := regularized_tensor_norm_heat_le_residual g l
    (orderedDifferentialTensor f) c d hcd hg hA x t ht hη
  have hR := covariantTimeDerivWithin_ordered_prefix_sub_roughLap g f (le_refl l)
    c d hcd hf hheat x t ht
  have hres :
      (@Sub.sub (Tensor0SSpace l I x) inferInstance
        (covariantTimeDerivWithin g (fun r => orderedDifferentialTensor f r x) (Icc c d) t)
        (rawBundleConnLap (g t) ((LeviCivita (g t)).multilinear l)
          (orderedDifferentialTensor f t) x)) =
        (-2 : ℝ) • (tensor0SSpaceFiberContinuousLinearEquiv (I := I) l x).symm
          (orderedDifferentialPairSum g f t x).toContinuousMultilinearMap := by
    have hh := hR.2
    simp only [Fin.castLE_refl] at hh
    dsimp only [orderedDifferentialTensor, orderedDifferentialPairSum, orderedCotangentForm]
    convert! (postTransparency := .all) hh using 1
  rwa [hres] at hK

end RicciFlow.Geometry.Operator
