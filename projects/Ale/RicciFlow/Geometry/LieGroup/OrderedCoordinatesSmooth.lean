/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.OrderedCoordinates

/-! # Smooth parameter dependence of integration in ordered coordinates

Smooth variation of the input tangent Lie map gives joint smoothness of the
constructed group map in the parameter and the group argument. The proof uses
the explicit finite product and the actual joint smoothness of the global
one-parameter curve, rather than a choice of an unspecified integrating map.
-/

noncomputable section
open Function Manifold
open scoped Manifold ContDiff
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G] [I.Boundaryless]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ P K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M]
  {ι : Type*}

/-- Ordered exponentials are smooth when both velocity and time parameters
vary smoothly on an arbitrary parameter manifold. -/
theorem contMDiff_orderedExponential_family (v : M → ι → E) (t : M → ι → ℝ)
    (l : List ι) (hv : ∀ i, ContMDiff J 𝓘(ℝ, E) ∞ (fun x => v x i))
    (ht : ∀ i, ContMDiff J 𝓘(ℝ, ℝ) ∞ (fun x => t x i)) :
    ContMDiff J I ∞ (fun x => orderedExponential (I := I) (G := G) (v x) l (t x)) := by
  induction l with
  | nil => exact contMDiff_const
  | cons i l ih =>
    exact (contMDiff_oneParameterCurve_joint.comp ((hv i).prodMk (ht i))).mul ih

namespace OrderedExponentialCoordinates
variable [Fintype ι]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G']
  [LieGroup I' ∞ G'] [T2Space G'] [I'.Boundaryless]
private local instance : LieGroup I (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)
private local instance : LieGroup I' (minSmoothness ℝ 3) G' :=
  LieGroup.of_le (n := ∞) (by simp)

/-- A smoothly varying family of tangent Lie maps integrates to a jointly
smooth family of actual group homomorphisms. -/
theorem contMDiff_integrateHom_family
    (c : OrderedExponentialCoordinates (I := I) (G := G) ι)
    (F : M → GroupLieAlgebra I G →ₗ⁅ℝ⁆ GroupLieAlgebra I' G')
    (hF : ∀ v : GroupLieAlgebra I G,
      ContMDiff J 𝓘(ℝ, E') ∞ (fun x => (show E' from F x v))) :
    ContMDiff (J.prod I) I' ∞ (fun p : M × G => c.integrateHom (F p.1) p.2) := by
  change ContMDiff (J.prod I) I' ∞ (fun p : M × G =>
    orderedExponential (I := I') (fun i => F p.1 (c.vectors i)) c.order
      (c.diffeomorph.symm p.2))
  apply contMDiff_orderedExponential_family
  · intro i
    exact (hF (c.vectors i)).comp contMDiff_fst
  · intro i
    exact ((contDiff_apply ℝ ℝ i).contMDiff.comp c.diffeomorph.symm.contMDiff).comp
      contMDiff_snd

end OrderedExponentialCoordinates
end LieGroup
