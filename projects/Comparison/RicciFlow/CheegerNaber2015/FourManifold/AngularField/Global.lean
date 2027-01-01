/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.AngularField.Restriction
import RicciFlow.CheegerNaber2015.FourManifold.AngularField.AdaptedNeighborhood

/-! A globally smooth vector field for Chern's transgression, obtained directly
from a prescribed smooth unit field on a possibly nonorientable four-manifold. -/
noncomputable section
open Bundle TopologicalSpace
open scoped Manifold ContDiff
namespace DifferentialGeometry.FourManifold.Chern
open DifferentialGeometry.Geometry.Connection Geometry.Curvature Geometry.Operator
  Integral.DivergenceTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
local notation "Sec" => Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- Local transgression fields agree on overlaps. The global smooth vector has
divergence equal to minus the Euler density for every metric and smooth unit
field on a four-manifold. No manifold or normal-bundle orientation is required. -/
theorem exists_angularSection (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 4)
    (N : Sec) (hN : ∀ x, g.inner x (N x) (N x) = 1) :
    ∃ Z : Sec, (∀ x, IsAngularVectorAt g N x (Z x)) ∧
      ∀ x, divergenceG g Z x = -eulerCurvatureDensity g x := by
  classical
  choose U hU F hF using exists_adapted_frame_neighborhood g hdim N hN
  let W (p : M) := (F p).fluxOfForm (F p).boundaryForm
  have hl (p : M) (y : U p) : IsAngularVectorAt g N (y : M) (W p y) := by
    apply (isAngularVectorAt_restrictOpen_iff g (U p) N y _).mp
    rw [← hF p]
    exact (F p).isAngularVectorAt hdim y
  let z (x : M) : TangentSpace I x := W x ⟨x,hU x⟩
  have hz (p : M) (y : U p) : z (y : M) = W p y :=
    (hl (y : M) ⟨y,hU y⟩).unique hdim (hl p y)
  have hs : ContMDiff I I.tangent ∞ (fun y => (⟨y,z y⟩ : TangentBundle I M)) := by
    intro x
    let q : U x := ⟨x,hU x⟩
    apply (contMDiffAt_subtype_iff (x := q)).mp
    have hinc := (contMDiff_subtype_val (I := I) (U := U x) (n := ∞)).contMDiff_tangentMap
      (m := ∞) (by simp)
    apply (hinc.comp (W x).contMDiff).contMDiffAt.congr_of_eventuallyEq
    filter_upwards with p
    change (⟨(p : M),z (p : M)⟩ : TangentBundle I M) =
      ⟨(p : M),mfderiv I I (Subtype.val : U x → M) p (W x p)⟩
    rw [mfderiv_subtype_val_apply,hz]
  let Z : Sec := ⟨z,hs⟩
  refine ⟨Z,fun x => hl x ⟨x,hU x⟩,fun x => ?_⟩
  let q : U x := ⟨x,hU x⟩
  have he : restrictOpenTangentSection (U x) Z = W x := by
    apply ContMDiffSection.ext; intro p
    rw [restrictOpenTangentSection_apply]
    exact hz x p
  calc
    divergenceG g Z x = divergenceG (g.restrictOpen (U x)) (restrictOpenTangentSection (U x) Z) q :=
      (divergence_restrictOpen g (U x) Z q).symm
    _ = -eulerCurvatureDensity (g.restrictOpen (U x)) q := by
      rw [he]; exact (F x).divergence_angularFlux hdim q
    _ = -eulerCurvatureDensity g x :=
      congrArg Neg.neg (eulerCurvatureDensity_restrictOpen g hdim _ q)

end DifferentialGeometry.FourManifold.Chern
