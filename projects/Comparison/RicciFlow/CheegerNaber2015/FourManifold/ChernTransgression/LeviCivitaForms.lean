/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Hodge.ExteriorDerivative
import RicciFlow.CheegerNaber2015.FourManifold.GaussBonnet.EulerForm
import DifferentialGeometry.Tensor.Exterior.Cotangent
import DifferentialGeometry.Bundle.Hom

/-! The connection one-form ⟨eᵢ,∇eⱼ⟩ of two actual smooth tangent fields, and
the exterior derivative of this form in the Levi-Civita connection. -/
noncomputable section
open Bundle
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.FourManifold.Chern
open DifferentialGeometry.DifferentialForm Geometry.Curvature Geometry.Connection
  Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable [BoundarylessManifold I M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

local notation "Sec" => Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯
local notation "d" => DifferentialForm.exteriorDerivative

/-- The Levi-Civita derivative along a smooth tangent field as a smooth tangent field. -/
def covariantAlong (g : SmoothRiemannianMetric I M) (X Y : Sec) : Sec :=
  ⟨covApply (LeviCivita g) X Y, contMDiffOn_univ.mp
    (covApply_contMDiffOn X.contMDiff (by simpa using Y.contMDiff))⟩

private theorem coe_covariantAlong (g : SmoothRiemannianMetric I M) (X Y : Sec) :
    ⇑(covariantAlong g X Y) = covApply (LeviCivita g) X Y := rfl

/-- The scalar connection one-form in two specified tangent fields. -/
def connectionOneForm (g : SmoothRiemannianMetric I M) (U V : Sec) : DifferentialForm I M 1 :=
  ofCotangent (fun x => (g.inner x (U x)).comp ((LeviCivita g) V x)) (by
    have hU := g.contMDiff.clm_bundle_apply U.contMDiff_toFun
    have hV := (inferInstance : CovariantDerivative.ContMDiffCovariantDerivative
      (LeviCivita g) ∞).contMDiff.contMDiff (σ := (V : ∀ x, TangentSpace I x))
        (by simpa using V.contMDiff.contMDiffOn)
    exact hU.clm_bundle_comp (contMDiffOn_univ.mp hV))

theorem connectionOneForm_apply (g : SmoothRiemannianMetric I M) (U V : Sec) (x : M)
    (w : Fin 1 → TangentSpace I x) :
    connectionOneForm g U V x w = g.inner x (U x) ((LeviCivita g) V x (w 0)) := rfl


private theorem exteriorDerivative_one (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 1)
    (X Y : Sec) (x : M) :
    d α x ![X x,Y x] =
      mvfderiv I (fun p => α p (fun _ => Y p)) x (X x) -
      mvfderiv I (fun p => α p (fun _ => X p)) x (Y x) -
      α x (fun _ => VectorField.mlieBracket I X Y x) := by
  let D := leviCivitaConnectionOfMetric g
  have hA (Z W : Sec) : D.alternating 1 α x (Z x) (fun _ => W x) =
      mvfderiv I (fun p => α p (fun _ => W p)) x (Z x) -
        α x (fun _ => D W x (Z x)) := by
    rw [CovariantDerivative.alternating_apply_of_mdifferentiableAt D 1
      (fun _ p => W p) α.mdifferentiableAt (fun _ => W.mdifferentiableAt)]
    rw [Fin.sum_univ_one]
    congr 2
    funext j
    fin_cases j
    simp
  have h0 : (0 : Fin 2).removeNth ![X x,Y x] = fun _ : Fin 1 => Y x := by
    funext a; fin_cases a; rfl
  have h1 : (1 : Fin 2).removeNth ![X x,Y x] = fun _ : Fin 1 => X x := by
    funext a; fin_cases a; rfl
  rw [exteriorDerivative_eq_uncurryFin_leviCivita g, ContinuousAlternatingMap.uncurryFin_apply,
    Fin.sum_univ_two, h0, h1]
  simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, one_smul, neg_one_smul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  change D.alternating 1 α x (X x) _ + -(D.alternating 1 α x (Y x) _) = _
  rw [hA,hA]
  have ht := D.torsion_apply X.mdifferentiableAt Y.mdifferentiableAt (x := x)
  have hz : D.torsion x (X x) (Y x) = 0 := by
    change (LeviCivita g).torsion x (X x) (Y x) = 0
    rw [LeviCivita_torsion_eq_zero]
    rfl
  have he := sub_eq_zero.mp (ht.symm.trans hz)
  let f := (ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := TangentSpace I x) (F := ℝ) (0 : Fin 1)).symm (α x)
  have hc := congrArg f he
  rw [map_sub] at hc
  change α x (fun _ => D Y x (X x)) - α x (fun _ => D X x (Y x)) =
    α x (fun _ => VectorField.mlieBracket I X Y x) at hc
  linarith

/-- Cartan's second structure equation before contracting the frame index. This
identity holds even for four arbitrary smooth fields. -/
theorem exteriorDerivative_connectionOneForm (g : SmoothRiemannianMetric I M)
    (U V X Y : Sec) (x : M) :
    d (connectionOneForm g U V) x ![X x,Y x] =
      g.inner x (U x) (riemannOp (LeviCivita g) x (X x) (Y x) (V x)) +
      g.inner x (covariantAlong g X U x) (covariantAlong g Y V x) -
      g.inner x (covariantAlong g Y U x) (covariantAlong g X V x) := by
  rw [exteriorDerivative_one g]
  simp only [connectionOneForm_apply]
  have h (S T : Sec) :
      mvfderiv I (fun p => g.inner p (U p) (covariantAlong g T V p)) x (S x) =
        g.inner x (covariantAlong g S U x) (covariantAlong g T V x) +
        g.inner x (U x) (covariantAlong g S (covariantAlong g T V) x) :=
    (LeviCivita_isMetricCompatible g).apply U.mdifferentiableAt
      (covariantAlong g T V).mdifferentiableAt (S x)
  change mvfderiv I (fun p => g.inner p (U p) (covariantAlong g Y V p)) x (X x) -
    mvfderiv I (fun p => g.inner p (U p) (covariantAlong g X V p)) x (Y x) - _ = _
  rw [h X Y,h Y X,riemannOp_apply_smooth _ X.contMDiff Y.contMDiff V.contMDiff]
  simp only [riemannSec, map_sub, coe_covariantAlong, covApply_apply]
  abel

end DifferentialGeometry.FourManifold.Chern
