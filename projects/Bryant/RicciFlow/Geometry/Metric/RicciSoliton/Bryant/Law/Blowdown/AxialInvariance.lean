/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/


import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.TranslationBlocks
import DifferentialGeometry.Analysis.Calculus.Derivative.Curve

/-! # A cylinder tensor parallel along the axis is invariant under translations

We evaluate the tensor on two product vector fields parallel along the axis.
The directional covariant derivative then equals the ordinary derivative of the
component along every copy of the real line in the cylinder.
-/

noncomputable section
open Set Bundle Manifold
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.VectorField DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
namespace BryantLaw
private local instance : Fact (Module.finrank ℝ LinkAmbient = 3 + 1) := ⟨by simp [LinkAmbient]⟩
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "I₃" => 𝓡 3
local notation "P" => ModelWithCorners.prod (𝓡 3) 𝓘(ℝ)
local notation "Cyl" => RoundLink × ℝ
local notation "PField" => Tensor0SField (I := P) (M := RoundLink × ℝ) (n := ∞)
local notation "LVec" => ContMDiffSection I₃ E₃ ∞ (TangentSpace I₃ : RoundLink → Type _)
local notation "PVec" => ContMDiffSection P (E₃ × ℝ) ∞ (TangentSpace P : Cyl → Type _)

private def horField (V : LVec) : PVec := productVectorField V
  (0 : ContMDiffSection 𝓘(ℝ) ℝ ∞ (TangentSpace 𝓘(ℝ) : ℝ → Type _))
private def axisField : PVec := ⟨cylinderAxis, contMDiff_cylinderAxis⟩

private theorem mixed_parallel (g : SmoothRiemannianMetric I₃ RoundLink) (V : LVec)
    (a : ℝ) (y : Cyl) : LeviCivita (cylinderMetric g) (horField V + a • axisField : PVec) y
      (cylinderAxis y) = 0 := by
  let G := cylinderMetric g
  have hh : LeviCivita G (horField V) y (cylinderAxis y) = 0 := by
    change leviCivitaConnectionOfMetric (cylinderMetric g) (horField V) y (cylinderAxis y) = 0
    unfold cylinderMetric horField
    rw [leviCivita_productVectorField_apply]
    change (LeviCivita g V y.1 0, LeviCivita _ (0 : ∀ z : ℝ, TangentSpace 𝓘(ℝ) z) y.2 1) = 0
    rw [map_zero, CovariantDerivative.zero]
    rfl
  have hz : LeviCivita G axisField y (cylinderAxis y) = 0 := leviCivita_cylinderAxis g y _
  change LeviCivita G ((⇑(horField V)) + (⇑(a • axisField : PVec))) y (cylinderAxis y) = 0
  rw [(LeviCivita G).isCovariantDerivativeOnUniv.add ((horField V).contMDiff.mdifferentiable
    (by simp) y) ((a • axisField : PVec).contMDiff.mdifferentiable (by simp) y)]
  have ha := (LeviCivita G).isCovariantDerivativeOnUniv.smul_const a
    (axisField.contMDiff.mdifferentiable (by simp) y)
  change (_ + LeviCivita G (a • ⇑axisField) y) (cylinderAxis y) = 0
  rw [ha]
  change (LeviCivita G (horField V) y (cylinderAxis y)) +
    a • (LeviCivita G axisField y (cylinderAxis y)) = 0
  rw [hh, hz, smul_zero, add_zero]

/-- Vanishing axial covariant derivative of the limit tensor gives precisely
the translation invariance needed by the shrinking-cylinder estimate. -/
theorem axiallyInvariant_of_cov_axis_zero (g : SmoothRiemannianMetric I₃ RoundLink) (A : PField 2)
    (h : ∀ y v, covStep (cylinderMetric g) 2 A y (Fin.cons (cylinderAxis y) v) = 0) :
    AxiallyInvariant A := by
  intro x z v
  choose X hX using fun i => ContMDiffSection.exists_eq_at (I := I₃) (F := E₃)
    (V := (TangentSpace I₃ : RoundLink → Type _)) (n := (⊤ : ℕ∞)) x (v i).1
  let V (i : Fin 2) : PVec := horField (X i) + (v i).2 • axisField
  let f (y : Cyl) := A y (fun i => V i y)
  have hf : ContMDiff P 𝓘(ℝ) ∞ f := tensor0SField_eval_smooth_slots_contMDiffAt A V
  have hdf (r : ℝ) : HasDerivAt (fun s => f (x, s)) 0 r := by
    let y : Cyl := (x, r)
    have hcov (i) : LeviCivita (cylinderMetric g) (V i) y (cylinderAxis y) = 0 :=
      mixed_parallel g (X i) (v i).2 y
    have hs := covStep_eval_smooth_slots (cylinderMetric g) 2 A axisField V y
    have hsum (i) : A y (Function.update (fun j => V j y) i
        (leviCivitaConnectionOfMetric (cylinderMetric g) (V i) y (axisField y))) = 0 := by
      apply (A y).map_coord_zero i
      rw [Function.update_self]
      exact hcov i
    have hval : mvfderiv (I := P) f y (cylinderAxis y) = 0 := by
      rw [show covStep (cylinderMetric g) 2 A y (Fin.cons (axisField y) (fun i => V i y)) = 0 from
        h y _, show (∑ i, A y _) = 0 from Finset.sum_eq_zero (fun i _ => hsum i), sub_zero] at hs
      exact hs.symm
    have hi : HasMFDerivAt 𝓘(ℝ) P (fun s : ℝ => (x, s)) r
        ((0 : ℝ →L[ℝ] TangentSpace I₃ x).prod (ContinuousLinearMap.id ℝ ℝ)) :=
      (hasMFDerivAt_const _ _).prodMk (hasMFDerivAt_id ..)
    have h₁ := DifferentialGeometry.Analysis.Calculus.hasDerivAt_comp_mfderiv_along P f
      (fun s : ℝ => (x, s)) r (hf.mdifferentiable (by simp) y) hi.mdifferentiableAt
    apply h₁.congr_deriv
    rw [hi.mfderiv]
    exact hval
  have hconst := is_const_of_deriv_eq_zero (fun r => (hdf r).differentiableAt)
    (fun r => (hdf r).deriv) z 0
  have hslots (s : ℝ) (i) : V i (x, s) = ((v i).1, (v i).2) := by
    change ((X i x, (0 : ℝ)) + (v i).2 • (0, 1)) = ((v i).1, (v i).2)
    rw [hX]
    apply Prod.ext
    · change (v i).1 + (v i).2 • 0 = (v i).1
      rw [smul_zero, add_zero]
    · change (0 : ℝ) + (v i).2 * 1 = (v i).2
      ring
  convert hconst using 1
  · apply congrArg (A (x, z))
    funext i
    exact (hslots z i).symm
  · apply congrArg (A (x, 0))
    funext i
    exact (hslots 0 i).symm

end BryantLaw
