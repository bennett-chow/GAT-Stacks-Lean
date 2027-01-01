import DifferentialGeometry.Geometry.Connection.TensorNabla.Alternating
import DifferentialGeometry.Geometry.Connection.TensorNabla.Curvature.Tensor0S

/-! # Curvature on alternating forms

The induced connection on alternating forms is the restriction of the
covariant tensor connection, including its curvature. For the Levi–Civita
connection this gives the negative tangent-curvature action in every slot.
-/

noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff BigOperators
open DifferentialGeometry.Geometry.Curvature

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- Forgetting alternation intertwines the curvatures of the induced connections. -/
theorem riemannSec_alternating_toMultilinear
    (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
    (k : ℕ) (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (a : Cₛ^∞⟮I; F [⋀^Fin k]→L[ℝ] ℝ,
      Bundle.continuousAlternatingMap ℝ (Fin k) F V ℝ (Bundle.Trivial M ℝ)⟯)
    (x : M) :
    (riemannSec (cov.alternating k) (fun y => X y) (fun y => Y y)
      (fun y => a y) x).toContinuousMultilinearMap =
    riemannSec (cov.multilinear k) (fun y => X y) (fun y => Y y)
      (fun y => (a y).toContinuousMultilinearMap) x := by
  let D := cov.alternating k
  have ha : ContMDiff I (I.prod 𝓘(ℝ, F [⋀^Fin k]→L[ℝ] ℝ))
      ((∞ : WithTop ℕ∞) + 1)
      (fun y => (⟨y, a y⟩ : TotalSpace (F [⋀^Fin k]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin k) F V ℝ (Bundle.Trivial M ℝ)))) := by
    simpa only [ENat.coe_top_add_one] using a.contMDiff
  have hX := covApply_mdifferentiableAt (cov := D) X.contMDiff ha (x := x)
  have hY := covApply_mdifferentiableAt (cov := D) Y.contMDiff ha (x := x)
  have hDX : (fun y => (covApply D (fun z => X z) (fun z => a z) y).toContinuousMultilinearMap) =
      covApply (cov.multilinear k) (fun y => X y)
        (fun y => (a y).toContinuousMultilinearMap) := by
    funext y
    exact alternating_toMultilinear cov k a.mdifferentiableAt (X y)
  have hDY : (fun y => (covApply D (fun z => Y z) (fun z => a z) y).toContinuousMultilinearMap) =
      covApply (cov.multilinear k) (fun y => Y y)
        (fun y => (a y).toContinuousMultilinearMap) := by
    funext y
    exact alternating_toMultilinear cov k a.mdifferentiableAt (Y y)
  change ((D (covApply D (fun y => Y y) (fun y => a y)) x (X x) -
      D (covApply D (fun y => X y) (fun y => a y)) x (Y x)) -
      D (fun y => a y) x (VectorField.mlieBracket I (fun y => X y) (fun y => Y y) x)).toContinuousMultilinearMap = _
  change (D (covApply D (fun y => Y y) (fun y => a y)) x (X x)).toContinuousMultilinearMap -
      (D (covApply D (fun y => X y) (fun y => a y)) x (Y x)).toContinuousMultilinearMap -
      (D (fun y => a y) x (VectorField.mlieBracket I (fun y => X y) (fun y => Y y) x)).toContinuousMultilinearMap = _
  rw [alternating_toMultilinear cov k hY, alternating_toMultilinear cov k hX,
    alternating_toMultilinear cov k a.mdifferentiableAt, hDY, hDX]
  rfl

end CovariantDerivative

namespace DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor0SNabla

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

private local instance (k : ℕ) : FiniteDimensional ℝ (E [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

private theorem riemannSec_alternating_apply
    (g : SmoothRiemannianMetric I M) (k : ℕ)
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (a : Cₛ^∞⟮I; E [⋀^Fin k]→L[ℝ] ℝ,
      fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ⟯)
    (x : M) (u : Fin k → TangentSpace I x) :
    riemannSec ((LeviCivita (I := I) g).alternating k)
      (fun y => X y) (fun y => Y y) (fun y => a y) x u =
      - ∑ j, a x (Function.update u j
        (riemannOp (LeviCivita (I := I) g) x (X x) (Y x) (u j))) := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hc := CovariantDerivative.riemannSec_alternating_toMultilinear
    (LeviCivita (I := I) g) k X Y a x
  have ht := riemannSec_tensor0SCov_apply_eval g k X Y
    (fun y => (a y).toContinuousMultilinearMap)
    a.contMDiff.alternating_bundle_toMultilinear x u
  rw [tensor0SCovariantDerivative_eq_multilinear] at ht
  change (riemannSec ((LeviCivita (I := I) g).alternating k)
      (fun y => X y) (fun y => Y y) (fun y => a y) x).toContinuousMultilinearMap u = _
  rw [hc]
  change _ = - ∑ j, (a x).toContinuousMultilinearMap (Function.update u j _)
  change (riemannSec ((LeviCivita (I := I) g).multilinear k)
    (fun y => X y) (fun y => Y y) (fun y => (a y).toContinuousMultilinearMap) x) u =
      - ∑ j, (a x).toContinuousMultilinearMap
        (Function.update u j (baseSlotCurv g X Y x (u j))) at ht
  have hs (v : TangentSpace I x) : baseSlotCurv g X Y x v =
      riemannOp (LeviCivita (I := I) g) x (X x) (Y x) v := by
    unfold baseSlotCurv
    rw [riemannSec_eq_riemannOp_smooth (cov := LeviCivita (I := I) g)
      X.contMDiff Y.contMDiff (smoothExtensionTangent_contMDiff (I := I) x v),
      smoothExtensionTangent_eq]
  simpa only [hs] using ht

/-- Curvature of the induced connection on covariant alternating forms acts
by the negative tangent curvature in each slot, in every degree. -/
theorem riemannOp_alternating_apply
    (g : SmoothRiemannianMetric I M) (k : ℕ) (x : M)
    (X Y : TangentSpace I x)
    (a : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)
    (u : Fin k → TangentSpace I x) :
    riemannOp ((LeviCivita (I := I) g).alternating k) x X Y a u =
      - ∑ j, a (Function.update u j
        (riemannOp (LeviCivita (I := I) g) x X Y (u j))) := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let _ : FiniteDimensional ℝ (E [⋀^Fin k]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
      (Module.finBasis ℝ E)).finiteDimensional_of_finite
  obtain ⟨A, hA⟩ := ContMDiffSection.exists_eq_at (I := I)
    (F := E [⋀^Fin k]→L[ℝ] ℝ)
    (V := fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ)
    (n := (⊤ : ℕ∞)) x a
  obtain ⟨U, hU⟩ := ContMDiffSection.exists_eq_at (I := I)
    (F := E) (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) x X
  obtain ⟨W, hW⟩ := ContMDiffSection.exists_eq_at (I := I)
    (F := E) (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) x Y
  have h := riemannSec_alternating_apply g k U W A x u
  rw [riemannSec_eq_riemannOp_smooth (cov := (LeviCivita (I := I) g).alternating k)
    U.contMDiff W.contMDiff A.contMDiff, hU, hW, hA] at h
  exact h

/-- In degree two the induced curvature is the negative action in both slots;
there is no factorial normalization. -/
theorem riemannOp_alternating_two_apply
    (g : SmoothRiemannianMetric I M) (x : M)
    (X Y U W : TangentSpace I x)
    (a : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    riemannOp ((LeviCivita (I := I) g).alternating 2) x X Y a ![U, W] =
      - a ![riemannOp (LeviCivita (I := I) g) x X Y U, W] -
        a ![U, riemannOp (LeviCivita (I := I) g) x X Y W] := by
  rw [riemannOp_alternating_apply, Fin.sum_univ_two]
  change -(a (Function.update ![U, W] 0 (riemannOp (LeviCivita (I := I) g) x X Y U)) +
    a (Function.update ![U, W] 1 (riemannOp (LeviCivita (I := I) g) x X Y W))) = _
  have h0 : Function.update ![U, W] 0 (riemannOp (LeviCivita (I := I) g) x X Y U) =
      ![riemannOp (LeviCivita (I := I) g) x X Y U, W] := by
    funext i
    fin_cases i <;> simp
  have h1 : Function.update ![U, W] 1 (riemannOp (LeviCivita (I := I) g) x X Y W) =
      ![U, riemannOp (LeviCivita (I := I) g) x X Y W] := by
    funext i
    fin_cases i <;> simp
  rw [h0, h1]
  ring

end DifferentialGeometry.Geometry.Connection
