/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/


import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.ComponentHeat
import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.CrossTensorPullback

/-! # Canonical restrictions of a smooth tensor to the zero slice of the cylinder

Each block is constructed directly at axial coordinate zero. Smoothness is tested
on a local smooth frame following the coordinate proof of cross-tensor pullback
in the DifferentialGeometry library. Translation invariance transports the
resulting evaluations to every other axial coordinate.
-/

noncomputable section
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.VectorField DifferentialGeometry.CheegerGromovCompactness
namespace BryantLaw
private local instance : Fact (Module.finrank ℝ LinkAmbient = 3 + 1) := ⟨by simp [LinkAmbient]⟩
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "I₃" => 𝓡 3
local notation "P" => ModelWithCorners.prod (𝓡 3) 𝓘(ℝ)
local notation "Cyl" => RoundLink × ℝ
local notation "LField" => Tensor0SField (I := I₃) (M := RoundLink) (n := ∞)
local notation "PField" => Tensor0SField (I := P) (M := RoundLink × ℝ) (n := ∞)
local notation "LVec" => ContMDiffSection I₃ E₃ ∞ (TangentSpace I₃ : RoundLink → Type _)
local notation "PVec" => ContMDiffSection P (E₃ × ℝ) ∞ (TangentSpace P : Cyl → Type _)

private def sliceField {k : ℕ} (A : PField 2) (p : Fin 2 → Option (Fin k))
    (U : ∀ x : RoundLink, Tensor0SSpace k I₃ x)
    (heq : ∀ x v, U x v = A (x, 0) (cylinderSlots (x, 0) p v)) : LField k := by
  classical
  unfold Tensor0SField
  let := tensor0SBundleTopology (I := I₃) (M := RoundLink) k
  refine ⟨U, fun x₀ => ?_⟩
  rw [contMDiffAt_section]
  let coords : RoundLink → Tensor0SModel k ℝ E₃ := fun x =>
    ((trivializationAt (Tensor0SModel k ℝ E₃) (fun x : RoundLink => Tensor0SSpace k I₃ x) x₀)
      ⟨x, U x⟩).2
  let eTan := trivializationAt E₃ (TangentSpace I₃ : RoundLink → Type _) x₀
  have hx₀ : x₀ ∈ eTan.baseSet := mem_baseSet_trivializationAt E₃ (TangentSpace I₃) x₀
  have hframe := eTan.isLocalFrameOn_localFrame_baseSet I₃ (∞ : WithTop ℕ∞) (chartModelBasis E₃)
  obtain ⟨V, hV⟩ := hframe.exists_contMDiffSection_eqOn_nhd eTan.open_baseSet hx₀
  have hcoords (e : Fin k → Fin (Module.finrank ℝ E₃)) :
      ContMDiffAt I₃ 𝓘(ℝ) ∞ (fun y => eval0SCLE (E := E₃) k (coords y) e) x₀ := by
    let W (i : Fin 2) : PVec := match p i with
      | none => ⟨cylinderAxis, contMDiff_cylinderAxis⟩
      | some j => productVectorField (V (e j))
        (0 : ContMDiffSection 𝓘(ℝ) ℝ ∞ (TangentSpace 𝓘(ℝ) : ℝ → Type _))
    have hp : ContMDiff I₃ P ∞ (fun x : RoundLink => (x, (0 : ℝ))) :=
      contMDiff_id.prodMk contMDiff_const
    have hw := (tensor0SField_eval_smooth_slots_contMDiffAt A W (x₀, 0)).comp x₀ hp.contMDiffAt
    refine hw.congr_of_eventuallyEq ?_
    filter_upwards [eTan.open_baseSet.mem_nhds hx₀, hV] with y hy hVy
    rw [eval0SCLE_apply]
    dsimp only [coords]
    rw [Tensor0SSpace.trivializationAt_apply, heq]
    apply congrArg (fun v => A (y, 0) v)
    funext i
    cases hpi : p i with
    | none => simp only [W, hpi, cylinderSlots]; rfl
    | some j =>
      simp only [W, hpi, cylinderSlots, productVectorField_apply]
      congr 1
      rw [hVy (e j), Bundle.Trivialization.localFrame_apply_of_mem_baseSet (hx := hy)]
      exact eTan.symmL_apply hy _
  have hpi : ContMDiffAt I₃ 𝓘(ℝ, (Fin k → Fin (Module.finrank ℝ E₃)) → ℝ) ∞
      (fun x => eval0SCLE (E := E₃) k (coords x)) x₀ := contMDiffAt_pi_space.mpr hcoords
  have hf := (eval0SCLE (E := E₃) k).symm.toContinuousLinearMap.contMDiffAt.comp x₀ hpi
  simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply] using hf

/-- Invariance under axial translations in the natural product trivialization
of the axial tangent line. -/
def AxiallyInvariant (A : PField 2) : Prop :=
  ∀ (x : RoundLink) (z : ℝ) (v : Fin 2 → TangentSpace P (x, z)),
    A (x, z) v = A (x, 0) (fun j => ((v j).1, (v j).2))

private def hIncl (x : RoundLink) : TangentSpace I₃ x →L[ℝ] TangentSpace P (x, (0 : ℝ)) :=
  ContinuousLinearMap.inl ℝ _ _

/-- The two-horizontal-slot pullback to the zero section. -/
def horizontalBlock (A : PField 2) : LField 2 :=
  sliceField A horizontalSlots
    (fun x => (A (x, 0)).compContinuousLinearMap (fun _ => hIncl x))
    (fun _ _ => rfl)

private def reverseMixed : Fin 2 → Option (Fin 1) := ![none, some 0]

/-- The mixed one-form on the zero section, obtained by insertion of the cylinder
axis and restriction of the remaining input to the link. -/
def mixedBlock (A : PField 2) : LField 1 :=
  sliceField A reverseMixed (fun x =>
    (tensor0SCurry 1 (x, 0) (A (x, 0)) (0, 1)).compContinuousLinearMap (fun _ => hIncl x)) (by
    intro x v
    change tensor0SCurry 1 (x, 0) (A (x, 0)) (0, 1) (fun i => hIncl x (v i)) = _
    rw [tensor0S_curry_apply_cons (I := P) (x := (x, (0 : ℝ))) 1 (A (x, 0)) (0, 1)
      (fun i => hIncl x (v i))]
    apply congrArg (fun w => A (x, 0) w)
    funext i
    fin_cases i <;> rfl)

/-- The axial-axial block on the zero section, considered as a zero-tensor. -/
def axialBlock (A : PField 2) : LField 0 :=
  sliceField A axialSlots (fun x => ContinuousMultilinearMap.constOfIsEmpty ℝ
    (fun _ : Fin 0 => TangentSpace I₃ x) (A (x, 0) (vec2 (I := P) (0, 1) (0, 1)))) (by
    intro x v
    change A (x, 0) _ = A (x, 0) _
    apply congrArg (fun w => A (x, 0) w)
    funext i
    fin_cases i <;> rfl)

theorem AxiallyInvariant.horizontal {A : PField 2} (h : AxiallyInvariant A) :
    IsCylinderComponent A (horizontalBlock A) horizontalSlots := by
  rintro ⟨x, z⟩ v
  apply (h x z _).trans
  rfl

theorem AxiallyInvariant.mixed {A : PField 2} (h : AxiallyInvariant A)
    (hs : ∀ x v w, A (x, 0) (vec2 (I := P) v w) = A (x, 0) (vec2 w v)) :
    IsCylinderComponent A (mixedBlock A) mixedSlots := by
  rintro ⟨x, z⟩ v
  apply (h x z _).trans
  have hl : (fun j => ((cylinderSlots (x, z) mixedSlots v j).1,
      (cylinderSlots (x, z) mixedSlots v j).2)) = vec2 (I := P) (hIncl x (v 0)) (0, 1) := by
    funext i
    fin_cases i <;> rfl
  rw [hl, hs x (hIncl x (v 0)) (0, 1)]
  change A (x, 0) _ = tensor0SCurry 1 (x, 0) (A (x, 0)) (0, 1) (fun i => hIncl x (v i))
  rw [tensor0S_curry_apply_cons (I := P) (x := (x, (0 : ℝ))) 1 (A (x, 0)) (0, 1)
      (fun i => hIncl x (v i))]
  apply congrArg (fun w => A (x, 0) w)
  funext i
  fin_cases i <;> rfl

theorem AxiallyInvariant.axial {A : PField 2} (h : AxiallyInvariant A) :
    IsCylinderComponent A (axialBlock A) axialSlots := by
  rintro ⟨x, z⟩ v
  apply (h x z _).trans
  change A (x, 0) _ = A (x, 0) _
  apply congrArg (fun w => A (x, 0) w)
  funext i
  fin_cases i <;> rfl

end BryantLaw
