/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Geometry.Metric.IsometryJet
import RicciFlow.Geometry.Metric.RicciSoliton.BryantIsotropy

/-! # The rotation action at a steady soliton tip

Each element acts by a global Riemannian isometry fixing the tip.
The given action on the tangent space is recovered by differentiating.
This is an algebraic group action. Smooth dependence on the group
parameter is a separate question.
-/

noncomputable section

open Bundle DifferentialGeometry DifferentialGeometry.Geometry Module
open DifferentialGeometry.PDE.DeTurck DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow.Pullback
open scoped Manifold ContDiff Topology
open RicciFlow.Geometry.BryantHomothety RicciFlow.Geometry.TipRotations

namespace RicciFlow.Geometry.BryantAction

open IsometryJet BryantIsotropy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M] {g : SmoothRiemannianMetric I M} {o : M}

/-- The special orthogonal group for the actual inner product at the tip. -/
def rotations (g : SmoothRiemannianMetric I M) (o : M) :
    Subgroup (TangentSpace I o ≃ₗ[ℝ] TangentSpace I o) where
  carrier := {Q | (∀ x y, g.inner o (Q x) (Q y) = g.inner o x y) ∧
    LinearMap.det Q.toLinearMap = 1}
  one_mem' := ⟨fun _ _ => rfl, map_one LinearMap.det⟩
  mul_mem' := by
    intro Q R hQ hR
    refine ⟨fun x y => (hQ.1 (R x) (R y)).trans (hR.1 x y), ?_⟩
    exact (LinearMap.det_comp Q.toLinearMap R.toLinearMap).trans
      ((congrArg₂ (· * ·) hQ.2 hR.2).trans (one_mul 1))
  inv_mem' := by
    intro Q hQ
    refine ⟨fun x y => ?_, ?_⟩
    · have h := hQ.1 (Q.symm x) (Q.symm y)
      rw [Q.apply_symm_apply, Q.apply_symm_apply] at h
      exact h.symm
    · have hd : LinearEquiv.det Q = 1 := Units.ext ((LinearEquiv.coe_det Q).trans hQ.2)
      rw [← LinearEquiv.coe_det, map_inv, hd, inv_one, Units.val_one]

section Unique

variable [PreconnectedSpace M]

-- BEGIN READER unique_isometry
theorem unique_isometry {ρ : rotations g o →* Equiv.Perm M} (lift : Lifts g o ρ)
    (Q : Module.End ℝ (TangentSpace I o))
    (iso : ∀ x y, g.inner o (Q x) (Q y) = g.inner o x y)
    (det : LinearMap.det Q = 1) :
    ∃! φ : M ≃ₘ⟮I, I⟯ M, Diffeomorph.pullbackMetric g φ = g ∧
      ∃ h : φ o = o, FixedPointFlow.differential φ h = LinearMap.toContinuousLinearMap Q := by
  have unit : IsUnit (LinearMap.det Q) := det.symm ▸ isUnit_one
  let R := LinearMap.equivOfIsUnitDet unit
  have eq : R.toLinearMap = Q := LinearMap.coe_equivOfIsUnitDet unit
  have mem : R ∈ rotations g o := by
    change (∀ x y, g.inner o (R.toLinearMap x) (R.toLinearMap y) = g.inner o x y) ∧
      LinearMap.det R.toLinearMap = 1
    rw [eq]
    exact ⟨iso, det⟩
  obtain ⟨φ, _, metric, p, d⟩ := lift ⟨R, mem⟩
  change FixedPointFlow.differential φ p = LinearMap.toContinuousLinearMap R.toLinearMap at d
  rw [eq] at d
  refine ⟨φ, ⟨metric, p, d⟩, ?_⟩
  rintro ψ ⟨hψ, q, dψ⟩
  exact fixed_point hψ metric q p (dψ.trans d.symm)
-- END READER unique_isometry

end Unique

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open RicciFlow.Geometry.BryantRotations

variable [ConnectedSpace M] [SigmaCompactSpace M] {f : C^∞⟮I, M; ℝ⟯}

variable {S U B G : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {T : ℕ → S →L[ℝ] S} {C D : ℝ} {P : ℕ → S →L[ℝ] U} {J : ℕ → U →ₗ[ℝ] S}
  {T₂ : ℕ → B →ₗ[ℝ] G} {Y : Submodule ℝ (pointwiseBilin (M := M) I)}
  {R : Y →ₗ[ℝ] (ℕ → B)}
  {F : RicciFlow.Geometry.CountingFields.traces T →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}

-- BEGIN READER action_from_two
theorem action_from_two (sol : gradientRicciSoliton g f 0)
    (crit : gradFun g f o = 0) (only : ∀ x, gradFun g f x = 0 → x = o)
    (dim : finrank ℝ (TangentSpace I o) = 3)
    (v : VectorData C T P J) (t : TensorData (I := I) (M := M) D T₂ Y R)
    (inj : Function.Injective F) (into : ∀ u, variation g (F u) ∈ Y)
    (complete : RiemannianMetricComplete g) :
    ∃! ρ : rotations g o →* Equiv.Perm M, Lifts g o ρ := by
  apply lift_group
  intro Q
  exact isometry_from_two sol crit only dim v t inj into complete Q.val.toLinearMap
    Q.property.1 Q.property.2
-- END READER action_from_two

-- BEGIN READER action_of_scale
theorem action_of_scale (sol : gradientRicciSoliton g f 0)
    (crit : gradFun g f o = 0) (only : ∀ x, gradFun g f x = 0 → x = o)
    (pos : 0 < metricScalarAt g o) (dim : finrank ℝ (TangentSpace I o) = 3)
    (v : VectorData C T P J) (t : TensorData (I := I) (M := M) D T₂ Y R)
    (inj : Function.Injective F) (into : ∀ u, variation g (F u) ∈ Y)
    {W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} {H₀ : pointwiseBilin (M := M) I} (ha : H₀ ∈ Y)
    (corr : ∀ x u w, H₀ x u w = lieDerivMetric g W x u w - g.inner x u w)
    (complete : RiemannianMetricComplete g) :
    ∃! ρ : rotations g o →* Equiv.Perm M, Lifts g o ρ := by
  apply lift_group
  intro Q
  exact isometry_of_scale sol crit only pos dim v t inj into ha corr complete Q.val.toLinearMap
    Q.property.1 Q.property.2
-- END READER action_of_scale

end RicciFlow.Geometry.BryantAction
