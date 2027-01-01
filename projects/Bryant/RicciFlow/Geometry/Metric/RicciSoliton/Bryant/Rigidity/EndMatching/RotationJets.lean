/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.CartesianMixed
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.RotationBasis
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.SourceRound

/-! # Cartesian rotation strain and its first directional derivative

At a point on the fixed axis of a rotation, the advective term in its metric
Lie derivative vanishes. We retain the full first derivative, including the
derivative of the generator, before restricting to the fixed axis.
-/

noncomputable section
open Set Filter Topology Manifold
open scoped ContDiff Manifold InnerProductSpace BigOperators
namespace BryantBlueprint
local notation "E" => Euc 4
local notation "End₄" => Euc 4 →L[ℝ] Euc 4

local instance : NormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup CartesianBilinear := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ CartesianBilinear := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (E →L[ℝ] CartesianBilinear) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (E →L[ℝ] CartesianBilinear) := ContinuousLinearMap.toNormedSpace

/-- The infinitesimal action on the two covariant tensor slots, with the base point fixed. -/
def rotationSlots (T : CartesianBilinear) : End₄ →ₗ[ℝ] CartesianBilinear where
  toFun A := T.comp A + T.bilinearComp (ContinuousLinearMap.id _ _) A
  map_add' A B := by ext u v; simp [ContinuousLinearMap.bilinearComp_apply]; abel
  map_smul' c A := by ext u v; simp [ContinuousLinearMap.bilinearComp_apply]

@[simp] theorem rotationSlots_apply (T : CartesianBilinear) (A : End₄) (u v : E) :
    rotationSlots T A u v = T (A u) v + T u (A v) := rfl

/-- Metric strain as a bilinear form, linear in the constant infinitesimal rotation. -/
def rotationStrainForm (G : E → CartesianBilinear) (x : E) : End₄ →ₗ[ℝ] CartesianBilinear :=
  (fderiv ℝ G x).toLinearMap.comp ((ContinuousLinearMap.apply ℝ E) x).toLinearMap +
    rotationSlots (G x)

@[simp] theorem rotationStrainForm_apply (G : E → CartesianBilinear) (x : E)
    (A : End₄) (u v : E) : rotationStrainForm G x A u v =
      fderiv ℝ G x (A x) u v + (G x (A u) v + G x u (A v)) := rfl

/-- Full directional derivative of the Cartesian rotation strain in constant slots. -/
def rotationStrainDerivative (G : E → CartesianBilinear) (x z : E) :
    End₄ →ₗ[ℝ] CartesianBilinear :=
  (fderiv ℝ (fderiv ℝ G) x z).toLinearMap.comp ((ContinuousLinearMap.apply ℝ E) x).toLinearMap +
    (fderiv ℝ G x).toLinearMap.comp ((ContinuousLinearMap.apply ℝ E) z).toLinearMap +
    rotationSlots (fderiv ℝ G x z)

@[simp] theorem rotationStrainDerivative_apply (G : E → CartesianBilinear) (x z : E)
    (A : End₄) (u v : E) : rotationStrainDerivative G x z A u v =
      (fderiv ℝ (fderiv ℝ G) x z (A x) u v + fderiv ℝ G x (A z) u v) +
      (fderiv ℝ G x z (A u) v + fderiv ℝ G x z u (A v)) := rfl

/-- The algebraic strain is the actual Lie strain defined with Cartesian component derivatives. -/
theorem rotationStrainForm_eq (G : E → CartesianBilinear) {x : E} (hd : DifferentiableAt ℝ G x)
    (A : End₄) (u v : E) : rotationStrainForm G x A u v = cartesianStrain G A x u v := by
  have he := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const u x)).clm_apply (hasFDerivAt_const v x)
  simp [cartesianStrain, he.fderiv, add_assoc]

set_option maxHeartbeats 800000 in
-- The derivative of a bilinear metric field has three nested continuous-linear-map slots.
/-- The displayed first jet computes the derivative in every direction, including radial ones. -/
theorem rotationStrainDerivative_eq (G : E → CartesianBilinear) {x : E}
    (hG : ContDiffAt ℝ ∞ G x) (A : End₄) (z u v : E) :
    rotationStrainDerivative G x z A u v = fderiv ℝ (fun y => cartesianStrain G A y u v) x z := by
  have hd := (hG.differentiableAt (by simp)).hasFDerivAt
  have hD := (hG.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have h₀ := ((hD.hasFDerivAt.clm_apply A.hasFDerivAt).clm_apply
    (hasFDerivAt_const u x)).clm_apply (hasFDerivAt_const v x)
  have h₁ := (hd.clm_apply (hasFDerivAt_const (A u) x)).clm_apply (hasFDerivAt_const v x)
  have h₂ := (hd.clm_apply (hasFDerivAt_const u x)).clm_apply (hasFDerivAt_const (A v) x)
  have he : (fun y => rotationStrainForm G y A u v) =ᶠ[𝓝 x] fun y => cartesianStrain G A y u v := by
    filter_upwards [(hG.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)] with y hy
    exact rotationStrainForm_eq G (hy.differentiableAt one_ne_zero) A u v
  have h := (h₀.fun_add (h₁.fun_add h₂)).congr_of_eventuallyEq he.symm
  have hz := congrArg (fun L : E →L[ℝ] ℝ => L z) h.fderiv
  apply Eq.trans _ hz.symm
  simp only [rotationStrainDerivative_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, zero_apply, map_zero, zero_add]
  abel

/-- Estimates for bilinear forms on a fixed orthonormal basis control all unit input pairs. -/
theorem norm_form_unit_le_of_basis {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ E)
    (T : CartesianBilinear) {d : ℝ}
    (hT : ∀ i j, ‖T (e i) (e j)‖ ≤ d) (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖T u v‖ ≤ (n : ℝ) ^ 2 * d := by
  have hI (z : E) (hz : ‖z‖ = 1) (i : Fin n) : ‖⟪e i, z⟫_ℝ‖ ≤ 1 := by
    simpa [e.orthonormal.norm_eq_one, hz] using norm_inner_le_norm (𝕜 := ℝ) (e i) z
  conv_lhs => rw [← e.sum_repr' u, ← e.sum_repr' v]
  simp only [map_sum, sum_apply, map_smul, smul_apply]
  calc
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, d := by
      apply norm_sum_le_of_le
      intro i _
      rw [norm_smul]
      apply (mul_le_mul (hI v hv i) (d := ∑ _j : Fin n, d) ?_
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      apply norm_sum_le_of_le
      intro j _
      rw [norm_smul]
      exact (mul_le_mul (hI u hu j) (hT j i) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = _ := by simp [sq, mul_assoc]

/-- A linear tensor quantity bounded on six rotations in basis slots is uniformly bounded
for arbitrary unit rotation generators and arbitrary unit test slots. -/
theorem norm_plane_tensor_le_of_basis (L : End₄ →ₗ[ℝ] CartesianBilinear)
    {d : ℝ} (hd : 0 ≤ d)
    (hL : ∀ i j : Fin 4, i < j → ∀ k l : Fin 4, ‖L (planeGenerator
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
      (EuclideanSpace.single k 1) (EuclideanSpace.single l 1)‖ ≤ d)
    (a b u v : E) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖L (planeGenerator a b) u v‖ ≤ 256 * d := by
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  have h (i j : Fin 4) (hij : i < j) : ‖L (planeGenerator (e i) (e j)) u v‖ ≤ 16 * d := by
    have he := norm_form_unit_le_of_basis e (L (planeGenerator (e i) (e j)))
      (fun k l => by simpa [e, EuclideanSpace.basisFun_apply] using hL i j hij k l) u v hu hv
    norm_num at he
    exact he
  let P := ((ContinuousLinearMap.apply ℝ ℝ) v).comp
    ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ)) u)
  have hl := norm_rotation_action_le_of_basis e (P.toLinearMap.comp L) (by positivity : 0 ≤ 16*d)
    h a b ha hb
  norm_num at hl
  exact hl.trans_eq (by ring)

end BryantBlueprint
