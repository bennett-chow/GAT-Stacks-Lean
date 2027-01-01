/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.SpinConnectionTangentLift
public import Smoothability.Topology.EmbeddedSmoothCorestriction

/-! # Literal ambient normalization of the actual Spin projection differential -/

public section
noncomputable section
open scoped Manifold ContDiff Matrix.Norms.Operator
namespace Smoothability
open TauCeti TauCeti.CliffordAlgebra

attribute [local instance] Matrix.linftyOpTopologicalSpace
attribute [local instance] LieGroup.minSmoothnessThree
attribute [local instance 100] LieRing.ofAssociativeRing

local notation "Q₄" => realCliffordForm 4 0
local notation "SpinRange" => MonoidHom.range (spinGroup.toUnits (Q := Q₄))
local notation "SORange" => MonoidHom.range
  (QuadraticMap.specialOrthogonalToGeneralLinear (Q₄ : QuadraticForm ℝ (Fin 4 → ℝ)))
local notation "SpinModel" => LieSubalgebra.toSubmodule
  (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, CliffordAlgebra Q₄)) SpinRange)
local notation "SOModel" => LieSubalgebra.toSubmodule
  (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin 4) (Fin 4) ℝ)) SORange)
local notation "SpinI" => 𝓘(ℝ, SpinModel)
local notation "SOI" => 𝓘(ℝ, SOModel)
local notation "π₄" => realCliffordSpinToSpecialOrthogonalSmoothRange 4
local notation "qSO" => realCliffordSpecialOrthogonalLieEquivSo 4
local notation "eSpin" => leftInvariantDerivationLieEquivGroupLieAlgebra
  (ContMDiffMul.isInteriorPoint (I := SpinI) (n := ∞) (by simp) (1 : SpinRange))
local notation "eSO" => leftInvariantDerivationLieEquivGroupLieAlgebra
  (ContMDiffMul.isInteriorPoint (I := SOI) (n := ∞) (by simp) (1 : SORange))


local notation "Mat" => Matrix (Fin 4) (Fin 4) ℝ
local notation "MI" => 𝓘(ℝ, Mat)
local notation "σSO" => TauCeti.Lie.EmbeddedLieSubgroupData.subtypeVal
  (realCliffordSpecialOrthogonalEmbeddedLieSubgroupData 4)
private def soAmbient (g : SORange) : Mat := (σSO g : Mat)

private theorem mfderiv_units_val (z : Matˣ) :
    mfderiv MI MI (Units.val : Matˣ → Mat) z = ContinuousLinearMap.id ℝ Mat := by
  change mfderiv MI MI (extChartAt MI z) z = _
  exact mfderiv_extChartAt_self

private theorem hasMFDerivAt_units_val (z : Matˣ) :
    HasMFDerivAt MI MI (Units.val : Matˣ → Mat) z (ContinuousLinearMap.id ℝ Mat) := by
  rw [← mfderiv_units_val z]
  exact ((Units.contMDiff_val (𝕜 := ℝ) (R := Mat) (n := ∞)).mdifferentiableAt
    (by simp)).hasMFDerivAt

private theorem contMDiff_soAmbient : ContMDiff SOI MI ∞ soAmbient :=
  Units.contMDiff_val.comp (σSO).contMDiff_toFun

private theorem soAmbient_identity_derivative
    (D : LeftInvariantDerivation SOI SORange) :
    mvfderiv SOI soAmbient (1 : SORange) ((eSO) D) =
      ((qSO) D : Mat) := by
  have h := leftInvariantDerivationLieEquivGroupLieAlgebra_lieMap (σSO) D
  have hc := (hasMFDerivAt_units_val (σSO 1)).comp
    (1 : SORange) ((σSO).contMDiff_toFun.mdifferentiableAt (by simp)).hasMFDerivAt
  have hcoord := congrArg (fun w : GroupLieAlgebra MI Matˣ => (show Mat from w)) h.symm
  have hu : (show Mat from mfderiv SOI MI (σSO) (1 : SORange) ((eSO) D)) =
      TauCeti.Lie.unitsLieAlgebraLieEquiv
        ((realCliffordSpecialOrthogonalEmbeddedLieSubgroupData 4).lieMapSubtypeVal D) := by
    simpa only [TauCeti.Lie.unitsLieAlgebraLieEquiv_apply, unitsLieAlgebraEquiv_apply,
      leftInvariantDerivationLieEquivGroupLieAlgebra_apply,
      TauCeti.Lie.EmbeddedLieSubgroupData.lieMapSubtypeVal_apply] using hcoord
  have hd := hc.mfderiv
  change mfderiv SOI MI soAmbient (1 : SORange) ((eSO) D) = _
  exact (congrArg (fun L => L ((eSO) D)) hd).trans
    (hu.trans (coe_realCliffordSpecialOrthogonalLieEquivSo_apply 4 D).symm)

/-- The literal underlying matrix of the original smooth Spin projection. -/
@[expose] def spinProjectionMatrix : SpinRange → Mat := fun g => ((π₄ g).val : Mat)

private theorem spinProjectionMatrix_eq : spinProjectionMatrix = soAmbient ∘ π₄ := by
  funext g
  simp only [spinProjectionMatrix, Function.comp_apply, soAmbient,
    TauCeti.Lie.EmbeddedLieSubgroupData.subtypeVal_apply]

/-- Smoothness uses the same actual projection and original embedded SO range. -/
theorem contMDiff_spinProjectionMatrix : ContMDiff SpinI MI ∞ spinProjectionMatrix := by
  rw [spinProjectionMatrix_eq]
  exact contMDiff_soAmbient.comp (π₄).contMDiff_toFun

private theorem soAmbient_derivative_transport (z : SORange) (hz : z = 1)
    (v : TangentSpace SOI z) :
    mvfderiv SOI soAmbient z v = mvfderiv SOI soAmbient (1 : SORange)
      (Eq.ndrec (motive := fun y => TangentSpace SOI y) v hz) := by
  subst z
  rfl

/-- The original lift recovers the actual ambient skew matrix under the actual
projection derivative, with no scale factor or replacement coordinate map. -/
theorem mvfderiv_spinProjectionMatrix_lift (A : LieAlgebra.Orthogonal.so (Fin 4) ℝ) :
    mvfderiv SpinI spinProjectionMatrix (1 : SpinRange) (spinConnectionTangentLift A) =
      (A : Mat) := by
  have hc := contMDiff_soAmbient.mdifferentiableAt (by simp) |>.hasMFDerivAt.comp
    (1 : SpinRange) ((π₄).contMDiff_toFun.mdifferentiableAt (by simp)).hasMFDerivAt
  have hd := congrArg (fun L : TangentSpace SpinI (1 : SpinRange) →L[ℝ] Mat =>
    L (spinConnectionTangentLift A)) hc.mfderiv
  change mvfderiv SpinI (soAmbient ∘ π₄) (1 : SpinRange) (spinConnectionTangentLift A) =
    mvfderiv SOI soAmbient (π₄ 1)
      (mfderiv SpinI SOI π₄ (1 : SpinRange) (spinConnectionTangentLift A)) at hd
  have ht := soAmbient_derivative_transport (π₄ 1) (map_one π₄)
    (mfderiv SpinI SOI π₄ (1 : SpinRange) (spinConnectionTangentLift A))
  have hl := congrArg (fun w : TangentSpace SOI (1 : SORange) =>
    mvfderiv SOI soAmbient (1 : SORange) w) (mfderiv_spinConnectionTangentLift A)
  have hq := soAmbient_identity_derivative ((qSO).symm A)
  have he := congrArg (fun B : LieAlgebra.Orthogonal.so (Fin 4) ℝ => (B : Mat))
    ((qSO).apply_symm_apply A)
  have heq := congrArg (fun f : SpinRange → Mat =>
    mvfderiv SpinI f (1 : SpinRange) (spinConnectionTangentLift A)) spinProjectionMatrix_eq
  exact heq.trans (hd.trans (ht.trans (hl.trans (hq.trans he))))

private theorem isDiffImmersionAt_soAmbient (g : SORange) :
    IsDiffImmersionAt SOI MI soAmbient g := by
  have hval : IsLocalDiffeomorphAt MI MI ∞ (Units.val : Matˣ → Mat) (σSO g) := by
    have h : IsLocalDiffeomorphAt MI MI ∞ (chartAt Mat (σSO g)) (σSO g) :=
      (chartAt Mat (σSO g)).isLocalDiffeomorphAt_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Mat _)
    have heq : (chartAt Mat (σSO g) : Matˣ → Mat) = Units.val :=
      funext fun _ => Units.chartAt_apply
    rwa [heq] at h
  have hsub : IsDiffImmersionAt SOI MI (σSO) g :=
    (TauCeti.Lie.EmbeddedLieSubgroupData.isDiffImmersionAt_subtypeVal
      (realCliffordSpecialOrthogonalEmbeddedLieSubgroupData 4) g).congr
        (Filter.Eventually.of_forall fun x =>
        TauCeti.Lie.EmbeddedLieSubgroupData.subtypeVal_apply _ x)
  exact (hval.isDiffImmersionAt (by simp)).comp hsub

/-- The actual ambient projection derivative loses no original Spin tangent
at any point. This is the cancellation needed for represented gauge descent. -/
theorem injective_mvfderiv_spinProjectionMatrix (g : SpinRange) :
    Function.Injective (mvfderiv SpinI spinProjectionMatrix g) := by
  have h := (isDiffImmersionAt_soAmbient (π₄ g)).comp
    ((spinProjection_isLocalDiffeomorph 4 g).isDiffImmersionAt (by simp))
  have heq := congrArg (fun f : SpinRange → Mat => mvfderiv SpinI f g)
    spinProjectionMatrix_eq
  intro u v huv
  apply h.mfderiv_injective
  exact (congrArg (fun L => L u) heq).symm.trans
    (huv.trans (congrArg (fun L => L v) heq))

/-- Multiplication is the original matrix multiplication, in the original order. -/
theorem spinProjectionMatrix_mul (g h : SpinRange) :
    spinProjectionMatrix (g * h) = spinProjectionMatrix g * spinProjectionMatrix h := by
  exact congrArg (fun z : SORange => (z.val : Mat)) (map_mul π₄ g h)

/-- The original projection sends the identity to the literal identity matrix. -/
theorem spinProjectionMatrix_one : spinProjectionMatrix (1 : SpinRange) = 1 := by
  exact congrArg (fun z : SORange => (z.val : Mat)) (map_one π₄)

end Smoothability
