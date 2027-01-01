import IndexTheory.Index.ComplexProjectiveDiskAttachment
import DifferentialGeometry.Topology.Simplex.BallHomeomorphism
import DifferentialGeometry.Topology.Simplex.AttachmentRelativeHomology
import Mathlib.Tactic.Linter

/-!
# Relative cell homology of complex projective space

A continuous linear equivalence of real normed spaces is rescaled radially to a
norm-preserving homeomorphism. Applied to `E ≃L[ℝ] (Fin n → ℝ)`, `n = dim_ℝ E`, it
identifies the closed unit ball of `E` and its sphere with the pinned standard
simplex and its boundary. The complex disk attachment then becomes a simplex
attachment, and the pinned attachment theorem identifies the relative singular
homology of `(ℙ(E × ℂ), ℙ(E))` with that of `(Δⁿ, ∂Δⁿ)` in every degree and for every
coefficient module, through the actual characteristic map.

No absolute homology of projective space, fundamental class or cap product is
computed here.
-/
noncomputable section
set_option autoImplicit false
namespace IndexTheory.Index.ComplexProjectiveCellHomology
open Metric Topology Filter CategoryTheory CategoryTheory.Limits
open Convexity.StdSimplex DifferentialGeometry.Simplex
open IndexTheory.Donaldson.ComplexProjectiveLink
open IndexTheory.Index.ComplexProjectiveDiskAttachment

section Radial
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The radial rescaling `v ↦ (‖v‖ / ‖L v‖) • L v` of a linear equivalence. -/
def radialMap (L : V ≃L[ℝ] W) (v : V) : W := (‖v‖ / ‖L v‖) • L v

@[simp] theorem radialMap_zero (L : V ≃L[ℝ] W) : radialMap L 0 = 0 := by
  simp [radialMap]

@[simp] theorem norm_radialMap (L : V ≃L[ℝ] W) (v : V) : ‖radialMap L v‖ = ‖v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  · have hL : ‖L v‖ ≠ 0 := norm_ne_zero_iff.mpr (L.map_ne_zero_iff.mpr hv)
    rw [radialMap, norm_smul, Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)),
      div_mul_cancel₀ _ hL]

theorem radialMap_symm_radialMap (L : V ≃L[ℝ] W) (v : V) :
    radialMap L.symm (radialMap L v) = v := by
  by_cases hv : v = 0
  · simp [hv]
  · have hL : 0 < ‖L v‖ := norm_pos_iff.mpr (L.map_ne_zero_iff.mpr hv)
    have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hc : 0 < ‖v‖ / ‖L v‖ := div_pos hvpos hL
    have h1 : L.symm (radialMap L v) = (‖v‖ / ‖L v‖) • v := by
      rw [radialMap, map_smul, ContinuousLinearEquiv.symm_apply_apply]
    have h2 : ‖L.symm (radialMap L v)‖ = ‖v‖ / ‖L v‖ * ‖v‖ := by
      rw [h1, norm_smul, Real.norm_of_nonneg hc.le]
    change (‖radialMap L v‖ / ‖L.symm (radialMap L v)‖) • L.symm (radialMap L v) = v
    rw [h2, h1, norm_radialMap, smul_smul]
    have : ‖v‖ / (‖v‖ / ‖L v‖ * ‖v‖) * (‖v‖ / ‖L v‖) = 1 := by
      field_simp
    rw [this, one_smul]

theorem continuous_radialMap (L : V ≃L[ℝ] W) : Continuous (radialMap L) := by
  rw [continuous_iff_continuousAt]
  intro v
  by_cases hv : v = 0
  · subst hv
    rw [ContinuousAt, radialMap_zero, tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_radialMap]
    exact tendsto_norm_zero
  · have hL : ‖L v‖ ≠ 0 := norm_ne_zero_iff.mpr (L.map_ne_zero_iff.mpr hv)
    exact (continuous_norm.continuousAt.div
      (continuous_norm.comp L.continuous).continuousAt hL).smul L.continuous.continuousAt

/-- The norm-preserving homeomorphism obtained by radially rescaling `L`. -/
def radialHomeomorph (L : V ≃L[ℝ] W) : V ≃ₜ W where
  toFun := radialMap L
  invFun := radialMap L.symm
  left_inv := radialMap_symm_radialMap L
  right_inv w := by simpa using radialMap_symm_radialMap L.symm w
  continuous_toFun := continuous_radialMap L
  continuous_invFun := continuous_radialMap L.symm

@[simp] theorem radialHomeomorph_apply (L : V ≃L[ℝ] W) (v : V) :
    radialHomeomorph L v = radialMap L v := rfl

theorem norm_radialHomeomorph (L : V ≃L[ℝ] W) (v : V) :
    ‖radialHomeomorph L v‖ = ‖v‖ := norm_radialMap L v

/-- Radial rescaling identifies the closed unit balls. -/
def closedBallHomeomorph (L : V ≃L[ℝ] W) : closedBall (0 : V) 1 ≃ₜ closedBall (0 : W) 1 :=
  (radialHomeomorph L).sets (by ext v; simp)

@[simp] theorem closedBallHomeomorph_val (L : V ≃L[ℝ] W) (v : closedBall (0 : V) 1) :
    (closedBallHomeomorph L v : W) = radialMap L v := rfl

theorem norm_closedBallHomeomorph_symm (L : V ≃L[ℝ] W) (w : closedBall (0 : W) 1) :
    ‖((closedBallHomeomorph L).symm w : V)‖ = ‖(w : W)‖ := by
  rw [← norm_radialMap L, ← closedBallHomeomorph_val, Homeomorph.apply_symm_apply]

end Radial

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- Real dimension of the top cell. -/
abbrev cellDim : ℕ := Module.finrank ℝ E

theorem cellDim_eq : cellDim E = 2 * Module.finrank ℂ E := by
  rw [cellDim, ← Module.finrank_mul_finrank ℝ ℂ E, Complex.finrank_real_complex]

/-- A fixed real linear identification of `E` with `ℝⁿ`, `n = dim_ℝ E`. -/
def realCoordinates : E ≃L[ℝ] (Fin (cellDim E) → ℝ) :=
  ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_fin_fun])

/-- The standard simplex as the closed unit ball of `E`. -/
def simplexBallHomeomorph : coordinateSet ℝ (Fin (cellDim E + 1)) ≃ₜ closedBall (0 : E) 1 :=
  (stdSimplexBallHomeomorph (cellDim E)).trans (closedBallHomeomorph (realCoordinates E)).symm

theorem norm_simplexBallHomeomorph_eq_one_iff (x : coordinateSet ℝ (Fin (cellDim E + 1))) :
    ‖(simplexBallHomeomorph E x : E)‖ = 1 ↔ x ∈ boundary (Fin (cellDim E + 1)) := by
  rw [simplexBallHomeomorph, Homeomorph.trans_apply, norm_closedBallHomeomorph_symm]
  exact stdSimplexBallHomeomorph_norm_eq_one_iff (cellDim E) x

/-- The simplex boundary as the unit sphere of `E`. -/
def boundarySphereHomeomorph : boundary (Fin (cellDim E + 1)) ≃ₜ sphere (0 : E) 1 where
  toFun x := ⟨(simplexBallHomeomorph E x.val : E),
    mem_sphere_zero_iff_norm.mpr ((norm_simplexBallHomeomorph_eq_one_iff E x.val).mpr x.prop)⟩
  invFun y := ⟨(simplexBallHomeomorph E).symm ⟨y.val, sphere_subset_closedBall y.prop⟩,
    (norm_simplexBallHomeomorph_eq_one_iff E _).mp (by simp)⟩
  left_inv x := Subtype.ext ((simplexBallHomeomorph E).symm_apply_apply x.val)
  right_inv y := by
    apply Subtype.ext
    change ((simplexBallHomeomorph E ((simplexBallHomeomorph E).symm
      ⟨y.val, sphere_subset_closedBall y.prop⟩)) : E) = y.val
    rw [Homeomorph.apply_symm_apply]
  continuous_toFun := (continuous_subtype_val.comp
    ((simplexBallHomeomorph E).continuous.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := ((simplexBallHomeomorph E).symm.continuous.comp
    (continuous_subtype_val.subtype_mk _)).subtype_mk _

@[reassoc]
theorem boundarySphereHomeomorph_sphereInclusion :
    (TopCat.isoOfHomeo (boundarySphereHomeomorph E)).hom ≫ sphereInclusion E =
      Attachment.boundaryι ≫ (TopCat.isoOfHomeo (simplexBallHomeomorph E)).hom := by
  ext x
  rfl

/-- The attaching map of the top simplex: boundary, sphere, then Hopf projection. -/
def simplexAttachingMap :
    TopCat.of (boundary (Fin (cellDim E + 1))) ⟶ TopCat.of (Projectivization ℂ E) :=
  (TopCat.isoOfHomeo (boundarySphereHomeomorph E)).hom ≫ attachingMap E

/-- The characteristic map of the top simplex. -/
def simplexCellMap :
    TopCat.of (coordinateSet ℝ (Fin (cellDim E + 1))) ⟶ TopCat.of (Projectivization ℂ (E × ℂ)) :=
  (TopCat.isoOfHomeo (simplexBallHomeomorph E)).hom ≫ cellMap E

/-- `ℙ(E × ℂ)` is obtained from `ℙ(E)` by attaching one simplex of real dimension
`dim_ℝ E = 2 dim_ℂ E` along the Hopf projection. -/
theorem simplexAttachment_isPushout :
    IsPushout Attachment.boundaryι (simplexAttachingMap E) (simplexCellMap E) (hyperplaneMap E) := by
  apply (diskAttachment_isPushout E).of_iso'
    (TopCat.isoOfHomeo (boundarySphereHomeomorph E))
    (TopCat.isoOfHomeo (simplexBallHomeomorph E)) (Iso.refl _) (Iso.refl _)
  · exact boundarySphereHomeomorph_sphereInclusion E
  · simp [simplexAttachingMap]
  · simp [simplexCellMap]
  · simp

variable {k : Type} [Ring k] (R : ModuleCat.{0} k)

/-- The relative singular homology of `(ℙ(E × ℂ), ℙ(E))` is that of the top simplex
relative to its boundary, in every degree, through the actual characteristic map. -/
def relativeHomologyIso (m : ℕ) :
    DifferentialGeometry.Homology.relativeHomology
        (TopCat.of (coordinateSet ℝ (Fin (cellDim E + 1)))) (boundary (Fin (cellDim E + 1))) R m ≅
      DifferentialGeometry.Homology.relativeHomology
        (TopCat.of (Projectivization ℂ (E × ℂ))) (Set.range (hyperplaneMap E)) R m :=
  Attachment.cellRelativeHomologyIso R (simplexAttachment_isPushout E) m

theorem relativeHomologyIso_hom (m : ℕ) :
    (relativeHomologyIso E R m).hom =
      HomologicalComplex.homologyMap
        (Attachment.cellRelativeChainMap R (simplexAttachment_isPushout E)) m := rfl

theorem quasiIso_cellRelativeChainMap :
    QuasiIso (Attachment.cellRelativeChainMap R (simplexAttachment_isPushout E)) :=
  Attachment.quasiIso_cellRelativeChainMap R (simplexAttachment_isPushout E)

end IndexTheory.Index.ComplexProjectiveCellHomology
#lint- only unusedArguments simpNF checkType synTaut
