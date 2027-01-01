/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.RoundCylinder
import DifferentialGeometry.Geometry.Metric.Sphere.Isometry.OrthogonalAction
import DifferentialGeometry.Geometry.Measure.LocalIsometry
import Mathlib.Analysis.Quaternion
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Normalized round three-sphere volume and the spherical Haar measure

Unit quaternion multiplication is an orthogonal map in either variable. We use
Fubini on the inverse image of a Borel set to identify the two invariant measures.
-/
noncomputable section
open Set Metric MeasureTheory DifferentialGeometry Manifold
open DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open scoped ENNReal Manifold ContDiff Pointwise Quaternion
namespace BryantBlueprint.SphericalEnd
private local instance : Fact (Module.finrank ℝ (Euc 4) = 3 + 1) := ⟨by simp⟩

/-- Orthogonal transformations preserve the polar-coordinate angular measure. -/
theorem measurePreserving_sphereMap_toSphere (e : Euc 4 ≃ₗᵢ[ℝ] Euc 4) :
    MeasurePreserving (sphereMap e) (volume : Measure (Euc 4)).toSphere
      (volume : Measure (Euc 4)).toSphere := by
  have hm : Measurable (sphereMap e) := (sphereDiffeo (n := 3) e).continuous.measurable
  refine ⟨hm,Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply hm hA, Measure.toSphere_apply' _ (hm hA), Measure.toSphere_apply' _ hA]
  congr 1
  have hc : Ioo (0:ℝ) 1 • (Subtype.val '' (sphereMap e ⁻¹' A)) =
      e ⁻¹' (Ioo (0:ℝ) 1 • (Subtype.val '' A)) := by
    ext x
    constructor
    · rintro ⟨r,hr,_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨r,hr,_,⟨sphereMap e y,hy,rfl⟩,(e.map_smul r y.val).symm⟩
    · rintro ⟨r,hr,_,⟨y,hy,rfl⟩,hx⟩
      refine ⟨r,hr,_,⟨sphereMap e.symm y,?_,rfl⟩,?_⟩
      · have hy' : sphereMap e (sphereMap e.symm y) = y := Subtype.ext (e.apply_symm_apply y.val)
        simpa only [mem_preimage,hy'] using hy
      · apply e.injective
        simpa only [map_smul,sphereMap_coe,LinearIsometryEquiv.apply_symm_apply] using hx
  have he : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  rw [hc, ← he.map_apply, e.measurePreserving.map_eq]

private abbrev Quat := Quaternion ℝ
private abbrev quatEquiv := Quaternion.linearIsometryEquivTuple
private def asUnit (x : RoundLink) : Quatˣ := Units.mk0 (quatEquiv.symm x.val) (by
  have hnorm : ‖quatEquiv.symm x.val‖ = 1 := (quatEquiv.symm.norm_map _).trans
    (mem_sphere_zero_iff_norm.mp x.property)
  exact fun h => by simp [h] at hnorm)
private def leftRotation (x : RoundLink) : Euc 4 ≃ₗᵢ[ℝ] Euc 4 :=
  let M : Quat ≃ₗᵢ[ℝ] Quat :=
    { (asUnit x).mulLeftLinearEquiv ℝ Quat with
      norm_map' := fun y => by
        change ‖quatEquiv.symm x.val * y‖ = ‖y‖
        rw [norm_mul, quatEquiv.symm.norm_map, mem_sphere_zero_iff_norm.mp x.property, one_mul] }
  (quatEquiv.symm.trans M).trans quatEquiv
private def rightRotation (x : RoundLink) : Euc 4 ≃ₗᵢ[ℝ] Euc 4 :=
  let M : Quat ≃ₗᵢ[ℝ] Quat :=
    { (asUnit x).mulRightLinearEquiv ℝ with
      norm_map' := fun y => by
        change ‖y * quatEquiv.symm x.val‖ = ‖y‖
        rw [norm_mul, quatEquiv.symm.norm_map, mem_sphere_zero_iff_norm.mp x.property, mul_one] }
  (quatEquiv.symm.trans M).trans quatEquiv

private theorem invariant_sphere_measure (μ ν : Measure RoundLink) [IsFiniteMeasure μ]
    [IsProbabilityMeasure ν]
    (hμ : ∀ O : Euc 4 ≃ₗᵢ[ℝ] Euc 4, MeasurePreserving (sphereMap O) μ μ)
    (hν : ∀ O : Euc 4 ≃ₗᵢ[ℝ] Euc 4, MeasurePreserving (sphereMap O) ν ν) :
    μ = μ univ • ν := by
  let m (z : RoundLink × RoundLink) := sphereMap (leftRotation z.1) z.2
  have hm : Continuous m := by
    apply Continuous.subtype_mk
    change Continuous (fun z : RoundLink × RoundLink =>
      quatEquiv ((quatEquiv.symm z.1.val) * (quatEquiv.symm z.2.val)))
    fun_prop
  ext A hA
  have hmA := hm.measurable hA
  have hleft (x : RoundLink) : ν (Prod.mk x ⁻¹' (m ⁻¹' A)) = ν A :=
    (hν (leftRotation x)).measure_preimage hA.nullMeasurableSet
  have hright (y : RoundLink) : μ ((fun x => (x,y)) ⁻¹' (m ⁻¹' A)) = μ A :=
    (hμ (rightRotation y)).measure_preimage hA.nullMeasurableSet
  have h := (Measure.prod_apply (μ := μ) (ν := ν) hmA).symm.trans
    (Measure.prod_apply_symm (μ := μ) (ν := ν) hmA)
  simpa [hleft,hright,mul_comm,Measure.smul_apply] using h.symm

/-- A probability on the unit three-sphere preserved by all orthogonal maps is the
normalized angular part of Euclidean volume. -/
theorem eq_toSphere_of_invariant (μ : Measure RoundLink) [IsFiniteMeasure μ]
    (hμ : ∀ O : Euc 4 ≃ₗᵢ[ℝ] Euc 4, MeasurePreserving (sphereMap O) μ μ) :
    μ = μ univ • (((volume : Measure (Euc 4)).toSphere univ)⁻¹ •
      (volume : Measure (Euc 4)).toSphere) := by
  let A := (volume : Measure (Euc 4)).toSphere
  let : NeZero A := ⟨Measure.toSphere_ne_zero _⟩
  exact invariant_sphere_measure μ ((A univ)⁻¹ • A) hμ
    (fun O => (measurePreserving_sphereMap_toSphere O).smul_measure _)

end BryantBlueprint.SphericalEnd
