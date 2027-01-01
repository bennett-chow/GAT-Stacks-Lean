import IndexTheory.Index.NativeSphereHopfCharts
import IndexTheory.Index.ComplexConvexScalarPullback
import Mathlib.Tactic.Linter

/-! The actual phase-normalized section has a varying positive scale.
Compute that scale and retain it in the local relative-class calculation. -/

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.HopfProjectiveLineSectionCoordinate

open Set Topology DifferentialGeometry.Topology
open IndexTheory.Donaldson
open HopfProjectiveLineClass ComplexLocalThomClass

theorem localChart_mem_first (z : ℂ) :
    localChart z ∈ ComplexHopfAtlas.chartDomain firstCoordinate := by
  rw [show localChart z = localInclusion z from rfl, ← firstChartHomeomorph_symm_coe]
  exact (firstChartHomeomorph.symm z).property

def phaseSection : C(ℂ, ComplexProjectiveLink.UnitSphere (ℂ × ℂ)) :=
  ⟨fun z => ComplexHopfAtlas.localSection firstCoordinate (localChart z),
    (ComplexHopfAtlas.continuousOn_localSection firstCoordinate).comp_continuous
      localChart.continuous localChart_mem_first⟩

def positiveScale : C(ℂ, ℂ) :=
  ⟨fun z => firstCoordinate (phaseSection z).val,
    firstCoordinate.continuous.comp (continuous_subtype_val.comp phaseSection.continuous)⟩

theorem positiveScale_re (z : ℂ) : 0 < (positiveScale z).re := by
  obtain ⟨he, hp⟩ := ComplexHopfAtlas.localSection_coordinate_pos
    firstCoordinate (localChart z) (localChart_mem_first z)
  change 0 < (firstCoordinate (ComplexHopfAtlas.localSection firstCoordinate (localChart z))).re
  rw [he, Complex.ofReal_re]
  exact hp

theorem positiveScale_ne_zero (z : ℂ) : positiveScale z ≠ 0 := by
  intro h
  have hp := positiveScale_re z
  rw [h, Complex.zero_re] at hp
  exact (lt_irrefl 0) hp

theorem second_coordinate (z : ℂ) :
    secondCoordinate (phaseSection z).val = positiveScale z * z := by
  have he := HopfHyperplane.affineRepresentative_eq_of_mk_eq
    firstCoordinate ⟨localChart z, localChart_mem_first z⟩
    ((1, z) : ℂ × ℂ) (by simp) rfl rfl
  have hs := congrArg secondCoordinate he
  change (positiveScale z)⁻¹ * secondCoordinate (phaseSection z).val = z at hs
  calc
    secondCoordinate (phaseSection z).val =
        positiveScale z * ((positiveScale z)⁻¹ * secondCoordinate (phaseSection z).val) := by
      rw [← mul_assoc, mul_inv_cancel₀ (positiveScale_ne_zero z), one_mul]
    _ = positiveScale z * z := congrArg (fun w => positiveScale z * w) hs

def scalarSection : C(ℂ, ℂ) :=
  ⟨fun z => secondCoordinate (phaseSection z).val,
    secondCoordinate.continuous.comp (continuous_subtype_val.comp phaseSection.continuous)⟩

theorem scalarSection_eq : scalarSection = positiveScale * ContinuousMap.id ℂ :=
  ContinuousMap.ext second_coordinate

theorem scalarSection_mapsTo : MapsTo scalarSection puncturedPlane puncturedPlane := by
  intro z hz
  change secondCoordinate (phaseSection z).val ≠ 0
  rw [second_coordinate]
  exact mul_ne_zero (positiveScale_ne_zero z) hz

theorem positiveHalfPlane_convex : Convex ℝ {z : ℂ | 0 < z.re} := by
  rw [convex_iff_add_mem]
  intro x hx y hy a b ha hb hab
  change 0 < (a • x + b • y).re
  simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
  change 0 < x.re at hx
  change 0 < y.re at hy
  by_cases ha0 : a = 0
  · have hb1 : b = 1 := by simpa [ha0] using hab
    simpa [ha0, hb1] using hy
  · exact add_pos_of_pos_of_nonneg
      (mul_pos (lt_of_le_of_ne ha (Ne.symm ha0)) hx) (mul_nonneg hb hy.le)

/-- The whole normalized relative class is unchanged by the actual varying
positive scalar in the genuine projective section coordinate. -/
theorem scalarSection_normalized :
    integralRelativeCohomologyMap 2 scalarSection scalarSection_mapsTo normalizedClass =
      normalizedClass := by
  have h := ComplexConvexScalarPullback.normalized_invariant puncturedPlane
    (ContinuousMap.id ℂ) (fun _ hz => hz) positiveScale
    {z : ℂ | 0 < z.re} positiveHalfPlane_convex (by simp)
    positiveScale_re 1 (by simp)
  simpa only [scalarSection_eq, integralRelativeCohomologyMap_id, LinearMap.id_apply] using h

end IndexTheory.Index.HopfProjectiveLineSectionCoordinate

#lint- only unusedArguments simpNF checkType synTaut
