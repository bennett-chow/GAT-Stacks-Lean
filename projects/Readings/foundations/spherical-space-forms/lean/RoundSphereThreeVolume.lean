/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/

/-
The first notice applies to the book's original additions. The adapted
portions retain their upstream copyright and Apache-2.0 license.
Adapted portions: Copyright 2026 The DifferentialGeometry contributors.
The upstream source is distributed under the Apache License, Version 2.0,
reproduced below. The spherical graph, area formula and hemisphere arguments
are adapted from
GraphParametrization.lean, Area.lean and TotalArea.lean by Ziyang Qin and
the DifferentialGeometry contributors (Geometry/Metric/Sphere/Round,
revision 10ddf1ae376ca4679fbeca5631e37de9f1a32342).
This version handles the three-dimensional graph, its radial integral and
the null equator of the unit sphere in real four-space.
-/
import DifferentialGeometry.Geometry.Metric.Sphere.Round.Metric
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.AreaFormula
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Euclidean
import DifferentialGeometry.Topology.Manifold.SphereDirection
import DifferentialGeometry.Geometry.Metric.LinearAlgebra.NormalFixedVector
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # Riemannian volume of the round unit three-sphere

We parametrize either open hemisphere by orthogonal projection onto the unit
three-ball. Its density relative to Euclidean volume is
`1 / sqrt (1 - ‖y‖^2)`. The equator is the smooth image of a Lebesgue-null
sphere in this three-dimensional parameter space.
-/

set_option autoImplicit false
noncomputable section

open Bundle Manifold Metric Set Module MeasureTheory
open DifferentialGeometry.Integral.Measure (paramDensity paramGramMatrix paramGramMatrix_apply
  modelHaar riemannianVolumeMeasure)
open scoped Manifold ContDiff RealInnerProductSpace ENNReal Topology Matrix

namespace DifferentialGeometry.Geometry.RoundSphereThree

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "E3" => EuclideanSpace ℝ (Fin 3)

private instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩
private instance : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩

variable {v : E4}

private local instance : MeasurableSpace E3 := borel E3
private local instance : BorelSpace E3 := ⟨rfl⟩

private local instance : MeasurableSpace (sphere (0 : E4) 1) := borel _
private local instance : BorelSpace (sphere (0 : E4) 1) := ⟨rfl⟩

local notation "sphereVolume" =>
  riemannianVolumeMeasure (I := 𝓡 3) (M := sphere (0 : E4) 1)
    (roundMetric (E := E4) (n := 3))

/-! ## The hemisphere as a graph over a three-ball -/

private noncomputable def sphereGraphMap (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) (y : E3) : E4 :=
  (R y : E4) + Real.sqrt (1 - ‖y‖ ^ 2) • v

private noncomputable def sphereGraphCLM (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) : E3 →L[ℝ] E4 :=
  (Submodule.subtypeL (ℝ ∙ v)ᗮ).comp R.toContinuousLinearMap

private theorem sphereGraphMap_inner_base (hv : ‖v‖ = 1) (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) (y : E3) :
    ⟪sphereGraphMap R y, v⟫ = Real.sqrt (1 - ‖y‖ ^ 2) := by
  have h0 : ⟪(R y : E4), v⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp (R y).property
  rw [sphereGraphMap, inner_add_left, h0, zero_add, real_inner_smul_left,
    real_inner_self_eq_norm_mul_norm, hv]
  ring

private theorem sphereGraphMap_norm_sq (hv : ‖v‖ = 1) (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ)
    (y : E3) (hy : ‖y‖ ≤ 1) : ‖sphereGraphMap R y‖ ^ 2 = 1 := by
  have h0 : ⟪(R y : E4), v⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp (R y).property
  have hnorm : ‖(R y : E4)‖ = ‖y‖ := by
    rw [Submodule.norm_coe, R.norm_map]
  have h1 : 0 ≤ 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  have horth : ⟪(R y : E4), Real.sqrt (1 - ‖y‖ ^ 2) • v⟫ = 0 := by
    rw [real_inner_smul_right, h0, mul_zero]
  have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (R y : E4)
    (Real.sqrt (1 - ‖y‖ ^ 2) • v) horth
  have h3 : ‖(R y : E4) + Real.sqrt (1 - ‖y‖ ^ 2) • v‖ ^ 2 =
      ‖(R y : E4)‖ ^ 2 + ‖Real.sqrt (1 - ‖y‖ ^ 2) • v‖ ^ 2 := by nlinarith [h2]
  rw [sphereGraphMap, h3, hnorm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    hv, mul_one, Real.sq_sqrt h1]
  ring

private theorem hasFDerivAt_sphereGraphMap (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ)
    {y : E3} (hy : ‖y‖ < 1) :
    HasFDerivAt (sphereGraphMap (v := v) R)
      (sphereGraphCLM (v := v) R +
        (((1 / (2 * Real.sqrt (1 - ‖y‖ ^ 2))) • (-(2 • innerSL ℝ y))).smulRight v)) y := by
  have h1 : ‖y‖ ^ 2 < 1 := by nlinarith [hy, norm_nonneg y]
  have hne : 1 - ‖y‖ ^ 2 ≠ 0 := by nlinarith
  have hbase : HasFDerivAt (fun y : E3 => 1 - ‖y‖ ^ 2) (-(2 • innerSL ℝ y)) y :=
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_sub 1
  have hsqrt := hbase.sqrt hne
  have hsmul : HasFDerivAt (fun y : E3 => Real.sqrt (1 - ‖y‖ ^ 2) • v)
      (((1 / (2 * Real.sqrt (1 - ‖y‖ ^ 2))) • (-(2 • innerSL ℝ y))).smulRight v) y :=
    hsqrt.smul_const v
  exact (ContinuousLinearMap.hasFDerivAt (sphereGraphCLM (v := v) R)).add hsmul

private theorem fderiv_sphereGraphMap_apply (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ)
    {y : E3} (hy : ‖y‖ < 1) (z : E3) :
    fderiv ℝ (sphereGraphMap (v := v) R) y z =
      (R z : E4) + (-(⟪y, z⟫ / Real.sqrt (1 - ‖y‖ ^ 2))) • v := by
  rw [(hasFDerivAt_sphereGraphMap (v := v) R hy).fderiv]
  have hφpos : 0 < Real.sqrt (1 - ‖y‖ ^ 2) :=
    Real.sqrt_pos.mpr (by nlinarith [norm_nonneg y])
  have hscalar : (1 / (2 * Real.sqrt (1 - ‖y‖ ^ 2))) • (-(2 • ⟪y, z⟫)) =
      -(⟪y, z⟫ / Real.sqrt (1 - ‖y‖ ^ 2)) := by
    rw [smul_eq_mul, nsmul_eq_mul]
    field_simp
    ring
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, neg_apply,
    sphereGraphCLM, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    innerSL_apply_apply]
  change (R z : E4) + ((1 / (2 * Real.sqrt (1 - ‖y‖ ^ 2))) • (-(2 • ⟪y, z⟫))) • v =
    (R z : E4) + (-(⟪y, z⟫ / Real.sqrt (1 - ‖y‖ ^ 2))) • v
  rw [hscalar]

private noncomputable def chartBasis : Module.Basis (Fin 3) ℝ E3 :=
  (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E3).reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)))

private noncomputable def sphereGraphGram : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => ⟪(chartBasis i : E3), (chartBasis j : E3)⟫

private theorem inner_fderiv_sphereGraphMap (hv : ‖v‖ = 1) (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ)
    {y : E3} (hy : ‖y‖ < 1) (z z' : E3) :
    ⟪fderiv ℝ (sphereGraphMap (v := v) R) y z,
        fderiv ℝ (sphereGraphMap (v := v) R) y z'⟫ =
      ⟪z, z'⟫ + (⟪y, z⟫ * ⟪y, z'⟫) / (1 - ‖y‖ ^ 2) := by
  have h0z : ⟪(R z : E4), v⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp (R z).property
  have h1z : ⟪v, (R z : E4)⟫ = 0 := by rw [real_inner_comm, h0z]
  have h0z' : ⟪(R z' : E4), v⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp (R z').property
  have h1z' : ⟪v, (R z' : E4)⟫ = 0 := by rw [real_inner_comm, h0z']
  have hRR : ⟪(R z : E4), (R z' : E4)⟫ = ⟪z, z'⟫ := by
    rw [← Submodule.coe_inner (𝕜 := ℝ) (W := (ℝ ∙ v)ᗮ) (R z) (R z')]
    exact R.inner_map_map z z'
  rw [fderiv_sphereGraphMap_apply (v := v) R hy z,
    fderiv_sphereGraphMap_apply (v := v) R hy z']
  have hsq : 0 ≤ 1 - ‖y‖ ^ 2 := by nlinarith [hy, norm_nonneg y]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    h0z, h1z', hRR, real_inner_self_eq_norm_mul_norm, hv, mul_one, mul_zero,
    zero_add]
  rw [div_eq_mul_inv]
  field_simp
  rw [Real.sq_sqrt hsq]
  ring

/-- The matrix determinant lemma in the form used for the graph metric. -/
private theorem determinant_rank_one (B : Matrix (Fin 3) (Fin 3) ℝ)
    (c : Fin 3 → ℝ) (k : ℝ) :
    (B + k • Matrix.vecMulVec (Bᵀ *ᵥ c) (Bᵀ *ᵥ c)).det =
      B.det * (1 + k * (dotProduct c (B *ᵥ c))) := by
  have hf : (1 + Matrix.vecMulVec (k • (Bᵀ *ᵥ c)) c) * B =
      B + k • Matrix.vecMulVec (Bᵀ *ᵥ c) (Bᵀ *ᵥ c) := by
    rw [add_mul, one_mul, Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose,
      Matrix.smul_vecMulVec]
  rw [← hf, Matrix.det_mul, Matrix.vecMulVec_eq Unit,
    Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct_smul]
  rw [smul_eq_mul, Matrix.mulVec_transpose, dotProduct_comm c, ← Matrix.dotProduct_mulVec]
  ring

private def graphDomain : TopologicalSpace.Opens E3 := ⟨ball (0 : E3) 1, isOpen_ball⟩

private theorem mem_graphDomain_iff {y : E3} : y ∈ graphDomain ↔ y ∈ ball (0 : E3) 1 := Iff.rfl

private noncomputable def sphereGraphParametrization (hv : ‖v‖ = 1)
    (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) : E3 → sphere (0 : E4) 1 :=
  fun y => by
    classical
    exact if hy : y ∈ ball (0 : E3) 1 then
      ⟨sphereGraphMap R y, by
        rw [mem_sphere_zero_iff_norm]
        have hle : ‖y‖ ≤ 1 := le_of_lt (mem_ball_zero_iff.mp hy)
        have h := sphereGraphMap_norm_sq hv R y hle
        nlinarith [norm_nonneg (sphereGraphMap R y)]⟩
    else ⟨v, mem_sphere_zero_iff_norm.mpr hv⟩

private theorem coe_sphereGraphParametrization (hv : ‖v‖ = 1) (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ)
    {y : E3} (hy : y ∈ ball (0 : E3) 1) :
    (sphereGraphParametrization hv R y : E4) = sphereGraphMap R y := by
  rw [sphereGraphParametrization, dite_eq_left hy]

private theorem contDiffAt_sphereGraphMap (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ)
    {y : E3} (hy : ‖y‖ < 1) :
    ContDiffAt ℝ ∞ (sphereGraphMap (v := v) R) y := by
  have hpos : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  have hR : ContDiffAt ℝ ∞ (fun z : E3 => (R z : E4)) y :=
    ((Submodule.subtypeL (ℝ ∙ v)ᗮ).contDiff.comp R.contDiff).contDiffAt
  have hsq : ContDiffAt ℝ ∞ (fun z : E3 => ‖z‖ ^ 2) y := (contDiff_norm_sq ℝ).contDiffAt
  have hsub : ContDiffAt ℝ ∞ (fun z : E3 => 1 - ‖z‖ ^ 2) y := contDiffAt_const.sub hsq
  have hsqrt : ContDiffAt ℝ ∞ (fun z : E3 => Real.sqrt (1 - ‖z‖ ^ 2)) y :=
    hsub.sqrt (by positivity)
  have hsmul : ContDiffAt ℝ ∞ (fun z : E3 => Real.sqrt (1 - ‖z‖ ^ 2) • v) y :=
    hsqrt.smul contDiffAt_const
  exact hR.add hsmul

private theorem sphereGraphMap_mem_sphere (hv : ‖v‖ = 1) (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ)
    {y : E3} (hy : ‖y‖ < 1) :
    sphereGraphMap (v := v) R y ∈ sphere (0 : E4) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hle : ‖y‖ ≤ 1 := le_of_lt hy
  have h := sphereGraphMap_norm_sq hv R y hle
  nlinarith [norm_nonneg (sphereGraphMap R y)]

private theorem contMDiff_sphereGraphMap_domain (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, E4) ∞ (fun y : graphDomain => sphereGraphMap R (y : E3)) := by
  intro y
  exact (contMDiffAt_subtype_iff (I := 𝓘(ℝ, E3)) (I' := 𝓘(ℝ, E4)) (U := graphDomain)
    (f := sphereGraphMap R)).mpr
    ((contDiffAt_sphereGraphMap R (mem_ball_zero_iff.mp (mem_graphDomain_iff.mp y.2))).contMDiffAt)

private theorem contMDiff_sphereGraphPoint_domain (hv : ‖v‖ = 1) (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) :
    ContMDiff 𝓘(ℝ, E3) (𝓡 3) ∞ (fun y : graphDomain =>
      (⟨sphereGraphMap R (y : E3),
        sphereGraphMap_mem_sphere hv R (mem_ball_zero_iff.mp (mem_graphDomain_iff.mp y.2))⟩ :
          sphere (0 : E4) 1)) :=
  ContMDiff.codRestrict_sphere (n := 3) (contMDiff_sphereGraphMap_domain (v := v) R) _

private theorem contMDiffAt_sphereGraphParametrization (hv : ‖v‖ = 1)
    (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) {y : E3} (hy : y ∈ graphDomain) :
    ContMDiffAt 𝓘(ℝ, E3) (𝓡 3) ∞ (sphereGraphParametrization hv R) y := by
  have hcod := contMDiff_sphereGraphPoint_domain hv R
  have heq : (fun z : graphDomain => sphereGraphParametrization hv R (z : E3)) =
      fun z : graphDomain =>
        (⟨sphereGraphMap R (z : E3), sphereGraphMap_mem_sphere hv R
          (mem_ball_zero_iff.mp (mem_graphDomain_iff.mp z.2))⟩ : sphere (0 : E4) 1) := by
    funext z
    rw [sphereGraphParametrization, dite_eq_left (mem_graphDomain_iff.mp z.2)]
  have hsub : ContMDiffAt 𝓘(ℝ, E3) (𝓡 3) ∞
      (fun z : graphDomain => sphereGraphParametrization hv R (z : E3)) ⟨y, hy⟩ := by
    rw [heq]
    exact hcod ⟨y, hy⟩
  exact (contMDiffAt_subtype_iff (I := 𝓘(ℝ, E3)) (I' := 𝓡 3) (U := graphDomain)
    (f := sphereGraphParametrization hv R) (x := ⟨y, hy⟩)).mp hsub

private theorem contMDiffOn_sphereGraphParametrization (hv : ‖v‖ = 1)
    (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) :
    ContMDiffOn 𝓘(ℝ, E3) (𝓡 3) 1 (sphereGraphParametrization hv R)
      (ball (0 : E3) 1) :=
  fun y hy => ((contMDiffAt_sphereGraphParametrization hv R hy).contMDiffWithinAt).of_le (by simp)

private theorem sphereGraphParametrization_injOn (hv : ‖v‖ = 1) (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) :
    Set.InjOn (sphereGraphParametrization hv R) (ball (0 : E3) 1) := by
  intro y hy y' hy' h
  have hcoe := congrArg (fun w : sphere (0 : E4) 1 => (w : E4)) h
  simp only [coe_sphereGraphParametrization hv R hy,
    coe_sphereGraphParametrization hv R hy'] at hcoe
  have hsq : Real.sqrt (1 - ‖y‖ ^ 2) = Real.sqrt (1 - ‖y'‖ ^ 2) := by
    have := congrArg (fun w : E4 => ⟪w, v⟫) hcoe
    simpa only [sphereGraphMap_inner_base hv R y, sphereGraphMap_inner_base hv R y'] using this
  have hnorm : ‖y‖ = ‖y'‖ := by
    have hle : ‖y‖ ≤ 1 := le_of_lt (mem_ball_zero_iff.mp hy)
    have hle' : ‖y'‖ ≤ 1 := le_of_lt (mem_ball_zero_iff.mp hy')
    have h1 : 1 - ‖y‖ ^ 2 = 1 - ‖y'‖ ^ 2 := by
      refine (Real.sqrt_inj ?_ ?_).mp hsq <;> nlinarith [norm_nonneg y, norm_nonneg y', hle, hle']
    have h2 : ‖y‖ ^ 2 = ‖y'‖ ^ 2 := by linarith
    nlinarith [norm_nonneg y, norm_nonneg y']
  have hR : (R y : E4) = (R y' : E4) := by
    have h4 : (R y : E4) + Real.sqrt (1 - ‖y‖ ^ 2) • v =
        (R y' : E4) + Real.sqrt (1 - ‖y'‖ ^ 2) • v := hcoe
    rw [hsq] at h4
    exact add_right_cancel h4
  have hRy : R y = R y' := Subtype.ext hR
  exact R.injective hRy

private theorem dIncl_mfderiv_sphereGraphParametrization (hv : ‖v‖ = 1)
    (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) {y : E3} (hy : ‖y‖ < 1) (z : E3) :
    dIncl (n := 3) (sphereGraphParametrization hv R y)
        (mfderiv 𝓘(ℝ, E3) (𝓡 3) (sphereGraphParametrization hv R) y z) =
      fderiv ℝ (sphereGraphMap (v := v) R) y z := by
  have hyU : y ∈ graphDomain := mem_graphDomain_iff.mpr (mem_ball_zero_iff.mpr hy)
  have hdiffΨ : MDifferentiableAt 𝓘(ℝ, E3) (𝓡 3) (sphereGraphParametrization hv R) y :=
    (contMDiffAt_sphereGraphParametrization hv R hyU).mdifferentiableAt
      (by decide : (∞ : ℕ∞ω) ≠ 0)
  have hdiffι : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E4) ((↑) : sphere (0 : E4) 1 → E4)
      (sphereGraphParametrization hv R y) :=
    (contMDiff_coe_sphere (n := 3)).contMDiffAt.mdifferentiableAt
      (by decide : (∞ : ℕ∞ω) ≠ 0)
  have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, E3)) (I' := 𝓡 3) (I'' := 𝓘(ℝ, E4))
    (f := sphereGraphParametrization hv R) (g := ((↑) : sphere (0 : E4) 1 → E4))
    y hdiffι hdiffΨ z
  have hcoe : ((↑) : sphere (0 : E4) 1 → E4) ∘ sphereGraphParametrization hv R
      =ᶠ[𝓝 y] sphereGraphMap (v := v) R := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hy)] with w hw
    exact coe_sphereGraphParametrization hv R hw
  rw [mfderiv_eq_fderiv, hcoe.fderiv_eq] at hcomp
  have hkey : dIncl (n := 3) (sphereGraphParametrization hv R y)
      (mfderiv 𝓘(ℝ, E3) (𝓡 3) (sphereGraphParametrization hv R) y z) =
      mfderiv (𝓡 3) 𝓘(ℝ, E4) ((↑) : sphere (0 : E4) 1 → E4)
        (sphereGraphParametrization hv R y)
        (mfderiv 𝓘(ℝ, E3) (𝓡 3) (sphereGraphParametrization hv R) y z) := by
    with_unfolding_all rfl
  exact hkey.trans hcomp.symm

private noncomputable def graphBasisIndex : Fin (Module.finrank ℝ E3) ≃ Fin 3 :=
  finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))

private theorem chartBasis_apply_index (i : Fin 3) :
    chartBasis i =
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E3) (graphBasisIndex.symm i) := by
  rw [chartBasis, graphBasisIndex, Basis.reindex_apply]

private theorem paramGramMatrix_roundMetric_sphereGraphParametrization (hv : ‖v‖ = 1)
    (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) {y : E3} (hy : ‖y‖ < 1) :
    paramGramMatrix (I := 𝓡 3) (roundMetric (E := E4) (n := 3))
        (sphereGraphParametrization hv R) y =
      Matrix.reindex graphBasisIndex.symm graphBasisIndex.symm
        (sphereGraphGram + (1 - ‖y‖ ^ 2)⁻¹ • Matrix.vecMulVec
          (fun i => ⟪y, (chartBasis i : E3)⟫)
          (fun i => ⟪y, (chartBasis i : E3)⟫)) := by
  ext i j
  rw [paramGramMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply, roundMetric_inner,
    dIncl_mfderiv_sphereGraphParametrization hv R hy,
    dIncl_mfderiv_sphereGraphParametrization hv R hy]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, sphereGraphGram,
    Matrix.of_apply, chartBasis_apply_index, Equiv.apply_symm_apply]
  rw [inner_fderiv_sphereGraphMap hv R hy, div_eq_mul_inv]
  ring

/-- The rank-one correction to the Euclidean metric contributes the factor
`1 / sqrt (1 - ‖y‖²)` to its volume density. -/
private theorem paramDensity_roundMetric_sphereGraphParametrization (hv : ‖v‖ = 1)
    (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) {y : E3} (hy : ‖y‖ < 1) :
    paramDensity (I := 𝓡 3) (roundMetric (E := E4) (n := 3))
        (sphereGraphParametrization hv R) y =
      Real.sqrt sphereGraphGram.det * Real.sqrt ((1 - ‖y‖ ^ 2)⁻¹) := by
  let b := chartBasis
  let c := b.repr y
  have hw : (fun i : Fin 3 => ⟪y, (chartBasis i : E3)⟫) = sphereGraphGramᵀ *ᵥ c := by
    funext i
    change ⟪y, b i⟫ = ∑ j, sphereGraphGram j i * c j
    conv_lhs => rw [← b.sum_repr y]
    simp only [sum_inner, real_inner_smul_left]
    exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  have hc : c ⬝ᵥ (sphereGraphGram *ᵥ c) = ‖y‖ ^ 2 := by
    have hw' : sphereGraphGram *ᵥ c = fun i => ⟪y, b i⟫ := by
      have hs : sphereGraphGram = sphereGraphGramᵀ := by
        ext i j
        exact real_inner_comm (b j) (b i)
      rw [hs]
      exact hw.symm
    rw [hw', ← real_inner_self_eq_norm_sq y]
    change ∑ i, c i * ⟪y, b i⟫ = ⟪y, y⟫
    calc ∑ i, c i * ⟪y, b i⟫ = ⟪y, ∑ i, c i • b i⟫ := by
          rw [inner_sum]; simp only [real_inner_smul_right]
      _ = ⟪y, y⟫ := congrArg (fun z : E3 => ⟪y, z⟫) (b.sum_repr y)
  have hk : 1 + (1 - ‖y‖ ^ 2)⁻¹ * ‖y‖ ^ 2 = (1 - ‖y‖ ^ 2)⁻¹ := by
    have hne : 1 - ‖y‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg y]
    field_simp
    ring
  rw [paramDensity, paramGramMatrix_roundMetric_sphereGraphParametrization hv R hy,
    Matrix.det_reindex_self, hw, determinant_rank_one, hc, hk]
  exact Real.sqrt_mul' _ (inv_nonneg.mpr (by nlinarith [norm_nonneg y]))

private theorem sphereGraphGram_eq_reindex_chartModelBasis :
    sphereGraphGram = Matrix.reindex graphBasisIndex graphBasisIndex
      (Matrix.of fun i j =>
        ⟪(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E3 i : E3),
          (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E3 j : E3)⟫) := by
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, sphereGraphGram, Matrix.of_apply,
    Matrix.of_apply, chartBasis_apply_index, chartBasis_apply_index]

private theorem volume_eq_smul_modelHaar :
    (volume : Measure E3) =
      ENNReal.ofReal (Real.sqrt sphereGraphGram.det) • modelHaar (E := E3) := by
  have hdet : (Matrix.det (Matrix.of fun i j =>
      ⟪(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E3 i : E3),
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E3 j : E3)⟫)) =
      sphereGraphGram.det := by
    rw [sphereGraphGram_eq_reindex_chartModelBasis, Matrix.det_reindex_self]
  have h := DifferentialGeometry.Integral.Measure.addHaar_withDensity_sqrt_det_gramMatrix_eq_volume
    (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E3)
  rw [← h, modelHaar, withDensity_const, hdet]

private theorem riemannianVolumeMeasure_roundMetric_sphereGraphParametrization_image_eq
    (hv : ‖v‖ = 1)
    (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) :
    riemannianVolumeMeasure (I := 𝓡 3) (M := sphere (0 : E4) 1)
        (roundMetric (E := E4) (n := 3)) (sphereGraphParametrization hv R '' ball (0 : E3) 1) =
      ∫⁻ y in ball (0 : E3) 1, ENNReal.ofReal (Real.sqrt ((1 - ‖y‖ ^ 2)⁻¹))
        ∂(volume : Measure E3) := by
  rw [DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_image_eq
    (I := 𝓡 3) (M := sphere (0 : E4) 1)
    (roundMetric (E := E4) (n := 3)) isOpen_ball measurableSet_ball (Subset.rfl)
    (contMDiffOn_sphereGraphParametrization hv R) (sphereGraphParametrization_injOn hv R)]
  calc ∫⁻ y in ball (0 : E3) 1,
        ENNReal.ofReal (paramDensity (I := 𝓡 3) (roundMetric (E := E4) (n := 3))
          (sphereGraphParametrization hv R) y) ∂modelHaar (E := E3)
      = ∫⁻ y in ball (0 : E3) 1, ENNReal.ofReal (Real.sqrt sphereGraphGram.det) *
          ENNReal.ofReal (Real.sqrt ((1 - ‖y‖ ^ 2)⁻¹)) ∂modelHaar (E := E3) := by
        refine setLIntegral_congr_fun measurableSet_ball fun y hy => ?_
        rw [paramDensity_roundMetric_sphereGraphParametrization hv R (mem_ball_zero_iff.mp hy),
          ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    _ = ENNReal.ofReal (Real.sqrt sphereGraphGram.det) *
          ∫⁻ y in ball (0 : E3) 1, ENNReal.ofReal (Real.sqrt ((1 - ‖y‖ ^ 2)⁻¹))
            ∂modelHaar (E := E3) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ∫⁻ y in ball (0 : E3) 1, ENNReal.ofReal (Real.sqrt ((1 - ‖y‖ ^ 2)⁻¹))
          ∂(volume : Measure E3) := by
        rw [volume_eq_smul_modelHaar, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]

/-! ## Integration of the radial density

In polar coordinates the three-ball contributes the radial weight `r²`.
Substituting `r = sin θ` turns the radial integral into the integral of
`sin² θ` from zero to `π / 2`.
-/

private theorem integral_Ioi_tangentDensity :
    ∫ y in Ioi (0 : ℝ), y ^ 2 * Real.sqrt ((1 - y ^ 2)⁻¹) = Real.pi / 4 := by
  have hderiv : ∀ x ∈ Ioo (min (0 : ℝ) (Real.pi / 2)) (max (0 : ℝ) (Real.pi / 2)),
      HasDerivAt Real.sin (Real.cos x) x := fun x _ => Real.hasDerivAt_sin x
  have hcos : ∀ x ∈ Ioo (min (0 : ℝ) (Real.pi / 2)) (max (0 : ℝ) (Real.pi / 2)),
      0 ≤ Real.cos x := by
    intro x hx
    rw [min_eq_left (by positivity : (0 : ℝ) ≤ Real.pi / 2),
      max_eq_right (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hx
    exact (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩).le
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := (0 : ℝ)) (b := Real.pi / 2) (f := Real.sin) (f' := Real.cos)
    (g := fun u : ℝ => u ^ 2 * Real.sqrt ((1 - u ^ 2)⁻¹))
    Real.continuous_sin.continuousOn hderiv hcos
  have hleft : ∫ x in (0 : ℝ)..Real.pi / 2,
        ((fun u : ℝ => u ^ 2 * Real.sqrt ((1 - u ^ 2)⁻¹)) ∘ Real.sin) x * Real.cos x =
      ∫ x in (0 : ℝ)..Real.pi / 2, Real.sin x ^ 2 := by
    refine intervalIntegral.integral_congr_ae ?_
    have hnull : ∀ᵐ x : ℝ, x ≠ Real.pi / 2 := by
      rw [MeasureTheory.ae_iff]
      simp
    filter_upwards [hnull] with x hxne hxI
    simp only [Function.comp_apply]
    rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hxI
    have hx0 : 0 < x := hxI.1
    have hxlt : x < Real.pi / 2 := lt_of_le_of_ne hxI.2 hxne
    have hpos : 0 < Real.cos x :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hx0, Real.pi_pos], hxlt⟩
    have hsq : 1 - Real.sin x ^ 2 = Real.cos x ^ 2 := by
      have := Real.sin_sq_add_cos_sq x
      linarith
    rw [hsq, Real.sqrt_inv, Real.sqrt_sq_eq_abs, abs_of_pos hpos]
    field_simp
  rw [hleft, integral_sin_sq, Real.cos_zero, Real.cos_pi_div_two, Real.sin_zero,
    Real.sin_pi_div_two] at hsub
  have hIoi : ∫ y in Ioi (0 : ℝ), y ^ 2 * Real.sqrt ((1 - y ^ 2)⁻¹) =
      ∫ y in (0 : ℝ)..1, y ^ 2 * Real.sqrt ((1 - y ^ 2)⁻¹) := by
    rw [intervalIntegral.integral_of_le (f := fun y : ℝ => y ^ 2 * Real.sqrt ((1 - y ^ 2)⁻¹))
        (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)]
    rw [← MeasureTheory.integral_indicator measurableSet_Ioc,
      ← MeasureTheory.integral_indicator measurableSet_Ioi]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem hy]
      by_cases hy1 : y ∈ Ioc (0 : ℝ) 1
      · rw [Set.indicator_of_mem hy1]
      · rw [Set.indicator_of_notMem hy1]
        have hge : 1 ≤ y := le_of_not_gt fun hlt => hy1 ⟨hy, hlt.le⟩
        have hneg : 1 - y ^ 2 ≤ 0 := by nlinarith
        rw [Real.sqrt_eq_zero_of_nonpos (inv_nonpos.mpr hneg), mul_zero]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem]
      intro hmem
      exact hy (Ioc_subset_Ioi_self hmem)
  rw [hIoi, ← hsub]
  ring

private noncomputable def tangentProfile : ℝ → ℝ :=
  fun r => if r < 1 then Real.sqrt ((1 - r ^ 2)⁻¹) else 0

private theorem tangentProfile_apply_of_lt {r : ℝ} (hr : r < 1) :
    tangentProfile r = Real.sqrt ((1 - r ^ 2)⁻¹) := ite_eq_left hr

private theorem tangentProfile_apply_of_ge {r : ℝ} (hr : 1 ≤ r) : tangentProfile r = 0 :=
  ite_eq_right (not_lt.mpr hr)

private theorem tangentProfile_mul_eq (r : ℝ) :
    r ^ 2 * tangentProfile r = r ^ 2 * Real.sqrt ((1 - r ^ 2)⁻¹) := by
  by_cases h : r < 1
  · rw [tangentProfile_apply_of_lt h]
  · rw [tangentProfile_apply_of_ge (le_of_not_gt h)]
    rcases eq_or_lt_of_le (le_of_not_gt h) with h1 | h1
    · rw [← h1]
      simp
    · have hneg : (1 - r ^ 2)⁻¹ ≤ 0 := inv_nonpos.mpr (by nlinarith)
      rw [Real.sqrt_eq_zero_of_nonpos hneg, mul_zero]

private theorem tangentProfile_nonneg (r : ℝ) : 0 ≤ tangentProfile r := by
  by_cases h : r < 1
  · rw [tangentProfile_apply_of_lt h]
    exact Real.sqrt_nonneg _
  · rw [tangentProfile_apply_of_ge (le_of_not_gt h)]

private theorem tangentProfile_measurable : Measurable tangentProfile := by
  refine Measurable.ite measurableSet_Iio ?_ measurable_const
  fun_prop

private theorem integral_tangentProfile :
    ∫ y in Ioi (0 : ℝ), y ^ 2 * tangentProfile y = Real.pi / 4 := by
  rw [funext tangentProfile_mul_eq]
  exact integral_Ioi_tangentDensity

private theorem integral_tangentProfile_norm :
    ∫ y : E3, tangentProfile ‖y‖ ∂(volume : Measure E3) = Real.pi ^ 2 := by
  rw [MeasureTheory.integral_fun_norm_addHaar (volume : Measure E3) tangentProfile]
  have hball : (volume : Measure E3).real (ball (0 : E3) 1) = Real.pi * 4 / 3 := by
    rw [Measure.real_def, InnerProductSpace.volume_ball_of_dim_odd
      (k := 1) (by simp : finrank ℝ E3 = 2 * 1 + 1) (0 : E3) 1]
    norm_num [ENNReal.toReal_ofReal (show 0 ≤ Real.pi * 4 / 3 by positivity)]
  rw [hball, finrank_euclideanSpace_fin]
  change (3 : ℕ) • ((Real.pi * 4 / 3) • (∫ y in Ioi (0 : ℝ), y ^ 2 * tangentProfile y)) = _
  rw [integral_tangentProfile]
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  ring

private theorem lintegral_sphereGraphDensity_eq :
    ∫⁻ y in ball (0 : E3) 1, ENNReal.ofReal (Real.sqrt ((1 - ‖y‖ ^ 2)⁻¹))
        ∂(volume : Measure E3) = ENNReal.ofReal (Real.pi ^ 2) := by
  have hpoint : ∀ y : E3, (ball (0 : E3) 1).indicator
      (fun y : E3 => ENNReal.ofReal (Real.sqrt ((1 - ‖y‖ ^ 2)⁻¹))) y =
      ENNReal.ofReal (tangentProfile ‖y‖) := by
    intro y
    by_cases hy : y ∈ ball (0 : E3) 1
    · rw [Set.indicator_of_mem hy,
        tangentProfile_apply_of_lt (mem_ball_zero_iff.mp hy)]
    · have hge : 1 ≤ ‖y‖ := by
        rw [mem_ball_zero_iff, not_lt] at hy
        exact hy
      rw [Set.indicator_of_notMem hy, tangentProfile_apply_of_ge hge, ENNReal.ofReal_zero]
  have hind : (fun y : E3 => (ball (0 : E3) 1).indicator
        (fun y : E3 => ENNReal.ofReal (Real.sqrt ((1 - ‖y‖ ^ 2)⁻¹))) y) =
      fun y : E3 => ENNReal.ofReal (tangentProfile ‖y‖) := funext hpoint
  rw [← lintegral_indicator measurableSet_ball, hind]
  have hnonneg : 0 ≤ᵐ[volume] fun y : E3 => tangentProfile ‖y‖ :=
    Filter.Eventually.of_forall fun y => tangentProfile_nonneg ‖y‖
  have hmeas : AEStronglyMeasurable (fun y : E3 => tangentProfile ‖y‖) volume :=
    (tangentProfile_measurable.comp measurable_norm).aestronglyMeasurable
  have h3 := MeasureTheory.integral_eq_lintegral_of_nonneg_ae hnonneg hmeas
  rw [integral_tangentProfile_norm] at h3
  have hne : (∫⁻ y : E3, ENNReal.ofReal (tangentProfile ‖y‖) ∂(volume : Measure E3)) ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.toReal_top] at h3
    have hpos : 0 < Real.pi ^ 2 := by positivity
    linarith
  rw [← ENNReal.ofReal_toReal hne, h3]

private theorem sphereGraphParametrization_mem_image (hv : ‖v‖ = 1)
    (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) {x : sphere (0 : E4) 1} (hx : 0 < ⟪(x : E4), v⟫) :
    x ∈ sphereGraphParametrization hv R '' ball (0 : E3) 1 := by
  have hxnorm : ‖(x : E4)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  set p : E4 := (x : E4) - ⟪(x : E4), v⟫ • v with hp
  have hpv : ⟪p, v⟫ = 0 := by
    rw [hp, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_mul_norm, hv, mul_one]
    ring
  have hpmem : p ∈ (ℝ ∙ v)ᗮ := Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hpv
  set y : E3 := R.symm ⟨p, hpmem⟩ with hy
  have hRy : (R y : E4) = p := by
    have h1 : R y = (⟨p, hpmem⟩ : (ℝ ∙ v)ᗮ) := R.apply_symm_apply ⟨p, hpmem⟩
    exact congrArg Subtype.val h1
  have hynorm : ‖y‖ = ‖p‖ := by
    rw [← R.norm_map y]
    exact congrArg (fun z : E4 => ‖z‖) hRy
  have hdecomp : (x : E4) = p + ⟪(x : E4), v⟫ • v := by
    rw [hp]
    abel
  have hinner : ⟪p, ⟪(x : E4), v⟫ • v⟫ = 0 := by
    rw [real_inner_smul_right, hpv, mul_zero]
  have hsq : 1 = ‖y‖ ^ 2 + ⟪(x : E4), v⟫ ^ 2 := by
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      p (⟪(x : E4), v⟫ • v) hinner
    rw [← hdecomp] at h
    rw [← hynorm] at h
    rw [norm_smul, Real.norm_eq_abs, hv, mul_one, abs_of_pos hx] at h
    nlinarith [h, hxnorm]
  have hlt : ‖y‖ < 1 := by
    have hpos : 0 < ⟪(x : E4), v⟫ ^ 2 := pow_pos hx 2
    nlinarith [norm_nonneg y]
  have hsqrt : Real.sqrt (1 - ‖y‖ ^ 2) = ⟪(x : E4), v⟫ := by
    have h1 : 1 - ‖y‖ ^ 2 = ⟪(x : E4), v⟫ ^ 2 := by linarith [hsq]
    rw [h1, Real.sqrt_sq hx.le]
  refine ⟨y, mem_ball_zero_iff.mpr hlt, ?_⟩
  refine Subtype.ext ?_
  rw [coe_sphereGraphParametrization hv R (mem_ball_zero_iff.mpr hlt), sphereGraphMap, hRy, hsqrt]
  exact hdecomp.symm

private theorem sphereGraphParametrization_image_subset (hv : ‖v‖ = 1)
    (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) :
    sphereGraphParametrization hv R '' ball (0 : E3) 1 ⊆
      {x : sphere (0 : E4) 1 | 0 < ⟪(x : E4), v⟫} := by
  rintro x ⟨y, hy, rfl⟩
  change 0 < ⟪(sphereGraphParametrization hv R y : E4), v⟫
  rw [coe_sphereGraphParametrization hv R hy, sphereGraphMap_inner_base hv R y]
  exact Real.sqrt_pos.mpr (by
    have := mem_ball_zero_iff.mp hy
    nlinarith [norm_nonneg y])

private theorem sphereGraphParametrization_image_eq (hv : ‖v‖ = 1)
    (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) :
    sphereGraphParametrization hv R '' ball (0 : E3) 1 =
      {x : sphere (0 : E4) 1 | 0 < ⟪(x : E4), v⟫} :=
  Set.Subset.antisymm (sphereGraphParametrization_image_subset hv R)
    fun _ hx => sphereGraphParametrization_mem_image hv R hx

private theorem openHemisphere_volume (hv : ‖v‖ = 1) (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) :
    sphereVolume {x : sphere (0 : E4) 1 | 0 < ⟪(x : E4), v⟫} = ENNReal.ofReal (Real.pi ^ 2) := by
  rw [← sphereGraphParametrization_image_eq hv R,
    riemannianVolumeMeasure_roundMetric_sphereGraphParametrization_image_eq hv R,
    lintegral_sphereGraphDensity_eq]

/-! ## Gluing the hemispheres along their null equator -/

private theorem coe_ne_zero_of_isometryEquiv {base : sphere (0 : E4) 1}
    (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ (base : E4))ᗮ) {y : E3} (hy : y ≠ 0) : (R y : E4) ≠ 0 := by
  intro h
  have hzero : R y = 0 := Subtype.ext h
  exact hy (R.injective (by simpa using hzero))

private def equatorialDirection (base : sphere (0 : E4) 1)
    (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ (base : E4))ᗮ) : E3 → sphere (0 : E4) 1 :=
  fun y => DifferentialGeometry.Topology.Manifold.sphereDirection base (R y : E4)

private theorem contMDiffOn_equatorialDirection (base : sphere (0 : E4) 1)
    (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ (base : E4))ᗮ) :
    ContMDiffOn 𝓘(ℝ, E3) (𝓡 3) ∞ (equatorialDirection base R) ({0}ᶜ : Set E3) := by
  have hR : ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, E4) ∞ (fun y : E3 => (R y : E4)) ({0}ᶜ : Set E3) :=
    ((Submodule.subtypeL (ℝ ∙ (base : E4))ᗮ).contDiff.comp R.contDiff).contDiffOn.contMDiffOn
  have hsd := DifferentialGeometry.Topology.Manifold.contMDiffOn_sphereDirection
    (E := E4) (n := 3) base
  have hmaps : ({0}ᶜ : Set E3) ⊆ (fun y : E3 => (R y : E4)) ⁻¹' ({0}ᶜ : Set E4) :=
    fun y hy => coe_ne_zero_of_isometryEquiv R (Set.mem_compl_singleton_iff.mp hy)
  exact (hsd.comp hR hmaps).congr (fun y _ => rfl)

private theorem equatorialDirection_image_eq (base : sphere (0 : E4) 1)
    (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ (base : E4))ᗮ) :
    equatorialDirection base R '' sphere (0 : E3) 1 =
      {x : sphere (0 : E4) 1 | ⟪(x : E4), (base : E4)⟫ = 0} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hn : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy
    have hyne : y ≠ 0 := by intro h; rw [h, norm_zero] at hn; norm_num at hn
    have hRy : (R y : E4) ≠ 0 := coe_ne_zero_of_isometryEquiv R hyne
    change ⟪(DifferentialGeometry.Topology.Manifold.sphereDirection base (R y : E4) : E4),
      (base : E4)⟫ = 0
    rw [DifferentialGeometry.Topology.Manifold.coe_sphereDirection base hRy,
      real_inner_smul_left,
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp (R y).property, mul_zero]
  · intro hx
    have hp : (x : E4) ∈ (ℝ ∙ (base : E4))ᗮ :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hx
    have hx1 : ‖(x : E4)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
    refine ⟨R.symm ⟨(x : E4), hp⟩, ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm]
      have hnorm : ‖R.symm ⟨(x : E4), hp⟩‖ = ‖(x : E4)‖ := by
        simp [(R.symm).norm_map ⟨(x : E4), hp⟩]
      rw [hnorm, hx1]
    · apply Subtype.ext
      have hRy : (R (R.symm ⟨(x : E4), hp⟩) : E4) = (x : E4) :=
        congrArg Subtype.val (R.apply_symm_apply ⟨(x : E4), hp⟩)
      have hne : (R (R.symm ⟨(x : E4), hp⟩) : E4) ≠ 0 := by
        rw [hRy]; intro h; rw [h, norm_zero] at hx1; norm_num at hx1
      simp only [equatorialDirection]
      rw [DifferentialGeometry.Topology.Manifold.coe_sphereDirection base hne, hRy, hx1,
        inv_one, one_smul]

private theorem riemannianVolumeMeasure_roundMetric_equator_eq_zero (base : sphere (0 : E4) 1)
    (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ (base : E4))ᗮ) :
    riemannianVolumeMeasure (I := 𝓡 3) (M := sphere (0 : E4) 1) (roundMetric (E := E4) (n := 3))
      {x : sphere (0 : E4) 1 | ⟪(x : E4), (base : E4)⟫ = 0} = 0 := by
  have hKU : sphere (0 : E3) 1 ⊆ ({0}ᶜ : Set E3) := by
    intro y hy h
    have hn : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy
    rw [h, norm_zero] at hn
    norm_num at hn
  have hf : ContMDiffOn 𝓘(ℝ, E3) (𝓡 3) 1 (equatorialDirection base R)
      ({0}ᶜ : Set E3) :=
    (contMDiffOn_equatorialDirection base R).of_le (by simp)
  have hbound := DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_image_le_of_isCompact
    (I := 𝓡 3) (M := sphere (0 : E4) 1) (roundMetric (E := E4) (n := 3))
    (f := equatorialDirection base R) (U := {0}ᶜ) (K := sphere (0 : E3) 1)
    isOpen_compl_singleton (isCompact_sphere _ _) hKU hf
  have hnull : modelHaar (sphere (0 : E3) 1) = 0 := Measure.addHaar_sphere _ _ _
  rw [Measure.restrict_eq_zero.mpr hnull, lintegral_zero_measure] at hbound
  rw [← equatorialDirection_image_eq base R]
  exact le_antisymm hbound zero_le

private noncomputable def roundSphereBasis : OrthonormalBasis (Fin 4) ℝ E4 :=
  (stdOrthonormalBasis ℝ E4).reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)))

private noncomputable def roundSphereBasePoint : sphere (0 : E4) 1 :=
  ⟨roundSphereBasis 0, mem_sphere_zero_iff_norm.mpr (roundSphereBasis.orthonormal.1 0)⟩

private noncomputable def sphereFrameFor (v : E4) (hv : v ≠ 0) :
    E3 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ :=
  ((stdOrthonormalBasis ℝ ((ℝ ∙ v)ᗮ)).reindex
    (finCongr (by rw [finrank_normal hv, finrank_euclideanSpace_fin]))).repr.symm

private theorem riemannianVolumeMeasure_roundMetric_sphere_univ_eq_of_frame {v : E4}
    (hv : ‖v‖ = 1) (hv' : ‖(-v : E4)‖ = 1)
    (R : E3 ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ) (R' : E3 ≃ₗᵢ[ℝ] (ℝ ∙ (-v : E4))ᗮ) :
    sphereVolume (univ : Set (sphere (0 : E4) 1)) = ENNReal.ofReal (2 * Real.pi ^ 2) := by
  have hAeq := openHemisphere_volume hv R
  have hBeq := openHemisphere_volume hv' R'
  have hCeq : sphereVolume {x : sphere (0 : E4) 1 | ⟪(x : E4), v⟫ = 0} = 0 :=
    riemannianVolumeMeasure_roundMetric_equator_eq_zero
      ⟨v, mem_sphere_zero_iff_norm.mpr hv⟩ R
  let upper := {x : sphere (0 : E4) 1 | 0 < ⟪(x : E4), v⟫}
  let lower := {x : sphere (0 : E4) 1 | 0 < ⟪(x : E4), -v⟫}
  let equator := {x : sphere (0 : E4) 1 | ⟪(x : E4), v⟫ = 0}
  have hneg (x : sphere (0 : E4) 1) : x ∈ lower ↔ ⟪(x : E4), v⟫ < 0 := by
    change 0 < ⟪(x : E4), -v⟫ ↔ _
    rw [inner_neg_right, neg_pos]
  have hcover : (upper ∪ lower) ∪ equator = univ := by
    apply Set.eq_univ_of_forall
    intro x
    rcases lt_trichotomy ⟪(x : E4), v⟫ 0 with h | h | h
    · exact Or.inl (Or.inr ((hneg x).mpr h))
    · exact Or.inr h
    · exact Or.inl (Or.inl h)
  have hdisj : Disjoint upper lower := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact (not_lt_of_gt ((hneg x).mp hy)) hx
  have hdiseq : Disjoint (upper ∪ lower) equator := by
    apply Set.disjoint_left.mpr
    intro x hx he
    have hzero : ⟪(x : E4), v⟫ = 0 := he
    obtain hup | hlo := hx
    · exact (ne_of_gt hup) hzero
    · exact (ne_of_lt ((hneg x).mp hlo)) hzero
  have hmLower : MeasurableSet lower :=
    (isOpen_lt continuous_const (continuous_subtype_val.inner continuous_const)).measurableSet
  have hmEquator : MeasurableSet equator :=
    (isClosed_eq (continuous_subtype_val.inner continuous_const) continuous_const).measurableSet
  rw [← hcover, measure_union hdiseq hmEquator, measure_union hdisj hmLower, hAeq, hBeq,
    hCeq, add_zero, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  congr 1
  ring

/-- The Riemannian volume of the induced round unit three-sphere in real four-space. -/
theorem riemannianVolumeMeasure_roundMetric_univ :
    riemannianVolumeMeasure (I := 𝓡 3) (M := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (roundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3)) univ =
        ENNReal.ofReal (2 * Real.pi ^ 2) := by
  have hv : ‖((roundSphereBasePoint : E4))‖ = 1 :=
    mem_sphere_zero_iff_norm.mp roundSphereBasePoint.property
  have hvne : (roundSphereBasePoint : E4) ≠ 0 := by
    intro h; rw [h, norm_zero] at hv; norm_num at hv
  have hv' : ‖(-(roundSphereBasePoint : E4))‖ = 1 := by rw [norm_neg]; exact hv
  have hvne' : (-(roundSphereBasePoint : E4)) ≠ 0 := by
    intro h; rw [h, norm_zero] at hv'; norm_num at hv'
  exact riemannianVolumeMeasure_roundMetric_sphere_univ_eq_of_frame hv hv'
    (sphereFrameFor _ hvne) (sphereFrameFor _ hvne')

/-- The same exact volume, expressed as a real number. -/
theorem riemannianVolumeMeasure_roundMetric_univ_real :
    (riemannianVolumeMeasure (I := 𝓡 3) (M := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (roundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3))).real univ = 2 * Real.pi ^ 2 := by
  rw [Measure.real_def, riemannianVolumeMeasure_roundMetric_univ,
    ENNReal.toReal_ofReal (by positivity)]

end DifferentialGeometry.Geometry.RoundSphereThree

/- License of the adapted DifferentialGeometry source.
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
