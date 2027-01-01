/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Successive general position does not give a single inverse-separation loss

Two-dimensional planes in ℝ³ refute a uniform `C / τ` Hausdorff comparison
from errors at points in the manuscript's successive `τ`-general position.
The chosen first vector can itself be short, causing an additional conditioning loss.

Source: Chow--Jiang--Naber, `Chapter4.tex`,
`rm:affine_plane_defined_general_position_effective` and `d:general_position`,
snapshot `received-2026-10-23`. The checked cone-splitting argument does not
use the false plane-comparison bound.
-/
open Set Metric Module
noncomputable section
namespace Counterexample
local notation "E" => EuclideanSpace ℝ (Fin 3)

private def vec3 (a b c : ℝ) : E := WithLp.toLp 2 ![a, b, c]

private theorem norm_vec3_sq (a b c : ℝ) : ‖vec3 a b c‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, vec3, Fin.sum_univ_three, Real.norm_eq_abs]

private def normalMap (α β : ℝ) : E →ₗ[ℝ] ℝ :=
  (EuclideanSpace.proj 2).toLinearMap -
    α • (EuclideanSpace.proj 0).toLinearMap - β • (EuclideanSpace.proj 1).toLinearMap

private theorem normalMap_apply (α β : ℝ) (x : E) :
    normalMap α β x = x 2 - α * x 0 - β * x 1 := rfl

private theorem plane_finrank (α β : ℝ) : finrank ℝ (LinearMap.ker (normalMap α β)) = 2 := by
  have hs : Function.Surjective (normalMap α β) := by
    intro z
    refine ⟨vec3 0 0 z, ?_⟩
    simp [normalMap_apply, vec3]
  have hh := (normalMap α β).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, finrank_self,
    finrank_euclideanSpace_fin] at hh
  omega

private theorem norm_vec3_axis (a : ℝ) : ‖vec3 a 0 0‖ = |a| := by
  have hh := norm_vec3_sq a 0 0
  nlinarith [norm_nonneg (vec3 a 0 0), abs_nonneg a, sq_abs a]

private theorem second_separation {τ : ℝ} (hτ : 0 < τ) :
    2 * τ ≤ infDist (vec3 (1 / 2) (2 * τ) 0) (ℝ ∙ vec3 (2 * τ) 0 0 : Set E) := by
  apply (le_infDist (Submodule.nonempty _)).mpr
  intro y hy
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
  have hh := PiLp.norm_apply_le (vec3 (1 / 2) (2 * τ) 0 - c • vec3 (2 * τ) 0 0) 1
  simpa [dist_eq_norm, vec3, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    Real.norm_eq_abs, abs_of_pos hτ] using hh

private theorem span_pair_eq_horizontal {τ : ℝ} (hτ : 0 < τ) :
    Submodule.span ℝ {vec3 (2 * τ) 0 0, vec3 (1 / 2) (2 * τ) 0} =
      LinearMap.ker (normalMap 0 0) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · simp [LinearMap.mem_ker, normalMap_apply, vec3]
    · have hx' := Set.mem_singleton_iff.mp hx
      subst x
      simp [LinearMap.mem_ker, normalMap_apply, vec3]
  · intro x hx
    have hx2 : x 2 = 0 := by simpa [LinearMap.mem_ker, normalMap_apply] using hx
    have hv1 : vec3 (2 * τ) 0 0 ∈
        Submodule.span ℝ {vec3 (2 * τ) 0 0, vec3 (1 / 2) (2 * τ) 0} :=
      Submodule.subset_span (by simp)
    have hv2 : vec3 (1 / 2) (2 * τ) 0 ∈
        Submodule.span ℝ {vec3 (2 * τ) 0 0, vec3 (1 / 2) (2 * τ) 0} :=
      Submodule.subset_span (by simp)
    have he : x = ((x 0 - x 1 / (4 * τ)) / (2 * τ)) • vec3 (2 * τ) 0 0 +
        (x 1 / (2 * τ)) • vec3 (1 / 2) (2 * τ) 0 := by
      ext i
      fin_cases i <;> simp [vec3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx2]
      all_goals field_simp [hτ.ne']
      ring
    rw [he]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hv1) (Submodule.smul_mem _ _ hv2)

private theorem normal_bound {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 8) (x : E) :
    |normalMap (4 * τ) (-1) x| ≤ 3 * ‖x‖ := by
  have h0 : |x 0| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
  have h1 : |x 1| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x 1
  have h2 : |x 2| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x 2
  rw [normalMap_apply]
  calc
    _ ≤ |x 2| + |4 * τ * x 0| + |-1 * x 1| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ = |x 2| + (4 * τ) * |x 0| + |x 1| := by
      rw [abs_mul, abs_of_pos (mul_pos (by norm_num) hτ)]
      simp
    _ ≤ ‖x‖ + (4 * τ) * ‖x‖ + ‖x‖ := by gcongr
    _ ≤ 3 * ‖x‖ := by nlinarith [norm_nonneg x]

private theorem point_far_from_tilted {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 8) :
    (1 / 6 : ℝ) ≤ infDist (vec3 0 (1 / 2) 0) (LinearMap.ker (normalMap (4 * τ) (-1)) : Set E) := by
  apply (le_infDist (Submodule.nonempty _)).mpr
  intro y hy
  have hy' : normalMap (4 * τ) (-1) y = 0 := hy
  have hh := normal_bound hτ hτ1 (vec3 0 (1 / 2) 0 - y)
  rw [map_sub, hy', sub_zero, normalMap_apply] at hh
  norm_num [vec3] at hh
  rw [dist_eq_norm]
  dsimp only [vec3]
  linarith

/-- No dimensional constant gives the asserted `C / τ` plane comparison, already in ℝ³. -/
theorem exists_generalPosition_planes_far (C : ℝ) (hC : 0 < C) :
    ∃ τ ε : ℝ, 0 < τ ∧ τ ≤ 1 / 8 ∧ 0 < ε ∧
      ∃ x₁ x₂ : E, ∃ L V : Submodule ℝ E,
        x₁ ∈ ball 0 1 ∧ x₂ ∈ ball 0 1 ∧
        τ < ‖x₁‖ ∧ τ < infDist x₂ (ℝ ∙ x₁ : Set E) ∧
        L = Submodule.span ℝ {x₁, x₂} ∧ finrank ℝ L = 2 ∧ finrank ℝ V = 2 ∧
        infDist (0 : E) (V : Set E) < ε ∧ infDist x₁ (V : Set E) < ε ∧
        infDist x₂ (V : Set E) < ε ∧
        C / τ * ε < hausdorffDist ((L : Set E) ∩ ball 0 1) ((V : Set E) ∩ ball 0 1) := by
  let τ := min (1 / 8 : ℝ) (1 / (256 * C))
  have hτ : 0 < τ := lt_min (by norm_num) (by positivity)
  have hτ1 : τ ≤ 1 / 8 := min_le_left _ _
  have hτC : 256 * C * τ ≤ 1 := by
    have hh := min_le_right (1 / 8 : ℝ) (1 / (256 * C))
    apply (le_div_iff₀ (by positivity : 0 < 256 * C)).mp at hh
    nlinarith only [hh]
  let x₁ := vec3 (2 * τ) 0 0
  let x₂ := vec3 (1 / 2) (2 * τ) 0
  let L := LinearMap.ker (normalMap 0 0)
  let V := LinearMap.ker (normalMap (4 * τ) (-1))
  let p := vec3 0 (1 / 2) 0
  have hε : 0 < 16 * τ ^ 2 := by positivity
  have hx1norm : ‖x₁‖ = 2 * τ := by
    rw [norm_vec3_axis, abs_of_pos (mul_pos (by norm_num) hτ)]
  have hx1 : x₁ ∈ ball 0 1 := by
    rw [mem_ball, dist_zero_right, hx1norm]
    linarith
  have hx2 : x₂ ∈ ball 0 1 := by
    have hh := norm_vec3_sq (1 / 2) (2 * τ) 0
    rw [mem_ball, dist_zero_right]
    dsimp only [x₂]
    nlinarith [norm_nonneg (vec3 (1 / 2) (2 * τ) 0)]
  have hclose1 : infDist x₁ (V : Set E) < 16 * τ ^ 2 := by
    let q := vec3 (2 * τ) 0 (8 * τ ^ 2)
    have hq : q ∈ V := by
      change normalMap (4 * τ) (-1) q = 0
      simp [normalMap_apply, q, vec3]
      ring
    have hd : dist x₁ q = 8 * τ ^ 2 := by
      have hh : ‖x₁ - q‖ ^ 2 = (8 * τ ^ 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [x₁, q, vec3, Fin.sum_univ_three, Real.norm_eq_abs, PiLp.sub_apply]
      rw [dist_eq_norm]
      nlinarith [norm_nonneg (x₁ - q), sq_nonneg τ]
    exact (infDist_le_dist_of_mem hq).trans_lt (by rw [hd]; nlinarith [sq_pos_of_pos hτ])
  have hx2V : x₂ ∈ V := by
    change normalMap (4 * τ) (-1) x₂ = 0
    simp [normalMap_apply, x₂, vec3]
    ring
  have hpL : p ∈ (L : Set E) ∩ ball 0 1 := by
    constructor
    · change normalMap 0 0 p = 0
      simp [normalMap_apply, p, vec3]
    · rw [mem_ball, dist_zero_right]
      have hh := norm_vec3_sq 0 (1 / 2) 0
      dsimp only [p]
      nlinarith [norm_nonneg (vec3 0 (1 / 2) 0)]
  have hLne : ((L : Set E) ∩ ball 0 1).Nonempty := ⟨p, hpL⟩
  have hVne : ((V : Set E) ∩ ball 0 1).Nonempty :=
    ⟨0, V.zero_mem, mem_ball_self (by norm_num : (0 : ℝ) < 1)⟩
  have hdist : (1 / 6 : ℝ) ≤ hausdorffDist ((L : Set E) ∩ ball 0 1)
      ((V : Set E) ∩ ball 0 1) := by
    have hf := hausdorffEDist_ne_top_of_nonempty_of_bounded hLne hVne
      (isBounded_ball.subset inter_subset_right) (isBounded_ball.subset inter_subset_right)
    exact (point_far_from_tilted hτ hτ1).trans
      ((infDist_le_infDist_of_subset inter_subset_left hVne).trans
        (infDist_le_hausdorffDist_of_mem hpL hf))
  refine ⟨τ, 16 * τ ^ 2, hτ, hτ1, hε, x₁, x₂, L, V, hx1, hx2, ?_, ?_,
    (span_pair_eq_horizontal hτ).symm, plane_finrank 0 0,
    plane_finrank (4 * τ) (-1), ?_, hclose1, ?_, ?_⟩
  · rw [hx1norm]
    linarith
  · exact (by linarith : τ < 2 * τ).trans_le (second_separation hτ)
  · simpa only [infDist_zero_of_mem V.zero_mem] using hε
  · simpa only [infDist_zero_of_mem hx2V] using hε
  · have he : C / τ * (16 * τ ^ 2) = 16 * C * τ := by field_simp
    rw [he]
    linarith
end Counterexample
