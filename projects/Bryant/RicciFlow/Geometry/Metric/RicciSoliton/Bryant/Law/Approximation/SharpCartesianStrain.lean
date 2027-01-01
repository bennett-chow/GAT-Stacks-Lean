/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.SharpAngularStrain
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.BoundedStrain

/-! # All components of the rotation strain in the given normal coordinates -/

noncomputable section
open Manifold Filter Metric Set Topology
open scoped ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open BryantBlueprint
namespace BryantBlueprint.NormalEndChart
local notation "E₄" => Euc 4
local notation "I₄" => 𝓘(ℝ, E₄)
local notation "L∞" => comap (norm : E₄ → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M}
  {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

/-- Uniform operator norm from all entries on a fixed Euclidean orthonormal basis. -/
theorem opNorm_form_le_of_basis (T : CartesianBilinear) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i j, ‖T (EuclideanSpace.basisFun (Fin 4) ℝ i)
      (EuclideanSpace.basisFun (Fin 4) ℝ j)‖ ≤ b) :
    ‖T‖ ≤ 16 * b := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro u hu
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  simpa only [Nat.cast_ofNat,show (4:ℝ)^2=16 by norm_num] using
    norm_form_unit_le_of_basis (EuclideanSpace.basisFun (Fin 4) ℝ) T h u v hu hv

/-- The raw Cartesian Lie strain decays strictly faster than height to the power
minus three halves. Both radial and angular components satisfy the displayed bound. -/
theorem rotationStrainForm_strict (hs : PositiveSolitonChart g f)
    (he : IntrinsicSphericalEndEstimates C)
    (hf : C.CompactTailBands) (A : E₄ →L[ℝ] E₄)
    (hA : ∀ a b, ⟪A a, b⟫_ℝ + ⟪a, A b⟫_ℝ = 0) :
    ∃ B ≥ 0, ∀ᶠ x in L∞, ‖rotationStrainForm C.gram x A‖ ≤ B * ‖x‖ ^ (-(193 / 128 : ℝ)) := by
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  have hAA (v : E₄) : ⟪v, A v⟫_ℝ = 0 := by
    linarith only [hA v v,real_inner_comm v (A v)]
  obtain ⟨J,hJ,hJ'⟩ := C.rotation_scalar_strict hs he hf A hAA
  have hpair (ij : Fin 4 × Fin 4) := C.rotation_strain_pair_strict hs he hf A hA (e ij.1) (e ij.2)
    (a := 65/128) (by norm_num)
  choose K hK hK' using hpair
  let H := ∑ p, K p
  have hH : 0 ≤ H := Finset.sum_nonneg fun i _ => hK i
  have hKle (p) : K p ≤ H := Finset.single_le_sum (fun i _ => hK i) (Finset.mem_univ p)
  refine ⟨16*(4*H+4*J),by positivity,?_⟩
  have hzero := C.scalar_zero_of_leading he.scalar_leading
  filter_upwards [tendsto_comap.eventually (Filter.eventually_all.mpr hK'),hJ',
    hzero.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    tendsto_comap.eventually_gt_atTop C.start,tendsto_comap.eventually_ge_atTop (1:ℝ)]
    with x hpair hrad hR hxs hr₁
  let r := ‖x‖
  let θ := radialDirection x
  let T := rotationStrainForm C.gram x A
  have hx := (C.source_iff x).mpr hxs
  have hr : 0 < r := C.start_pos.trans hxs
  have hθ : ‖θ‖ = 1 := norm_radialDirection hr
  change C.chartScalar x < 1/2 at hR
  have hxt : r • θ = x := norm_smul_radialDirection hr
  let t := r^(-(193/128 : ℝ))
  have ht : 0 ≤ t := Real.rpow_nonneg hr.le _
  have hrr : |T θ θ| ≤ 4*J*t := by
    have hlt : C.chartScalar x < 1 := by linarith
    rw [show T θ θ = _ from C.rotationStrainForm_radial_self A hx hlt (hAA x),abs_div,
      abs_of_nonneg (sq_nonneg (1-C.chartScalar x))]
    have hsq : 1/4 ≤ (1-C.chartScalar x)^2 := by nlinarith only [hR,sq_nonneg (1/2-C.chartScalar x)]
    apply (div_le_iff₀ (by linarith only [hsq])).mpr
    have hpow : r^(-(97/64 : ℝ)) ≤ t := Real.rpow_le_rpow_of_exponent_le hr₁ (by norm_num)
    have h₁ := hrad.trans (mul_le_mul_of_nonneg_left hpow hJ)
    nlinarith only [h₁,mul_le_mul_of_nonneg_right hsq (mul_nonneg hJ ht)]
  have hraw (i j : Fin 4) : |T (e i) (e j)| ≤ (4*H+4*J)*t := by
    have hp := hpair (i,j) θ hθ
    rw [hxt,Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < r/4)] at hp
    have hshift : r*t = r^(-(65/128 : ℝ)) := by
      dsimp only [t]; rw [mul_comm,← Real.rpow_add_one hr.ne']; norm_num
    have htan : |T (angularPart θ (e i)) (angularPart θ (e j))| ≤ 4*H*t := by
      apply (mul_le_mul_iff_right₀ hr).mp
      change r/4*|T (angularPart θ (e i)) (angularPart θ (e j))| ≤ K (i,j)*r^(-(65/128 : ℝ)) at hp
      rw [← hshift] at hp
      nlinarith only [hp,mul_le_mul_of_nonneg_right (hKle (i,j)) (mul_nonneg hr.le ht)]
    have hh (b : Fin 4) : |⟪θ,e b⟫_ℝ| ≤ 1 := by
      simpa only [hθ,e.orthonormal.norm_eq_one,one_mul] using abs_real_inner_le_norm θ (e b)
    have hcomp := mul_le_mul (hh i) (hh j) (abs_nonneg _) zero_le_one
    rw [one_mul] at hcomp
    have hlt : C.chartScalar x < 1 := by linarith
    have hsplit := C.rotationStrainForm_split A hA hx hlt (e i) (e j)
    change T (e i) (e j) = T (angularPart θ (e i)) (angularPart θ (e j)) +
      ⟪θ,e i⟫_ℝ * ⟪θ,e j⟫_ℝ * T θ θ at hsplit
    rw [hsplit]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    nlinarith only [htan,mul_le_mul hcomp hrr (abs_nonneg _) zero_le_one]
  change ‖T‖ ≤ 16*(4*H+4*J)*t
  exact (opNorm_form_le_of_basis T (by positivity) hraw).trans_eq (by ring)

end BryantBlueprint.NormalEndChart
