/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenChargedRadius
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenChargedRadiusBoxCoord
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenChargedRadiusBoxImage

/-! # The projected fivefold box from a strong normalizer, every dimension

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_Slicing`, charge estimate.
This file proves the frozen child `SplitChargedRadiusBoxStatementGen E n` of
`Prop173FloorSelectionGenChargedRadius`, the general-`n` form of
`volume_projected_pstar_ball_le_of_branch` (`BadCenterChargeBranchBox`).

The proof: the time projection of `P(q, t; 5R)` lies in `[t - 25R², t + 25R²]`; the strong
transformed coordinates `B (y - y(q, t))` are bounded by `C R` on the whole ball
(`centered_strong_coordinates_le_on_pstar_ball_gen`); so the image lies in a slab times an
affine box of measure `50 R² (2CR)^k / det B` (`volume_image_le_of_matrix_coordinate_bounds`),
which is `Cb (5R)ⁿ / det B` with `Cb = 50 (2C)^k / 5ⁿ` since `k + 2 = n`.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open scoped Manifold ContDiff ENNReal NNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- **The projected fivefold box, dimension `n`.** A strong positive lower normalizer `B` at
radius `5R` bounds the parameter image of `P(q, t; 5R)` by `Cb (5R)ⁿ / det B`. -/
theorem splitChargedRadiusBoxStatementGen_holds (n : ℕ) :
    SplitChargedRadiusBoxStatementGen.{u} E n := by
  intro hdim h2 A G
  have hn : 0 < Module.finrank ℝ E := by omega
  set L := pstarBoxLagGen n
  have hL : 100 ≤ L := pstarBoxLagGen_ge n
  have hL0 : 0 < L := by linarith only [hL]
  refine ⟨25 / (2 * L), div_pos (by norm_num) (by linarith only [hL]), fun η hη => ?_⟩
  set C := pstarCoordinateBoxConstantGen n A G
  have hC : 0 ≤ C := pstarCoordinateBoxConstantGen_nonneg n A G
  refine ⟨50 * (2 * C) ^ (n - 2) / 5 ^ n, 1 / L, min (1 / 512) (η / 32),
    div_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by linarith only [hC]) _)) (by positivity),
    one_div_pos.mpr hL0, lt_min (by norm_num) (by linarith only [hη.1]), ?_⟩
  intro X δ y hrow hδ t ht q hpot R hR h5R B hB hv
  obtain ⟨htime, hδpos, -, hks, hreg, hent, hsplit, -, hstatic⟩ := hrow
  have hδ512 : δ ≤ 1 / 512 := hδ.trans (min_le_left _ _)
  have hδη : δ ≤ η / 32 := hδ.trans (min_le_right _ _)
  have hRpos : 0 < (R : ℝ) := hR
  -- The own-scale age budget `L R² ≤ 1/10`.
  have hRL : (R : ℝ) ≤ 1 / (5 * L) := by
    rw [le_div_iff₀ (by linarith only [hL])]
    have := (le_div_iff₀ hL0).mp h5R
    linarith only [this]
  have hage : L * (R : ℝ) ^ 2 ≤ 1 / 10 := by
    have hsq : (R : ℝ) ^ 2 ≤ (1 / (5 * L)) ^ 2 := pow_le_pow_left₀ hRpos.le hRL 2
    have hm := mul_le_mul_of_nonneg_left hsq hL0.le
    have he : L * (1 / (5 * L)) ^ 2 = 1 / (25 * L) := by field_simp; ring
    have h25 : 1 / (25 * L) ≤ 1 / 10 := by
      rw [div_le_div_iff₀ (by linarith only [hL]) (by norm_num)]
      linarith only [hL]
    linarith only [hm, he, h25]
  have hR2 : (R : ℝ) ^ 2 ≤ 1 / 1000 := by
    have : 100 * (R : ℝ) ^ 2 ≤ L * (R : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hL (sq_nonneg _)
    linarith only [this, hage]
  -- Admissibility of the strong band at radius `5R`.
  have hinv : 32 * η⁻¹ ≤ δ⁻¹ := by
    have h := inv_anti₀ hδpos hδη
    rwa [inv_div, div_eq_mul_inv] at h
  have ha' : X.kernelStart ≤ -δ⁻¹ := by
    have hh := hks
    simp only [splittingStart, one_pow, mul_one, zero_sub] at hh
    exact hh
  have hη0 : 0 ≤ η⁻¹ := (inv_pos.mpr hη.1).le
  have hadmit : X.kernelStart ≤ splittingStart t η (5 * (R : ℝ)) := by
    simp only [splittingStart]
    have h25 : η⁻¹ * (5 * (R : ℝ)) ^ 2 ≤ η⁻¹ * (1 / 40) := by
      apply mul_le_mul_of_nonneg_left _ hη0
      nlinarith only [hR2]
    have hlarge : 2 ≤ 31 * η⁻¹ := by
      have h1 : η ≤ 1 / 8 := hη.2.trans (by
        rw [div_le_div_iff₀ (by linarith only [hL]) (by norm_num)]; nlinarith only [hL])
      have h2 := inv_anti₀ hη.1 h1
      norm_num at h2
      linarith only [h2]
    linarith only [ha', hinv, h25, hlarge, ht.1]
  -- The potential cutoff in exponential form.
  have hq : Real.exp (-G / 4) / 2 ≤ Real.exp
      (-kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint q / 4) := by
    have he : Real.exp (-G / 4) ≤ Real.exp
        (-kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint q / 4) :=
      Real.exp_le_exp.mpr (by linarith only [hpot])
    linarith only [he, Real.exp_pos (-G / 4)]
  let U := kernelParabolicBall X.isKernel (q, t) (5 * R)
  have hcoord (z : X.data.M × ℝ) (hz : z ∈ U) (i : Fin (n - 2)) :
      |∑ j, B i j * (y j z.2 z.1 - y j t q)| ≤ C * R := by
    have hh := X.centered_strong_coordinates_le_on_pstar_ball_gen hn A G
      htime ⟨hδpos, hδ512⟩ (by rw [htime]; exact hks) (by rw [htime]; exact hreg)
      hent hstatic y hsplit ht q hq hR (by rw [hdim]; exact hage)
      hη.1 (by rw [hdim]; exact hη.2) B hadmit hv hz i
    rwa [hdim] at hh
  have htime' (z : X.data.M × ℝ) (hz : z ∈ U) :
      z.2 ∈ Icc (t - 25 * (R : ℝ) ^ 2) (t + 25 * (R : ℝ) ^ 2) := by
    have hh := kernelParabolicNeighborhood_time_bounds X.isKernel hz
    simp only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_pow] at hh
    constructor <;> nlinarith only [hh.2.2.1, hh.2.2.2.2]
  have hBdet : 0 < B.det := by
    rw [Matrix.det_of_isLowerTriangular B hB.1]
    exact Finset.prod_pos fun i _ => hB.2.1 i
  have himg := volume_image_le_of_matrix_coordinate_bounds U
    (fun z : X.data.M × ℝ => (z.2, fun j => y j z.2 z.1)) B hBdet (fun j => y j t q) t
    (25 * (R : ℝ) ^ 2) (C * R) (by positivity) (mul_nonneg hC R.coe_nonneg) htime' hcoord
  refine himg.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  have hpow : (5 * (R : ℝ)) ^ n = 5 ^ n * ((R : ℝ) ^ 2 * (R : ℝ) ^ (n - 2)) := by
    rw [mul_pow, ← pow_add]
    congr 2
    omega
  rw [hpow]
  congr 1
  field_simp
  ring

end RicciFlow.Bamler.Structure
