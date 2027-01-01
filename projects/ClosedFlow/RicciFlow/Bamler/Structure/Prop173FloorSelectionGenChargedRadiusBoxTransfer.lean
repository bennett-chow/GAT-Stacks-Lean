/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.PstarKernelL2Transfer
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenShiftedSplittingGram

/-! # The P-star L2 transfer at its own scale, every dimension

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_splitting_map_HE_control_beyond`
(own-scale case). The port of `integral_abs_le_pstar_box_l2` (`PstarKernelL2Transfer`) from
`finrank ℝ E = 4` to `0 < finrank ℝ E`: the lag is `100 + 4800 Lip_n²`, the comparison
constant is that of dimension `n`, and the exponential moment is `exp ((n + 2) / 2)`
(`integral_abs_le_common_reference_kernel_l2_of_scalar_floor_budget_gen`, scalar floor `-1`).
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal
namespace RicciFlow.Bamler.Structure

/-- The dimension-`n` lag for the native comparison's small waiting-gap condition. -/
def pstarBoxLagGen (n : ℕ) : ℝ := 100 + 4800 * (kernelProfileLipschitz n 1 (-1) : ℝ) ^ 2

theorem pstarBoxLagGen_ge (n : ℕ) : 100 ≤ pstarBoxLagGen n := by
  unfold pstarBoxLagGen
  nlinarith only [sq_nonneg (kernelProfileLipschitz n 1 (-1) : ℝ)]

/-- The dimension-`n` transfer coefficient; it depends only on `n` and the entropy floor. -/
def pstarBoxL2TransferConstantGen (n : ℕ) (Y : ℝ) : ℝ :=
  weightedKernelComparisonConstant n (1 / 4) 0 (-1) Y 1
    (25 / (pstarBoxLagGen n - 25)).toNNReal (50 / (pstarBoxLagGen n - 25)).toNNReal *
      Real.sqrt (Real.exp (((n : ℝ) + 2) / 2))

theorem pstarBoxL2TransferConstantGen_pos (n : ℕ) (Y : ℝ) :
    0 < pstarBoxL2TransferConstantGen n Y :=
  mul_pos (weightedKernelComparisonConstant_pos _ _ _ _ _ _ _ _)
    (Real.sqrt_pos.2 (Real.exp_pos _))

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- **P-star L2 transfer, dimension `n`.** Every pole of the radius-five P-star ball has the
same L2-to-L1 transfer coefficient at the reference time `t - Λ_n R²`. -/
theorem integral_abs_le_pstar_box_l2_gen
    (hn : 0 < Module.finrank ℝ E) (Y : ℝ)
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {K : KernelFunction M} {a b t : ℝ} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (q : M) {R : ℝ≥0} (hR : 0 < R)
    (hadmit : a ≤ t - pstarBoxLagGen (Module.finrank ℝ E) * (R : ℝ) ^ 2)
    (hage : pstarBoxLagGen (Module.finrank ℝ E) * (R : ℝ) ^ 2 ≤ 1 / 10)
    (hscalar : ∀ x, (-1 : ℝ) ≤ metricScalarAt
      (S.base.metric (t - pstarBoxLagGen (Module.finrank ℝ E) * (R : ℝ) ^ 2)) x)
    (hN : -Y ≤ pointedNashEntropy S.base.metric K
      (t - pstarBoxLagGen (Module.finrank ℝ E) * (R : ℝ) ^ 2) t q)
    {z : M × ℝ} (hz : z ∈ kernelParabolicBall hK (q, t) (5 * R))
    (ψ : M → ℝ) (hψ : Continuous ψ) :
    (∫ x, |ψ x| ∂conjugateKernelMeasure S.base.metric K z.2 z.1
      (t - pstarBoxLagGen (Module.finrank ℝ E) * (R : ℝ) ^ 2)) ≤
      pstarBoxL2TransferConstantGen (Module.finrank ℝ E) Y * Real.sqrt
        (∫ x, ψ x ^ 2 ∂conjugateKernelMeasure S.base.metric K t q
          (t - pstarBoxLagGen (Module.finrank ℝ E) * (R : ℝ) ^ 2)) := by
  let L := pstarBoxLagGen (Module.finrank ℝ E)
  let s := t - L * (R : ℝ) ^ 2
  let u := t - (((5 * R) ^ 2 : ℝ≥0) : ℝ)
  let L0 : ℝ≥0 := (25 / (L - 25)).toNNReal
  let L1 : ℝ≥0 := (50 / (L - 25)).toNNReal
  have hL : 100 ≤ L := pstarBoxLagGen_ge _
  have hden : 0 < L - 25 := by linarith only [hL]
  have hL0 : (L0 : ℝ) = 25 / (L - 25) := Real.coe_toNNReal _ (by positivity)
  have hL1 : (L1 : ℝ) = 50 / (L - 25) := Real.coe_toNNReal _ (by positivity)
  have hRpos : 0 < (R : ℝ) := hR
  have hR2 : 0 < (R : ℝ) ^ 2 := sq_pos_of_pos hRpos
  have hueq : u = t - 25 * (R : ℝ) ^ 2 := by
    dsimp only [u]
    push_cast
    ring
  have hgap : u - s = (L - 25) * (R : ℝ) ^ 2 := by rw [hueq]; dsimp only [s]; ring
  have hsu : s < u := sub_pos.mp (by rw [hgap]; exact mul_pos hden hR2)
  obtain ⟨hbase, htb, huz, hzb, hztop, hW⟩ := hz
  change a ≤ u at hbase
  change t ≤ b at htb
  change u ≤ z.2 at huz
  simp only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_pow] at hztop
  have hW' : (riemannianWassersteinOne (S.base.metric u)
      (conjugateKernelProbability S.base.metric K hK
        (hadmit.trans hsu.le) (by rw [hueq]; nlinarith only [sq_nonneg (R : ℝ)]) htb q)
      (conjugateKernelProbability S.base.metric K hK
        (hadmit.trans hsu.le) huz hzb z.1)).toReal ≤ 1 * Real.sqrt (u - s) := by
    have hroot : 5 * (R : ℝ) ≤ Real.sqrt (u - s) := by
      apply Real.le_sqrt_of_sq_le
      rw [hgap]
      nlinarith only [mul_nonneg (by linarith only [hL] : 0 ≤ L - 50)
        (sq_nonneg (R : ℝ))]
    have hw : (riemannianWassersteinOne (S.base.metric u)
        (conjugateKernelProbability S.base.metric K hK
          (hadmit.trans hsu.le) (by rw [hueq]; nlinarith only [sq_nonneg (R : ℝ)]) htb q)
        (conjugateKernelProbability S.base.metric K hK
          (hadmit.trans hsu.le) huz hzb z.1)).toReal < 5 * (R : ℝ) := by
      convert! (postTransparency := .all) hW using 1
    simpa only [one_mul] using hw.le.trans hroot
  have hsmall : 32 * (((1 - (1 / 4 : ℝ)) / (1 - 0)) /
      (1 - (1 - (1 / 4 : ℝ)) / (1 - 0))) *
        (kernelProfileLipschitz (Module.finrank ℝ E) 1 (-1) : ℝ) ^ 2 * L1 ≤ 1 := by
    rw [hL1]
    norm_num only [sub_zero, div_one, show 1 - (1 / 4 : ℝ) = 3 / 4 by norm_num,
      show 1 - (3 / 4 : ℝ) = 1 / 4 by norm_num,
      show (3 / 4 : ℝ) / (1 / 4) = 3 by norm_num]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hden).mpr
    dsimp only [L, pstarBoxLagGen]
    nlinarith only [sq_nonneg (kernelProfileLipschitz (Module.finrank ℝ E) 1 (-1) : ℝ)]
  have hRnorm (x : M) : -1 / (u - s) ≤ metricScalarAt (S.base.metric s) x := by
    apply le_trans _ (hscalar x)
    apply (div_le_iff₀ (sub_pos.mpr hsu)).mpr
    have hgs : u - s ≤ 1 := by
      rw [hueq]
      dsimp only [s]
      linarith only [hage, sq_nonneg (R : ℝ)]
    linarith only [hgs]
  have heq0 : (L0 : ℝ) * (u - s) = 25 * (R : ℝ) ^ 2 := by
    rw [hL0, hgap]
    field_simp [hden.ne']
  have heq1 : (L1 : ℝ) * (u - s) = 50 * (R : ℝ) ^ 2 := by
    rw [hL1, hgap]
    field_simp [hden.ne']
  have hwait0 : t - u ≤ L0 * (u - s) := by
    rw [heq0, hueq]
    linarith
  have hwait1 : z.2 - u ≤ L1 * (u - s) := by
    rw [heq1, hueq]
    nlinarith only [hztop]
  have hbudget : (t - s) * 1 ≤ 2 := by
    dsimp only [s]
    linarith only [hage]
  have hh := integral_abs_le_common_reference_kernel_l2_of_scalar_floor_budget_gen hn Y 1 L0 L1
    hsmall S hS hK hg hflow hcarrier hadmit hsu
    (by rw [hueq]; nlinarith only [sq_nonneg (R : ℝ)]) huz htb hzb hbudget q z.1
    hRnorm hscalar hN hwait0 hwait1 hW' ψ hψ
  exact hh

end RicciFlow.Bamler.Structure
