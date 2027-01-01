/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.CommonReferenceKernelL2Transfer
import RicciFlow.Analysis.Heat.Evolving.ParabolicBall

/-! # Actual P-star L2 transfer at its own transformed scale

The dimensionless lag and comparison constants precede all rows and radii.
Membership of the actual ball supplies the Wasserstein input; it is not
replaced by a density or integral domination hypothesis.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal
namespace RicciFlow.Bamler.Structure

/-- A fixed lag for the native comparison's small waiting-gap condition. -/
def pstarBoxLag : ℝ := 100 + 4800 * (kernelProfileLipschitz 4 1 (-1) : ℝ) ^ 2

theorem pstarBoxLag_ge : 100 ≤ pstarBoxLag := by
  unfold pstarBoxLag
  nlinarith only [sq_nonneg (kernelProfileLipschitz 4 1 (-1) : ℝ)]

/-- The transfer coefficient depends only on the microscopic entropy floor. -/
def pstarBoxL2TransferConstant (Y : ℝ) : ℝ :=
  weightedKernelComparisonConstant 4 (1 / 4) 0 (-1) Y 1
    (25 / (pstarBoxLag - 25)).toNNReal (50 / (pstarBoxLag - 25)).toNNReal *
      Real.sqrt (Real.exp 3)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every pole on the entire actual radius-five P-star ball has the same
L2-to-L1 transfer coefficient at the fixed old time. Both time faces,
including the equal-reference Dirac face, are retained. -/
theorem integral_abs_le_pstar_box_l2
    (hdim : Module.finrank ℝ E = 4) (Y : ℝ)
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {K : KernelFunction M} {a b t : ℝ} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (q : M) {R : ℝ≥0} (hR : 0 < R)
    (hadmit : a ≤ t - pstarBoxLag * (R : ℝ) ^ 2)
    (hage : pstarBoxLag * (R : ℝ) ^ 2 ≤ 1 / 10)
    (hscalar : ∀ x, (-1 : ℝ) ≤ metricScalarAt
      (S.base.metric (t - pstarBoxLag * (R : ℝ) ^ 2)) x)
    (hN : -Y ≤ pointedNashEntropy S.base.metric K
      (t - pstarBoxLag * (R : ℝ) ^ 2) t q)
    {z : M × ℝ} (hz : z ∈ kernelParabolicBall hK (q, t) (5 * R))
    (ψ : M → ℝ) (hψ : Continuous ψ) :
    (∫ x, |ψ x| ∂conjugateKernelMeasure S.base.metric K z.2 z.1
      (t - pstarBoxLag * (R : ℝ) ^ 2)) ≤
      pstarBoxL2TransferConstant Y * Real.sqrt
        (∫ x, ψ x ^ 2 ∂conjugateKernelMeasure S.base.metric K t q
          (t - pstarBoxLag * (R : ℝ) ^ 2)) := by
  let L := pstarBoxLag
  let s := t - L * (R : ℝ) ^ 2
  let u := t - (((5 * R) ^ 2 : ℝ≥0) : ℝ)
  let L0 : ℝ≥0 := (25 / (L - 25)).toNNReal
  let L1 : ℝ≥0 := (50 / (L - 25)).toNNReal
  have hL : 100 ≤ L := pstarBoxLag_ge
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
        (kernelProfileLipschitz 4 1 (-1) : ℝ) ^ 2 * L1 ≤ 1 := by
    rw [hL1]
    norm_num only [sub_zero, div_one, show 1 - (1 / 4 : ℝ) = 3 / 4 by norm_num,
      show 1 - (3 / 4 : ℝ) = 1 / 4 by norm_num,
      show (3 / 4 : ℝ) / (1 / 4) = 3 by norm_num]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hden).mpr
    dsimp only [L, pstarBoxLag]
    nlinarith only [sq_nonneg (kernelProfileLipschitz 4 1 (-1) : ℝ)]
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
    rw [heq0]
    rw [hueq]
    linarith
  have hwait1 : z.2 - u ≤ L1 * (u - s) := by
    rw [heq1]
    rw [hueq]
    nlinarith only [hztop]
  have hh := integral_abs_le_common_reference_kernel_l2 hdim Y 1 L0 L1 hsmall S hS
    hK hg hflow hcarrier hadmit hsu
    (by rw [hueq]; nlinarith only [sq_nonneg (R : ℝ)]) huz htb hzb
    (by dsimp only [s]; linarith only [hage] : t - s ≤ 2) q z.1
    hRnorm hscalar hN hwait0 hwait1 hW' ψ hψ
  exact hh
end RicciFlow.Bamler.Structure
