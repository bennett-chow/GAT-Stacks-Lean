/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelUniformBound
import RicciFlow.Analysis.Heat.Evolving.KernelUniqueness
import RicciFlow.Geometry.Metric.Family.CompactVolumeDomination
import RicciFlow.MeasureTheory.Information.DensityEntropyContinuity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Uniform entropy error of the actual finite parametrix

One fixed smooth metric slab supplies all constants before the admitted times
and poles. The signed actual parametrix is clipped only inside the comparison
entropy. The original source volume and its singular heat prefactor are retained.
This is the remainder-transfer step, not the Gaussian parametrix entropy limit.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory DifferentialGeometry HeatParametrix
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped ContDiff Topology Manifold ENNReal

namespace RicciFlow.Bamler.Entropy

/-- The finite source-volume entropy modulus, including the singular heat
prefactor. `D * τ^(n+1)` is the actual normalized density-error allowance. -/
def parametrixEntropyErrorBound (n : ℕ) (B D V τ : ℝ) : ℝ :=
  V * (4 * Real.pi * τ) ^ (-(n : ℝ) / 2) *
    (D * τ ^ (n + 1) * (1 + Real.log B - Real.log (D * τ ^ (n + 1))))

/-- The source-volume factor is dominated by the actual remainder order,
even with its logarithmic loss. This is a right-hand, positive-gap limit. -/
theorem tendsto_parametrixEntropyErrorBound_zero (n : ℕ) (B V : ℝ)
    {D : ℝ} (hD : 0 < D) :
    Tendsto (parametrixEntropyErrorBound n B D V) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let q : ℝ := (n : ℝ) + 1 - (n : ℝ) / 2
  have hq : 0 < q := by
    dsimp only [q]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hp : Tendsto (fun τ : ℝ => τ ^ q) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hq.ne'] using
      (Real.continuousAt_rpow_const 0 q (Or.inr hq.le)).tendsto.mono_left nhdsWithin_le_nhds
  have hl := tendsto_log_mul_rpow_nhdsGT_zero hq
  have ht := ((hp.const_mul (1 + Real.log B - Real.log D)).sub
    (hl.const_mul ((n : ℝ) + 1))).const_mul
      (V * (4 * Real.pi) ^ (-(n : ℝ) / 2) * D)
  simp only [mul_zero, sub_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  have hτ0 : 0 < τ := hτ
  have he : τ ^ (-(n : ℝ) / 2) * τ ^ (n + 1) = τ ^ q := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hτ0]
    congr 1
    dsimp only [q]
    push_cast
    ring
  dsimp only [parametrixEntropyErrorBound]
  rw [Real.mul_rpow (by positivity) hτ0.le,
    Real.log_mul hD.ne' (pow_pos hτ0 (n + 1)).ne', Real.log_pow]
  push_cast
  symm
  calc
    _ = V * (4 * Real.pi) ^ (-(n : ℝ) / 2) * D *
        ((1 + Real.log B - Real.log D) *
          (τ ^ (-(n : ℝ) / 2) * τ ^ (n + 1)) -
        ((n : ℝ) + 1) * (Real.log τ *
          (τ ^ (-(n : ℝ) / 2) * τ ^ (n + 1)))) := by ring
    _ = _ := by rw [he]

private theorem abs_sub_positivePart_le {x y : ℝ} (hx : 0 ≤ x) :
    |x - max 0 y| ≤ |x - y| := by
  rcases le_total 0 y with hy | hy
  · rw [max_eq_right hy]
  · rw [max_eq_left hy, sub_zero, abs_of_nonneg hx,
      abs_of_nonneg (by linarith : 0 ≤ x - y)]
    linarith

private theorem clipped_entropy_error {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {z w : α → ℝ} {C V δ : ℝ}
    (hC : 0 ≤ C) (hV : μ.real univ ≤ V) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hz : AEStronglyMeasurable z μ) (hw : AEStronglyMeasurable w μ)
    (hz0 : ∀ y, 0 ≤ z y) (hzb : ∀ y, z y ≤ C)
    (hgap : ∀ y, |z y - w y| ≤ δ) :
    |(∫ y, Real.negMulLog (z y) ∂μ) -
      ∫ y, Real.negMulLog (max 0 (w y)) ∂μ| ≤
        V * (δ * (1 + Real.log (C + 1) - Real.log δ)) := by
  have hB : 1 ≤ C + 1 := by linarith
  have hclip (y : α) : |z y - max 0 (w y)| ≤ δ :=
    (abs_sub_positivePart_le (hz0 y)).trans (hgap y)
  have hwb (y : α) : max 0 (w y) ≤ C + 1 := by
    have hh := (abs_le.mp (hclip y)).1
    linarith [hzb y]
  have he := abs_integral_negMulLog_sub_le (μ := μ) hB hδ hδ1 hz
    ((continuous_const.max continuous_id).comp_aestronglyMeasurable hw)
    (Eventually.of_forall hz0) (Eventually.of_forall fun y => le_max_left 0 (w y))
    (Eventually.of_forall fun y => (hzb y).trans (by linarith))
    (Eventually.of_forall hwb) (Eventually.of_forall hclip)
  have hm : 0 ≤ δ * (1 + Real.log (C + 1) - Real.log δ) := by
    have hlogB := Real.log_nonneg hB
    have hlogδ := Real.log_nonpos hδ.le hδ1
    exact mul_nonneg hδ.le (by linarith)
  exact he.trans (mul_le_mul_of_nonneg_right hV hm)

section ActualAtlas
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The SAME actual kernel and the actual order-`n` atlas parametrix have
uniformly close normalized entropies. All constants precede all admitted
source/terminal times and poles. The integrals use the actual original source
volume; multiplication by the positive prefactor is exactly integration
against its heat-normalized scalar multiple. The parametrix need not be
positive or have mass one. -/
theorem exists_uniform_parametrix_entropy_remainder
    (basis : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ J : Set ℝ}
    (d : NormalParametrixAtlas basis g (fun _ _ => 0) J₀ J)
    {a b : ℝ} (hab : a < b) (hKJ : Icc a b ⊆ J)
    (hg : MetricFamilyLocallySmoothOn g a b) {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) :
    ∃ B ≥ 1, ∃ D ≥ 1, ∃ V ≥ 0,
      (∀ s ∈ Icc a b, (sliceVolume g s).real univ ≤ V) ∧
      ∀ T ∈ Ioc a b, ∀ τ ∈ Ioc (0 : ℝ) (T - a),
        D * τ ^ (Module.finrank ℝ E + 1) ≤ 1 → ∀ x : M,
        (4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          |(∫ y, Real.negMulLog
            (normalizedTerminalDensity (Module.finrank ℝ E) K x T τ y)
              ∂sliceVolume g (T - τ)) -
           ∫ y, Real.negMulLog (max 0
            (normalizedTerminalDensity (Module.finrank ℝ E)
              (atlasParametrix basis g J₀ J d (Module.finrank ℝ E)) x T τ y))
              ∂sliceVolume g (T - τ)| ≤
          parametrixEntropyErrorBound (Module.finrank ℝ E) B D V τ := by
  let n := Module.finrank ℝ E
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hden : 0 < (n : ℝ) + 1 - (Module.finrank ℝ E : ℝ) / 2 := by
    dsimp only [n] at *
    linarith
  let P := atlasParametrix basis g J₀ J d n
  have hP := atlasParametrix_kernelSmoothOn basis g d n hKJ
  have hδ := atlasParametrix_signedApproximateIdentity basis g d n hKJ
  obtain ⟨A, hA, hR⟩ := atlasParametrix_residualBound basis g d n hab.le hKJ hg
  have hF := finiteRemainderLaw_of_residualBound hg hK hP hδ
    (by linarith : -1 < (n : ℝ) - (Module.finrank ℝ E : ℝ) / 2) (hR (b - a))
  let D₀ := (4 * Real.pi) ^ ((n : ℝ) / 2) *
    (A / ((n : ℝ) + 1 - (n : ℝ) / 2))
  let D := max 1 D₀
  obtain ⟨C, hC, hCb⟩ := hK.exists_uniform_normalized_bound hab hg
  let C₀ := (4 * Real.pi) ^ ((n : ℝ) / 2) * C
  have hC₀ : 0 ≤ C₀ := mul_nonneg (Real.rpow_nonneg (by positivity) _) hC
  let B := C₀ + 1
  have hB : 1 ≤ B := by dsimp only [B]; linarith
  obtain ⟨Cvol, hCvol, hvol⟩ :=
    RicciFlow.Geometry.Metric.Family.LocallySmoothOn.exists_volume_dominating_constant
      (show RicciFlow.Geometry.Metric.Family.LocallySmoothOn g (Icc a b) from hg)
      isCompact_Icc (g a)
  let μ₀ := sliceVolume g a
  let : IsFiniteMeasure μ₀ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g a)
  let V := Cvol * μ₀.real univ
  have hV : 0 ≤ V := mul_nonneg hCvol measureReal_nonneg
  have hVb (s : ℝ) (hs : s ∈ Icc a b) : (sliceVolume g s).real univ ≤ V := by
    have h := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ₀ univ))
      ((hvol s hs) univ)
    simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal hCvol,
      V, sliceVolume] using! h
  refine ⟨B, hB, D, le_max_left _ _, V, hV, hVb, ?_⟩
  intro T hT τ hτ hsmall x
  have has : a ≤ T - τ := by linarith [hτ.2]
  have hst : T - τ < T := by linarith [hτ.1]
  have hτ0 : 0 < τ := hτ.1
  let μ := sliceVolume g (T - τ)
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g (T - τ))
  let z := normalizedTerminalDensity n K x T τ
  let w := normalizedTerminalDensity n P x T τ
  let δ := D * τ ^ (n + 1)
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hδpos : 0 < δ := mul_pos hD (pow_pos hτ.1 _)
  have hz0 (y : M) : 0 ≤ z y :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (hK.positive _ _ has hst hT.2 x y).le
  have hzb (y : M) : z y ≤ C₀ := by
    have hh := hCb (T - τ) T has hst hT.2 x y
    rw [sub_sub_cancel, abs_of_pos (hK.positive _ _ has hst hT.2 x y)] at hh
    have hh' := mul_le_mul_of_nonneg_left hh
      (Real.rpow_nonneg (by positivity : 0 ≤ 4 * Real.pi) ((n : ℝ) / 2))
    dsimp only [z, normalizedTerminalDensity, terminalDensity, C₀]
    rw [Real.mul_rpow (by positivity) hτ.1.le]
    simpa only [n, mul_assoc] using hh'
  have hgap (y : M) : |z y - w y| ≤ δ := by
    have hh := hF.normalized_bound hT
      ⟨hτ.1, le_min (by linarith [hτ.2, hT.2]) hτ.2⟩ x y
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right 1 D₀) (pow_nonneg hτ.1.le _))
  have hzc : Continuous z := continuous_const.mul
    (KernelSmoothOn.continuous_earlier hK.smooth has hst hT.2 x)
  have hwc : Continuous w := continuous_const.mul
    (KernelSmoothOn.continuous_earlier hP has hst hT.2 x)
  have he := clipped_entropy_error μ hC₀
    (hVb (T - τ) ⟨has, hst.le.trans hT.2⟩) hδpos hsmall
    hzc.aestronglyMeasurable hwc.aestronglyMeasurable hz0 hzb hgap
  have hf := mul_le_mul_of_nonneg_left he
    (Real.rpow_nonneg (by positivity : 0 ≤ 4 * Real.pi * τ) (-(n : ℝ) / 2))
  change (4 * Real.pi * τ) ^ (-(n : ℝ) / 2) *
    |(∫ y, Real.negMulLog (z y) ∂μ) - ∫ y, Real.negMulLog (max 0 (w y)) ∂μ| ≤
      V * (4 * Real.pi * τ) ^ (-(n : ℝ) / 2) *
        (δ * (1 + Real.log (C₀ + 1) - Real.log δ))
  exact hf.trans_eq (by ring)

/-- Uniform vanishing of the actual entropy remainder on a compact later-time
window of ONE fixed smooth family, including its final slice and `c=b`.
This transfers entropy from the signed parametrix's positive part to the same
actual kernel. It does not assert the parametrix's Gaussian entropy limit. -/
theorem tendstoUniformlyOn_parametrix_entropy_remainder_zero
    (basis : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ J : Set ℝ}
    (d : NormalParametrixAtlas basis g (fun _ _ => 0) J₀ J)
    {a b c : ℝ} (hab : a < b) (hKJ : Icc a b ⊆ J)
    (hg : MetricFamilyLocallySmoothOn g a b) {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hac : a < c) :
    TendstoUniformlyOn
      (fun τ (p : ℝ × M) =>
        (4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          ((∫ y, Real.negMulLog
            (normalizedTerminalDensity (Module.finrank ℝ E) K p.2 p.1 τ y)
              ∂sliceVolume g (p.1 - τ)) -
           ∫ y, Real.negMulLog (max 0
            (normalizedTerminalDensity (Module.finrank ℝ E)
              (atlasParametrix basis g J₀ J d (Module.finrank ℝ E)) p.2 p.1 τ y))
              ∂sliceVolume g (p.1 - τ)))
      (fun _ => 0) (𝓝[Ioc (0 : ℝ) (c - a)] 0) (Icc c b ×ˢ (univ : Set M)) := by
  obtain ⟨B, hB, D, hD, V, hV, hvol, hbound⟩ :=
    exists_uniform_parametrix_entropy_remainder basis g d hab hKJ hg hK
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  have hlim := (tendsto_parametrixEntropyErrorBound_zero (Module.finrank ℝ E) B V hDpos).mono_left
     (nhdsWithin_mono 0 (show Ioc (0 : ℝ) (c - a) ⊆ Ioi 0 from fun _ h => h.1))
  have hpow : Tendsto (fun τ : ℝ => D * τ ^ (Module.finrank ℝ E + 1))
      (𝓝[Ioc (0 : ℝ) (c - a)] 0) (𝓝 0) := by
    have hc : Continuous (fun τ : ℝ => D * τ ^ (Module.finrank ℝ E + 1)) :=
      continuous_const.mul (continuous_id.pow _)
    simpa only [zero_pow (Nat.succ_ne_zero _), mul_zero] using
      (hc.tendsto 0).mono_left (nhdsWithin_le_nhds :
        𝓝[Ioc (0 : ℝ) (c - a)] 0 ≤ 𝓝 0)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [self_mem_nhdsWithin, hpow.eventually (gt_mem_nhds zero_lt_one),
    hlim.eventually (gt_mem_nhds hε)] with τ hτ hs he p hp
  have hT : p.1 ∈ Ioc a b := ⟨hac.trans_le hp.1.1, hp.1.2⟩
  have hτT : τ ∈ Ioc (0 : ℝ) (p.1 - a) :=
    ⟨hτ.1, hτ.2.trans (sub_le_sub_right hp.1.1 a)⟩
  have hh := (hbound p.1 hT τ hτT hs.le p.2).trans_lt he
  have hpre : 0 ≤ (4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) :=
    Real.rpow_nonneg (mul_nonneg (by positivity) hτ.1.le) _
  simpa only [Real.dist_eq, zero_sub, abs_neg, abs_mul, abs_of_nonneg hpre] using hh

end ActualAtlas
end RicciFlow.Bamler.Entropy
