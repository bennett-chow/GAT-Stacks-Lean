/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Score.PolarizedHeatPotentials
import RicciFlow.LinearAlgebra.BilinearForm.FrameTrace
/-! # Several canonical heat-score directions

EntropyRevision iteration136 prop:polarized-score-potentials. Actual finite
frame alignment and weighted-defect sums, and the sharp stated terminal span
bounds, use the full Fisher endomorphism. No invariant span is assumed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff BigOperators
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving
namespace RicciFlow.Bamler.Score
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
  (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
  (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
  (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
    -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
include hK hg has hst htb hSR
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Summed terminal alignment is controlled by the actual finite-frame Fisher deficit. -/
theorem canonicalHeatScore_frame_alignment_le (x : M) (v : ι → TangentSpace I x)
    (hv : ∀ i, (g t).inner x (v i) (v i) = 1) {ε : ℝ}
    (hε : (∑ i, (1 - kernelFisherForm hK has hst htb x (v i) (v i))) ≤ ε) :
    (∑ i, canonicalHeatScoreAlignment g K s t x (v i)) ≤ ε := by
  apply le_trans (Finset.sum_le_sum (fun i _ => ?_)) hε
  exact (canonicalHeatScore_normalized_bounds hK hg has hst htb hSR x (v i)
    (hv i)).2.2.2.2.2.1

omit [DecidableEq ι] in
/-- Summed actual weighted defects are bounded without division by Fisher. -/
theorem canonicalHeatScore_frame_defect_le (x : M) (v : ι → TangentSpace I x)
    (hv : ∀ i, (g t).inner x (v i) (v i) = 1) {ε : ℝ}
    (hε : (∑ i, (1 - kernelFisherForm hK has hst htb x (v i) (v i))) ≤ ε) :
    (∑ i, canonicalHeatScoreMixedDefect g K s t x (v i) (v i)) ≤ (t-s)*ε := by
  have hi (i : ι) : canonicalHeatScoreMixedDefect g K s t x (v i) (v i) ≤
      (t-s) * (1 - kernelFisherForm hK has hst htb x (v i) (v i)) := by
    rw [canonicalHeatScoreMixedDefect_self]
    have h := canonicalHeatScore_normalized_bounds hK hg has hst htb hSR x (v i) (hv i)
    dsimp only at h
    apply h.2.2.2.2.2.2.2.2.trans
    calc
      (t-s)*kernelFisherForm hK has hst htb x (v i) (v i) *
          (1 - kernelFisherForm hK has hst htb x (v i) (v i)) ≤
        (t-s)*1*(1 - kernelFisherForm hK has hst htb x (v i) (v i)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h.2.1 (sub_pos.mpr hst).le) (by linarith [h.2.1])
      _ = _ := by ring
  calc
    _ ≤ ∑ i, (t-s)*(1 - kernelFisherForm hK has hst htb x (v i) (v i)) :=
      Finset.sum_le_sum (fun i _ => hi i)
    _ = (t-s)*∑ i, (1 - kernelFisherForm hK has hst htb x (v i) (v i)) := by
      rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hε (sub_pos.mpr hst).le

/-- Trace control of Id-A on an arbitrary orthonormal span; A need not preserve that span. -/
theorem kernelFisherEndomorphism_span_pairing_lower (x : M) (v : ι → TangentSpace I x)
    (hv : ∀ i j, (g t).inner x (v i) (v j) = if i = j then 1 else 0) {ε : ℝ}
    (hε : (∑ i, (1 - kernelFisherForm hK has hst htb x (v i) (v i))) ≤ ε)
    (z : TangentSpace I x) (hz : z ∈ Submodule.span ℝ (range v)) :
    (1-ε)*(g t).inner x z z ≤
      (g t).inner x z (kernelFisherEndomorphism hK has hst htb x z) := by
  let P : LinearMap.BilinForm ℝ (TangentSpace I x) := (metricFlatEquiv (g t) x).toLinearMap
  let B := P - kernelFisherForm hK has hst htb x
  have hP (u w : TangentSpace I x) : P u w = (g t).inner x u w := rfl
  have hB (u w : TangentSpace I x) : B u w =
      (g t).inner x u w - kernelFisherForm hK has hst htb x u w := rfl
  have hsym : LinearMap.IsSymm B := ⟨fun u w => by
    simp only [RingHom.id_apply, hB]
    rw [(g t).symm x u w, kernelFisherForm_symm hK has hst htb x u w]⟩
  have hpos (u : TangentSpace I x) : 0 ≤ B u u := by
    rw [hB]
    exact sub_nonneg.mpr (kernelFisherForm_le_metric hK hg has hst htb hSR x u)
  have hb := LinearMap.BilinForm.apply_le_trace_mul_of_mem_span P B hsym hpos v hv z hz
  have ht : (∑ i, B (v i) (v i)) ≤ ε := by
    simpa only [hB, show ∀ i, (g t).inner x (v i) (v i) = 1 by
      intro i; simpa using hv i i] using hε
  have hn : 0 ≤ (g t).inner x z z := by
    by_cases he : z = 0
    · simp [he]
    · exact ((g t).pos x z he).le
  have hc := mul_le_mul_of_nonneg_right ht hn
  rw [hB, hP] at hb
  rw [kernelFisherEndomorphism_pairing hK has hst htb x z z]
  linarith

/-- Near saturation controls every vector in the selected span with the full
endomorphism norm. This does not assert invariant-span behavior. -/
theorem kernelFisherEndomorphism_span_norm_bounds (x : M) (v : ι → TangentSpace I x)
    (hv : ∀ i j, (g t).inner x (v i) (v j) = if i = j then 1 else 0) {ε : ℝ}
    (hε1 : ε < 1)
    (hε : (∑ i, (1 - kernelFisherForm hK has hst htb x (v i) (v i))) ≤ ε)
    (z : TangentSpace I x) (hz : z ∈ Submodule.span ℝ (range v)) :
    let A := kernelFisherEndomorphism hK has hst htb x
    (1-ε)^2*(g t).inner x z z ≤ (g t).inner x (A z) (A z) ∧
      (g t).inner x (A z) (A z) ≤ (g t).inner x z z := by
  dsimp only
  have hb := kernelFisherEndomorphism_bounds hK has hst htb hg hSR x z
  have hn : 0 ≤ (g t).inner x z z := by
    by_cases he : z = 0
    · simp [he]
    · exact ((g t).pos x z he).le
  have hl := kernelFisherEndomorphism_span_pairing_lower hK hg has hst htb hSR x v hv hε z hz
  constructor
  · have hcs := SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq (g t) x z
      (kernelFisherEndomorphism hK has hst htb x z)
    have hs : ((1-ε)*(g t).inner x z z)^2 ≤
        ((g t).inner x z (kernelFisherEndomorphism hK has hst htb x z))^2 :=
      (sq_le_sq₀ (mul_nonneg (by linarith) hn) hb.1).mpr hl
    by_cases hz0 : (g t).inner x z z = 0
    · rw [hz0, mul_zero]
      by_cases he : kernelFisherEndomorphism hK has hst htb x z = 0
      · simp [he]
      · exact ((g t).pos x _ he).le
    · have hp : 0 < (g t).inner x z z := lt_of_le_of_ne hn (Ne.symm hz0)
      apply (mul_le_mul_iff_left₀ hp).mp
      nlinarith only [hs, hcs]
  · exact hb.2.1.trans hb.2.2
end RicciFlow.Bamler.Score
