/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Score.GoodScaleMaps
import RicciFlow.Bamler.Score.FisherDeficits
import RicciFlow.Bamler.Score.Fisher
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
/-! # Normalized frozen-score heat potentials and exact defect

EntropyRevision iteration136 prop:normalized-score-potential. Actual canonical
maps solve heat, their terminal gradients represent Fisher, and their weighted
Bochner defect has its exact signed value. Super-Ricci is used only for signs
and bounds. No division by Fisher, kernel existence or pseudolocality is used.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving
namespace RicciFlow.Bamler.Score
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual squared terminal alignment error of the canonical heat-score map. -/
def canonicalHeatScoreAlignment (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (s t : ℝ) (x : M) (v : TangentSpace I x) : ℝ :=
  (g t).inner x (v-gradientFun (g t) (canonicalHeatScore g K s t x v t) x)
    (v-gradientFun (g t) (canonicalHeatScore g K s t x v t) x)

/-- The actual kernel-observed weighted Bochner defect of the canonical map. -/
def canonicalHeatScoreDefect (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (s t : ℝ) (x : M) (v : TangentSpace I x) : ℝ :=
  ∫ r in s..t, (r-s) * kernelEvolution g K r
    (heatBochnerDissipation g s t (canonicalHeatScore g K s t x v) r) t x

variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
  (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
  (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
include hK has hst htb

omit [I.Boundaryless] in
/-- The canonical map solves the actual forward heat equation with its exact initial value. -/
theorem canonicalHeatScore_solves (x : M) (v : TangentSpace I x) :
    IsHeatSolution g s t (fun y => 2*(t-s)*kernelScore K t s x v y)
      (canonicalHeatScore g K s t x v) := by
  rw [canonicalHeatScore_eq_evolution]
  have h := hK.solvesContinuousData s ⟨has, hst.trans_le htb⟩
    (fun y => 2*(t-s)*kernelScore K t s x v y)
    (continuous_const.mul (kernelScore_contMDiff hK has hst htb x v).continuous)
  exact ⟨h.continuous.mono (fun p hp => ⟨⟨hp.1.1, hp.1.2.trans htb⟩, hp.2⟩),
    fun r hr => h.spatialC2 r ⟨hr.1, hr.2.trans_le htb⟩,
    fun r hr y => h.equation r ⟨hr.1, hr.2.trans_le htb⟩ y, h.initial⟩

/-- The actual terminal gradient carries the frozen factor2(t-s). -/
theorem canonicalHeatScore_gradient_terminal (x : M) (v : TangentSpace I x) :
    gradientFun (g t) (canonicalHeatScore g K s t x v t) x =
      (2*(t-s)) • kernelFrozenScoreGradient g K s t x v := by
  change gradientFun (g t) ((2*(t-s)) • kernelEvolution g K s (kernelScore K t s x v) t) x = _
  exact gradientFun_const_smul (g t) (2*(t-s))
    ((kernelEvolution_contMDiff hK has hst htb _
      (kernelScore_contMDiff hK has hst htb x v).continuous).mdifferentiable (by simp) x)

/-- Pairing the actual terminal gradient with any direction recovers the mixed Fisher form. -/
theorem canonicalHeatScore_terminal_pairing (x : M) (v η : TangentSpace I x) :
    (g t).inner x η (gradientFun (g t) (canonicalHeatScore g K s t x v t) x) =
      kernelFisherForm hK has hst htb x v η := by
  rw [canonicalHeatScore_gradient_terminal hK has hst htb]
  simp only [map_smul, smul_eq_mul]
  unfold kernelFrozenScoreGradient
  rw [(g t).symm, inner_gradientFun]
  rw [mvfderiv_real_eq_mfderiv, kernelEvolution_directional_eq_score hK has hst htb _
    (kernelScore_contMDiff hK has hst htb x v).continuous, kernelFisherForm_apply]
  rfl

/-- Actual initial variance has the exact scale2(t-s) times Fisher. -/
theorem canonicalHeatScore_initial_variance (x : M) (v : TangentSpace I x) :
    ProbabilityTheory.variance (canonicalHeatScore g K s t x v s)
      (conjugateKernelMeasure g K t x s) =
        2*(t-s)*kernelFisherForm hK has hst htb x v v := by
  have he : canonicalHeatScore g K s t x v s =
      (fun y => 2*(t-s)*kernelScore K t s x v y) :=
    funext (canonicalHeatScore_initial g K s t x v)
  rw [he, ProbabilityTheory.variance_const_mul,
    (kernelEvolution_frozen_score hK has hst htb x v).2.1, kernelFisherForm_apply]
  simp only [pow_two]
  ring

/-- Alignment is the exact metric square expansion, without a curvature sign. -/
theorem canonicalHeatScoreAlignment_eq (x : M) (v : TangentSpace I x) :
    canonicalHeatScoreAlignment g K s t x v =
      (g t).inner x v v - 2*kernelFisherForm hK has hst htb x v v +
        canonicalHeatScoreGram g K s t x v v t x := by
  unfold canonicalHeatScoreAlignment canonicalHeatScoreGram
  simp only [map_sub, sub_apply]
  rw [(g t).symm x (gradientFun (g t) (canonicalHeatScore g K s t x v t) x) v,
    canonicalHeatScore_terminal_pairing hK has hst htb]
  ring

/-- Actual terminal gradient Cauchy-Schwarz; no unit-vector or curvature premise. -/
theorem canonicalHeatScore_fisher_sq_le (x : M) (v : TangentSpace I x) :
    (kernelFisherForm hK has hst htb x v v)^2 ≤
      (g t).inner x v v * canonicalHeatScoreGram g K s t x v v t x := by
  have h := SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq (g t) x v
    (gradientFun (g t) (canonicalHeatScore g K s t x v t) x)
  rw [canonicalHeatScore_terminal_pairing hK has hst htb] at h
  exact h

include hg
/-- Genuine integrability of the actual weighted canonical Bochner defect. -/
theorem canonicalHeatScoreDefect_intervalIntegrable (x : M) (v : TangentSpace I x) :
    IntervalIntegrable (fun r => (r-s) * kernelEvolution g K r
      (heatBochnerDissipation g s t (canonicalHeatScore g K s t x v) r) t x) volume s t := by
  simp_rw [canonicalHeatScore_eq_evolution]
  have hc := kernelHeatDissipation_continuousOn hK hg has hst htb
    (fun y => 2*(t-s)*kernelScore K t s x v y)
    (contMDiff_const.mul (kernelScore_contMDiff hK has hst htb x v)) x
  exact ((continuousOn_id.sub continuousOn_const).mul hc).intervalIntegrable_of_Icc hst.le

/-- Exact signed weighted defect identity for the actual canonical map. -/
theorem canonicalHeatScoreDefect_eq (x : M) (v : TangentSpace I x) :
    canonicalHeatScoreDefect g K s t x v = (t-s) *
      (kernelFisherForm hK has hst htb x v v - canonicalHeatScoreGram g K s t x v v t x) := by
  have hφ : ContMDiff I 𝓘(ℝ) ∞ (canonicalHeatScore g K s t x v s) := by
    have he : canonicalHeatScore g K s t x v s =
        (fun y => 2*(t-s)*kernelScore K t s x v y) :=
      funext (canonicalHeatScore_initial g K s t x v)
    rw [he]
    exact contMDiff_const.mul (kernelScore_contMDiff hK has hst htb x v)
  have he : kernelEvolution g K s (canonicalHeatScore g K s t x v s) =
      canonicalHeatScore g K s t x v := by
    have hi : canonicalHeatScore g K s t x v s =
        (fun y => 2*(t-s)*kernelScore K t s x v y) :=
      funext (canonicalHeatScore_initial g K s t x v)
    rw [hi]
    exact (canonicalHeatScore_eq_evolution g K s t x v).symm
  have hd := conjugateKernel_reverse_poincare_deficit hK hg has hst htb _ hφ x
  rw [canonicalHeatScore_initial_variance hK has hst htb] at hd
  unfold kernelHeatDissipation at hd
  rw [he] at hd
  change 2*(t-s)*kernelFisherForm hK has hst htb x v v -
    2*(t-s)*canonicalHeatScoreGram g K s t x v v t x =
      2*canonicalHeatScoreDefect g K s t x v at hd
  linarith

variable (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
    -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
include hSR
/-- Super-Ricci reverse Poincare bounds the actual normalized terminal gradient. -/
theorem canonicalHeatScoreGram_terminal_le_fisher (x : M) (v : TangentSpace I x) :
    canonicalHeatScoreGram g K s t x v v t x ≤ kernelFisherForm hK has hst htb x v v := by
  have hφ : Continuous (canonicalHeatScore g K s t x v s) := by
    have he : canonicalHeatScore g K s t x v s =
        (fun y => 2*(t-s)*kernelScore K t s x v y) :=
      funext (canonicalHeatScore_initial g K s t x v)
    rw [he]
    exact continuous_const.mul (kernelScore_contMDiff hK has hst htb x v).continuous
  have he : kernelEvolution g K s (canonicalHeatScore g K s t x v s) =
      canonicalHeatScore g K s t x v := by
    have hi : canonicalHeatScore g K s t x v s =
        (fun y => 2*(t-s)*kernelScore K t s x v y) :=
      funext (canonicalHeatScore_initial g K s t x v)
    rw [hi]
    exact (canonicalHeatScore_eq_evolution g K s t x v).symm
  have h := kernelEvolution_reverse_poincare hK hg has hst htb _ hφ hSR x
  rw [he, canonicalHeatScore_initial_variance hK has hst htb] at h
  exact (mul_le_mul_iff_right₀ (mul_pos (by norm_num) (sub_pos.mpr hst))).mp h

/-- All normalized scalar bounds, with zero Fisher information retained. -/
theorem canonicalHeatScore_normalized_bounds (x : M) (v : TangentSpace I x)
    (hv : (g t).inner x v v = 1) :
    let f := kernelFisherForm hK has hst htb x v v
    let G := canonicalHeatScoreGram g K s t x v v t x
    let e := canonicalHeatScoreAlignment g K s t x v
    let S := canonicalHeatScoreDefect g K s t x v
    0 ≤ f ∧ f ≤ 1 ∧ f^2 ≤ G ∧ G ≤ f ∧
      (1-f)^2 ≤ e ∧ e ≤ 1-f ∧ S = (t-s)*(1-f-e) ∧
      0 ≤ S ∧ S ≤ (t-s)*f*(1-f) := by
  dsimp only
  have hf0 := kernelFisherForm_nonneg hK has hst htb x v
  have hf1 := kernelFisherForm_le_metric hK hg has hst htb hSR x v
  rw [hv] at hf1
  have hGlo := canonicalHeatScore_fisher_sq_le hK has hst htb x v
  rw [hv, one_mul] at hGlo
  have hGhi := canonicalHeatScoreGram_terminal_le_fisher hK hg has hst htb hSR x v
  have he := canonicalHeatScoreAlignment_eq hK has hst htb x v
  rw [hv] at he
  have hS := canonicalHeatScoreDefect_eq hK hg has hst htb x v
  have ht := (sub_pos.mpr hst).le
  refine ⟨hf0, hf1, hGlo, hGhi, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith only [he, hGlo]
  · linarith only [he, hGhi]
  · rw [hS, he]
    ring
  · rw [hS]
    exact mul_nonneg ht (sub_nonneg.mpr hGhi)
  · rw [hS]
    calc
      (t-s) * (kernelFisherForm hK has hst htb x v v -
          canonicalHeatScoreGram g K s t x v v t x) ≤
        (t-s) * (kernelFisherForm hK has hst htb x v v -
          (kernelFisherForm hK has hst htb x v v)^2) :=
            mul_le_mul_of_nonneg_left (sub_le_sub_left hGlo _) ht
      _ = _ := by ring

/-- Near saturation quantitatively controls actual alignment and weighted defect.
No division by Fisher is used, so zero information is retained. -/
theorem canonicalHeatScore_near_saturation (x : M) (v : TangentSpace I x)
    (hv : (g t).inner x v v = 1) {ε : ℝ}
    (hf : 1 - ε ≤ kernelFisherForm hK has hst htb x v v) :
    canonicalHeatScoreAlignment g K s t x v ≤ ε ∧
      canonicalHeatScoreDefect g K s t x v ≤
        (t-s)*ε*kernelFisherForm hK has hst htb x v v := by
  have h := canonicalHeatScore_normalized_bounds hK hg has hst htb hSR x v hv
  dsimp only at h
  constructor
  · linarith [h.2.2.2.2.2.1]
  · calc
      canonicalHeatScoreDefect g K s t x v ≤
          (t-s)*kernelFisherForm hK has hst htb x v v *
            (1-kernelFisherForm hK has hst htb x v v) := h.2.2.2.2.2.2.2.2
      _ ≤ (t-s)*kernelFisherForm hK has hst htb x v v * ε :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (sub_pos.mpr hst).le h.1)
      _ = _ := by ring
end RicciFlow.Bamler.Score
