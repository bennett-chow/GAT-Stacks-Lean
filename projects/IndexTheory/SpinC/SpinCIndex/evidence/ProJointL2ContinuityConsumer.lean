import SpinCIndex.evidence.ProSmoothL2NormConsumer
import SpinCIndex.evidence.ProHermitianMetricConsumer
import DifferentialGeometry.Bundle.Section

/-! Jointly smooth original spinor sections yield continuous curves in the
SAME completed L2 space. Compactness supplies uniform control of actual fiber
norm differences; no point evaluation on arbitrary L2 vectors is asserted. -/

noncomputable section
open Bundle DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure
open IndexTheory.Index.Spin4
open IndexTheory.Index.HermitianSectionL2
open scoped Manifold ContDiff
open IndexTheory.SpinCIndex.ProSmoothL2NormConsumer
open IndexTheory.SpinCIndex.ProHermitianMetricConsumer
open Filter
open scoped Topology
namespace IndexTheory.SpinCIndex.ProJointL2ContinuityConsumer

private abbrev Model4 := EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ Model4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  [TopologicalSpace P] [ChartedSpace HP P]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


local instance : FiniteDimensional ℝ positiveSpinors := FiniteDimensional.trans ℝ ℂ positiveSpinors
local instance : FiniteDimensional ℝ negativeSpinors := FiniteDimensional.trans ℝ ℂ negativeSpinors
local instance : InnerProductSpace ℝ positiveSpinors := InnerProductSpace.rclikeToReal ℂ positiveSpinors
local instance : InnerProductSpace ℝ negativeSpinors := InnerProductSpace.rclikeToReal ℂ negativeSpinors
local instance : ∀ x, InnerProductSpace ℝ (C.positiveCore.Fiber x) := fun x =>
  InnerProductSpace.rclikeToReal ℂ (C.positiveCore.Fiber x)
local instance : ∀ x, InnerProductSpace ℝ (C.negativeCore.Fiber x) := fun x =>
  InnerProductSpace.rclikeToReal ℂ (C.negativeCore.Fiber x)

/-- Actual joint smoothness implies continuity of the same original L2 family.
No positive volume or nonempty-manifold premise is needed. -/
theorem originalPositiveSmoothL2_continuous_of_joint_smooth
    (s : P → PositiveSmoothL2 C g)
    (hs : ContMDiff (IP.prod I) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun z : P × M => (⟨z.2, toSection I (riemannianVolumeMeasure I M g) (s z.1) z.2⟩ :
        TotalSpace positiveSpinors C.positiveCore.Fiber))) :
    Continuous (fun p => positiveSmoothEmbedding C g (s p)) := by
  let : IsContMDiffRiemannianBundle I ∞ positiveSpinors C.positiveCore.Fiber :=
    originalPositiveRealMetric
  apply continuous_iff_continuousAt.mpr
  intro p₀
  have hfixed : ContMDiff (IP.prod I) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun z : P × M => (⟨z.2, toSection I (riemannianVolumeMeasure I M g) (s p₀) z.2⟩ :
        TotalSpace positiveSpinors C.positiveCore.Fiber)) :=
    (toSection I (riemannianVolumeMeasure I M g) (s p₀)).contMDiff.comp contMDiff_snd
  have hdiff : ContMDiff (IP.prod I) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun z : P × M => (⟨z.2, toSection I (riemannianVolumeMeasure I M g) (s z.1) z.2 -
        toSection I (riemannianVolumeMeasure I M g) (s p₀) z.2⟩ :
          TotalSpace positiveSpinors C.positiveCore.Fiber)) := by
    simpa only [neg_one_smul, sub_eq_add_neg] using
      hs.add_bundle ((contMDiff_const (c := (-1 : ℝ))).smul_bundle hfixed)
  have hnorm : Continuous (fun z : P × M =>
      ‖toSection I (riemannianVolumeMeasure I M g) (s z.1) z.2 -
        toSection I (riemannianVolumeMeasure I M g) (s p₀) z.2‖) := by
    simpa only [real_inner_self_eq_norm_sq, Real.sqrt_sq_eq_abs, abs_norm] using
      (hdiff.inner_bundle hdiff).continuous.sqrt
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let v := Real.sqrt ((riemannianVolumeMeasure I M g) Set.univ).toReal
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  let δ := ε / (v + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hevent : ∀ᶠ p in 𝓝 p₀, ∀ y : M,
      ‖toSection I (riemannianVolumeMeasure I M g) (s p) y -
        toSection I (riemannianVolumeMeasure I M g) (s p₀) y‖ < δ := by
    have h := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := p₀)
      (P := fun p y => ‖toSection I (riemannianVolumeMeasure I M g) (s p) y -
        toSection I (riemannianVolumeMeasure I M g) (s p₀) y‖ < δ)
      (fun y _ => hnorm.continuousAt.eventually (gt_mem_nhds (by simpa using hδ)))
    exact h.mono (fun _ hp y => hp y (Set.mem_univ y))
  filter_upwards [hevent] with p hp
  rw [dist_eq_norm]
  have hb := originalPositiveSmoothL2_norm_le_constant C g (s p - s p₀) hδ.le
    (fun y => (hp y).le)
  calc
    _ ≤ δ * v := by
      rw [← (positiveSmoothEmbedding C g).map_sub]
      exact hb
    _ < δ * (v + 1) := mul_lt_mul_of_pos_left (by linarith) hδ
    _ = ε := div_mul_cancel₀ _ (by positivity)

#check @originalPositiveSmoothL2_continuous_of_joint_smooth
#print axioms originalPositiveSmoothL2_continuous_of_joint_smooth

/-- Actual joint smoothness implies continuity of the same original L2 family.
No positive volume or nonempty-manifold premise is needed. -/
theorem originalNegativeSmoothL2_continuous_of_joint_smooth
    (s : P → NegativeSmoothL2 C g)
    (hs : ContMDiff (IP.prod I) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun z : P × M => (⟨z.2, toSection I (riemannianVolumeMeasure I M g) (s z.1) z.2⟩ :
        TotalSpace negativeSpinors C.negativeCore.Fiber))) :
    Continuous (fun p => negativeSmoothEmbedding C g (s p)) := by
  let : IsContMDiffRiemannianBundle I ∞ negativeSpinors C.negativeCore.Fiber :=
    originalNegativeRealMetric
  apply continuous_iff_continuousAt.mpr
  intro p₀
  have hfixed : ContMDiff (IP.prod I) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun z : P × M => (⟨z.2, toSection I (riemannianVolumeMeasure I M g) (s p₀) z.2⟩ :
        TotalSpace negativeSpinors C.negativeCore.Fiber)) :=
    (toSection I (riemannianVolumeMeasure I M g) (s p₀)).contMDiff.comp contMDiff_snd
  have hdiff : ContMDiff (IP.prod I) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun z : P × M => (⟨z.2, toSection I (riemannianVolumeMeasure I M g) (s z.1) z.2 -
        toSection I (riemannianVolumeMeasure I M g) (s p₀) z.2⟩ :
          TotalSpace negativeSpinors C.negativeCore.Fiber)) := by
    simpa only [neg_one_smul, sub_eq_add_neg] using
      hs.add_bundle ((contMDiff_const (c := (-1 : ℝ))).smul_bundle hfixed)
  have hnorm : Continuous (fun z : P × M =>
      ‖toSection I (riemannianVolumeMeasure I M g) (s z.1) z.2 -
        toSection I (riemannianVolumeMeasure I M g) (s p₀) z.2‖) := by
    simpa only [real_inner_self_eq_norm_sq, Real.sqrt_sq_eq_abs, abs_norm] using
      (hdiff.inner_bundle hdiff).continuous.sqrt
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let v := Real.sqrt ((riemannianVolumeMeasure I M g) Set.univ).toReal
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  let δ := ε / (v + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hevent : ∀ᶠ p in 𝓝 p₀, ∀ y : M,
      ‖toSection I (riemannianVolumeMeasure I M g) (s p) y -
        toSection I (riemannianVolumeMeasure I M g) (s p₀) y‖ < δ := by
    have h := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := p₀)
      (P := fun p y => ‖toSection I (riemannianVolumeMeasure I M g) (s p) y -
        toSection I (riemannianVolumeMeasure I M g) (s p₀) y‖ < δ)
      (fun y _ => hnorm.continuousAt.eventually (gt_mem_nhds (by simpa using hδ)))
    exact h.mono (fun _ hp y => hp y (Set.mem_univ y))
  filter_upwards [hevent] with p hp
  rw [dist_eq_norm]
  have hb := originalNegativeSmoothL2_norm_le_constant C g (s p - s p₀) hδ.le
    (fun y => (hp y).le)
  calc
    _ ≤ δ * v := by
      rw [← (negativeSmoothEmbedding C g).map_sub]
      exact hb
    _ < δ * (v + 1) := mul_lt_mul_of_pos_left (by linarith) hδ
    _ = ε := div_mul_cancel₀ _ (by positivity)

#check @originalNegativeSmoothL2_continuous_of_joint_smooth
#print axioms originalNegativeSmoothL2_continuous_of_joint_smooth

end IndexTheory.SpinCIndex.ProJointL2ContinuityConsumer
