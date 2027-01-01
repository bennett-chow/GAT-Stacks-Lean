import SpinCIndex.evidence.ProSmoothL2NormConsumer
import SpinCIndex.evidence.ProHermitianMetricConsumer
import DifferentialGeometry.Bundle.Section
import Mathlib.Analysis.Calculus.MeanValue

/-! Time derivatives in the ORIGINAL complex spinor L2 completion.

A uniform fiberwise first-order remainder gives the Hilbert derivative.
Pointwise derivatives plus jointly smooth derivative sections supply that
uniform remainder on the compact manifold. This does not identify a Dirac
square, postulate an H4 domain, or assume the desired Hilbert derivative. -/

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
namespace IndexTheory.SpinCIndex.ProTimeDependentL2Consumer

private theorem norm_remainder_le_of_uniform_derivative
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (c c' : ℝ → V) (t r ε : ℝ)
    (hd : ∀ ρ ∈ Set.uIcc t r, HasDerivAt c (c' ρ) ρ)
    (hb : ∀ ρ ∈ Set.uIcc t r, ‖c' ρ - c' t‖ ≤ ε) :
    ‖c r - c t - (r - t) • c' t‖ ≤ ε * |r - t| := by
  let f : ℝ → V := fun ρ => c ρ - (ρ - t) • c' t
  let f' : ℝ → V := fun ρ => c' ρ - c' t
  have hf : ∀ ρ ∈ Set.uIcc t r, HasDerivWithinAt f (f' ρ) (Set.uIcc t r) ρ := by
    intro ρ hρ
    have hlin := ((hasDerivAt_id' ρ).sub_const t).smul_const (c' t)
    simpa only [f, f', one_smul] using ((hd ρ hρ).fun_sub hlin).hasDerivWithinAt
  have hm := (convex_uIcc t r).norm_image_sub_le_of_norm_hasDerivWithin_le hf hb
    Set.left_mem_uIcc Set.right_mem_uIcc
  have heq : f r - f t = c r - c t - (r - t) • c' t := by
    simp only [f, sub_self, zero_smul, sub_zero]
    abel
  rw [heq, Real.norm_eq_abs] at hm
  exact hm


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

/-- A genuinely uniform original-fiber remainder gives the derivative in the
SAME completed L2 norm. This includes zero volume and the empty manifold. -/
theorem originalPositiveSmoothL2_hasDerivAt_of_uniform_remainder
    (σ : ℝ → PositiveSmoothL2 C g) (τ : PositiveSmoothL2 C g) (t : ℝ)
    (h : ∀ ε > 0, ∀ᶠ r in 𝓝 t, ∀ y,
      ‖toSection I (riemannianVolumeMeasure I M g) (σ r) y -
        toSection I (riemannianVolumeMeasure I M g) (σ t) y -
          (r - t) • toSection I (riemannianVolumeMeasure I M g) τ y‖ ≤ ε * |r - t|) :
    HasDerivAt (fun r => positiveSmoothEmbedding C g (σ r))
      (positiveSmoothEmbedding C g τ) t := by
  let φ := (positiveSmoothEmbedding C g).toLinearMap.restrictScalars ℝ
  change HasDerivAt (fun r => φ (σ r)) (φ τ) t
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  let v := Real.sqrt ((riemannianVolumeMeasure I M g) Set.univ).toReal
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  let δ := c / (v + 1)
  have hδ : 0 < δ := div_pos hc (by positivity)
  filter_upwards [h δ hδ] with r hr
  have hb := originalPositiveSmoothL2_norm_le_constant C g (σ r - σ t - (r - t) • τ)
    (mul_nonneg hδ.le (abs_nonneg _)) (fun y => hr y)
  change ‖φ (σ r - σ t - (r - t) • τ)‖ ≤ δ * |r - t| * v at hb
  rw [map_sub, map_sub, map_smul] at hb
  rw [Real.norm_eq_abs]
  have hconst : δ * v ≤ c := by
    calc
      _ ≤ δ * (v + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
      _ = c := div_mul_cancel₀ _ (by positivity)
  exact hb.trans (by
    calc
      δ * |r - t| * v = (δ * v) * |r - t| := by ring
      _ ≤ c * |r - t| := mul_le_mul_of_nonneg_right hconst (abs_nonneg _))

/-- Pointwise original-fiber derivatives and their uniform continuity imply
an original-L2 derivative, by the mean value inequality on each fixed fiber. -/
theorem originalPositiveSmoothL2_hasDerivAt_of_uniform_derivative
    (σ σ' : ℝ → PositiveSmoothL2 C g) (t : ℝ)
    (hd : ∀ᶠ r in 𝓝 t, ∀ y,
      HasDerivAt (fun ρ => toSection I (riemannianVolumeMeasure I M g) (σ ρ) y)
        (toSection I (riemannianVolumeMeasure I M g) (σ' r) y) r)
    (h : ∀ ε > 0, ∀ᶠ r in 𝓝 t, ∀ y,
      ‖toSection I (riemannianVolumeMeasure I M g) (σ' r) y -
        toSection I (riemannianVolumeMeasure I M g) (σ' t) y‖ ≤ ε) :
    HasDerivAt (fun r => positiveSmoothEmbedding C g (σ r))
      (positiveSmoothEmbedding C g (σ' t)) t := by
  apply originalPositiveSmoothL2_hasDerivAt_of_uniform_remainder
  intro ε hε
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp (hd.and (h ε hε))
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun r hr y => ?_⟩
  have hin : ∀ ρ ∈ Set.uIcc t r, dist ρ t < δ := fun ρ hρ => by
    rw [Real.dist_eq] at hr ⊢
    exact (Set.abs_sub_left_of_mem_uIcc hρ).trans_lt hr
  exact norm_remainder_le_of_uniform_derivative
    (fun ρ => toSection I (riemannianVolumeMeasure I M g) (σ ρ) y)
    (fun ρ => toSection I (riemannianVolumeMeasure I M g) (σ' ρ) y) t r ε
    (fun ρ hρ => (hb (hin ρ hρ)).1 y) (fun ρ hρ => (hb (hin ρ hρ)).2 y)

/-- An actual pointwise derivative with jointly smooth derivative sections on
an OPEN time set has the same derivative in the original completed L2 space. -/
theorem originalPositiveSmoothL2_hasDerivAt_of_joint_derivative
    (σ σ' : ℝ → PositiveSmoothL2 C g) {J : Set ℝ} (hJ : IsOpen J)
    (hσ' : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun z : ℝ × M => (⟨z.2, toSection I (riemannianVolumeMeasure I M g) (σ' z.1) z.2⟩ :
        TotalSpace positiveSpinors C.positiveCore.Fiber)) (J ×ˢ Set.univ))
    (hd : ∀ t ∈ J, ∀ y,
      HasDerivAt (fun r => toSection I (riemannianVolumeMeasure I M g) (σ r) y)
        (toSection I (riemannianVolumeMeasure I M g) (σ' t) y) t)
    {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (fun r => positiveSmoothEmbedding C g (σ r))
      (positiveSmoothEmbedding C g (σ' t)) t := by
  let : IsContMDiffRiemannianBundle I ∞ positiveSpinors C.positiveCore.Fiber :=
    originalPositiveRealMetric
  apply originalPositiveSmoothL2_hasDerivAt_of_uniform_derivative C g σ σ' t
    (Filter.eventually_of_mem (hJ.mem_nhds ht) fun r hr y => hd r hr y)
  intro ε hε
  have hfixed : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun z : ℝ × M => (⟨z.2, toSection I (riemannianVolumeMeasure I M g) (σ' t) z.2⟩ :
        TotalSpace positiveSpinors C.positiveCore.Fiber)) (J ×ˢ Set.univ) :=
    ((toSection I (riemannianVolumeMeasure I M g) (σ' t)).contMDiff.comp contMDiff_snd).contMDiffOn
  have hdiff : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun z : ℝ × M => (⟨z.2, toSection I (riemannianVolumeMeasure I M g) (σ' z.1) z.2 -
        toSection I (riemannianVolumeMeasure I M g) (σ' t) z.2⟩ :
          TotalSpace positiveSpinors C.positiveCore.Fiber)) (J ×ˢ Set.univ) := by
    simpa only [neg_one_smul, sub_eq_add_neg] using
      hσ'.add_bundle ((contMDiffOn_const (c := (-1 : ℝ))).smul_bundle hfixed)
  have hnorm : ContinuousOn (fun z : ℝ × M =>
      ‖toSection I (riemannianVolumeMeasure I M g) (σ' z.1) z.2 -
        toSection I (riemannianVolumeMeasure I M g) (σ' t) z.2‖) (J ×ˢ Set.univ) := by
    simpa only [real_inner_self_eq_norm_sq, Real.sqrt_sq_eq_abs, abs_norm] using
      (hdiff.inner_bundle hdiff).continuousOn.sqrt
  have hevent := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := t)
    (P := fun r y => ‖toSection I (riemannianVolumeMeasure I M g) (σ' r) y -
      toSection I (riemannianVolumeMeasure I M g) (σ' t) y‖ < ε) (by
      intro y _
      exact (hnorm.continuousAt ((hJ.prod isOpen_univ).mem_nhds ⟨ht, Set.mem_univ y⟩)).eventually
        (gt_mem_nhds (by simpa using hε)))
  exact hevent.mono (fun _ hp y => (hp y (Set.mem_univ y)).le)

#check @originalPositiveSmoothL2_hasDerivAt_of_uniform_remainder
#print axioms originalPositiveSmoothL2_hasDerivAt_of_uniform_remainder
#check @originalPositiveSmoothL2_hasDerivAt_of_uniform_derivative
#print axioms originalPositiveSmoothL2_hasDerivAt_of_uniform_derivative
#check @originalPositiveSmoothL2_hasDerivAt_of_joint_derivative
#print axioms originalPositiveSmoothL2_hasDerivAt_of_joint_derivative

/-- A genuinely uniform original-fiber remainder gives the derivative in the
SAME completed L2 norm. This includes zero volume and the empty manifold. -/
theorem originalNegativeSmoothL2_hasDerivAt_of_uniform_remainder
    (σ : ℝ → NegativeSmoothL2 C g) (τ : NegativeSmoothL2 C g) (t : ℝ)
    (h : ∀ ε > 0, ∀ᶠ r in 𝓝 t, ∀ y,
      ‖toSection I (riemannianVolumeMeasure I M g) (σ r) y -
        toSection I (riemannianVolumeMeasure I M g) (σ t) y -
          (r - t) • toSection I (riemannianVolumeMeasure I M g) τ y‖ ≤ ε * |r - t|) :
    HasDerivAt (fun r => negativeSmoothEmbedding C g (σ r))
      (negativeSmoothEmbedding C g τ) t := by
  let φ := (negativeSmoothEmbedding C g).toLinearMap.restrictScalars ℝ
  change HasDerivAt (fun r => φ (σ r)) (φ τ) t
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  let v := Real.sqrt ((riemannianVolumeMeasure I M g) Set.univ).toReal
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  let δ := c / (v + 1)
  have hδ : 0 < δ := div_pos hc (by positivity)
  filter_upwards [h δ hδ] with r hr
  have hb := originalNegativeSmoothL2_norm_le_constant C g (σ r - σ t - (r - t) • τ)
    (mul_nonneg hδ.le (abs_nonneg _)) (fun y => hr y)
  change ‖φ (σ r - σ t - (r - t) • τ)‖ ≤ δ * |r - t| * v at hb
  rw [map_sub, map_sub, map_smul] at hb
  rw [Real.norm_eq_abs]
  have hconst : δ * v ≤ c := by
    calc
      _ ≤ δ * (v + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
      _ = c := div_mul_cancel₀ _ (by positivity)
  exact hb.trans (by
    calc
      δ * |r - t| * v = (δ * v) * |r - t| := by ring
      _ ≤ c * |r - t| := mul_le_mul_of_nonneg_right hconst (abs_nonneg _))

/-- Pointwise original-fiber derivatives and their uniform continuity imply
an original-L2 derivative, by the mean value inequality on each fixed fiber. -/
theorem originalNegativeSmoothL2_hasDerivAt_of_uniform_derivative
    (σ σ' : ℝ → NegativeSmoothL2 C g) (t : ℝ)
    (hd : ∀ᶠ r in 𝓝 t, ∀ y,
      HasDerivAt (fun ρ => toSection I (riemannianVolumeMeasure I M g) (σ ρ) y)
        (toSection I (riemannianVolumeMeasure I M g) (σ' r) y) r)
    (h : ∀ ε > 0, ∀ᶠ r in 𝓝 t, ∀ y,
      ‖toSection I (riemannianVolumeMeasure I M g) (σ' r) y -
        toSection I (riemannianVolumeMeasure I M g) (σ' t) y‖ ≤ ε) :
    HasDerivAt (fun r => negativeSmoothEmbedding C g (σ r))
      (negativeSmoothEmbedding C g (σ' t)) t := by
  apply originalNegativeSmoothL2_hasDerivAt_of_uniform_remainder
  intro ε hε
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp (hd.and (h ε hε))
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun r hr y => ?_⟩
  have hin : ∀ ρ ∈ Set.uIcc t r, dist ρ t < δ := fun ρ hρ => by
    rw [Real.dist_eq] at hr ⊢
    exact (Set.abs_sub_left_of_mem_uIcc hρ).trans_lt hr
  exact norm_remainder_le_of_uniform_derivative
    (fun ρ => toSection I (riemannianVolumeMeasure I M g) (σ ρ) y)
    (fun ρ => toSection I (riemannianVolumeMeasure I M g) (σ' ρ) y) t r ε
    (fun ρ hρ => (hb (hin ρ hρ)).1 y) (fun ρ hρ => (hb (hin ρ hρ)).2 y)

/-- An actual pointwise derivative with jointly smooth derivative sections on
an OPEN time set has the same derivative in the original completed L2 space. -/
theorem originalNegativeSmoothL2_hasDerivAt_of_joint_derivative
    (σ σ' : ℝ → NegativeSmoothL2 C g) {J : Set ℝ} (hJ : IsOpen J)
    (hσ' : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun z : ℝ × M => (⟨z.2, toSection I (riemannianVolumeMeasure I M g) (σ' z.1) z.2⟩ :
        TotalSpace negativeSpinors C.negativeCore.Fiber)) (J ×ˢ Set.univ))
    (hd : ∀ t ∈ J, ∀ y,
      HasDerivAt (fun r => toSection I (riemannianVolumeMeasure I M g) (σ r) y)
        (toSection I (riemannianVolumeMeasure I M g) (σ' t) y) t)
    {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (fun r => negativeSmoothEmbedding C g (σ r))
      (negativeSmoothEmbedding C g (σ' t)) t := by
  let : IsContMDiffRiemannianBundle I ∞ negativeSpinors C.negativeCore.Fiber :=
    originalNegativeRealMetric
  apply originalNegativeSmoothL2_hasDerivAt_of_uniform_derivative C g σ σ' t
    (Filter.eventually_of_mem (hJ.mem_nhds ht) fun r hr y => hd r hr y)
  intro ε hε
  have hfixed : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun z : ℝ × M => (⟨z.2, toSection I (riemannianVolumeMeasure I M g) (σ' t) z.2⟩ :
        TotalSpace negativeSpinors C.negativeCore.Fiber)) (J ×ˢ Set.univ) :=
    ((toSection I (riemannianVolumeMeasure I M g) (σ' t)).contMDiff.comp contMDiff_snd).contMDiffOn
  have hdiff : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun z : ℝ × M => (⟨z.2, toSection I (riemannianVolumeMeasure I M g) (σ' z.1) z.2 -
        toSection I (riemannianVolumeMeasure I M g) (σ' t) z.2⟩ :
          TotalSpace negativeSpinors C.negativeCore.Fiber)) (J ×ˢ Set.univ) := by
    simpa only [neg_one_smul, sub_eq_add_neg] using
      hσ'.add_bundle ((contMDiffOn_const (c := (-1 : ℝ))).smul_bundle hfixed)
  have hnorm : ContinuousOn (fun z : ℝ × M =>
      ‖toSection I (riemannianVolumeMeasure I M g) (σ' z.1) z.2 -
        toSection I (riemannianVolumeMeasure I M g) (σ' t) z.2‖) (J ×ˢ Set.univ) := by
    simpa only [real_inner_self_eq_norm_sq, Real.sqrt_sq_eq_abs, abs_norm] using
      (hdiff.inner_bundle hdiff).continuousOn.sqrt
  have hevent := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := t)
    (P := fun r y => ‖toSection I (riemannianVolumeMeasure I M g) (σ' r) y -
      toSection I (riemannianVolumeMeasure I M g) (σ' t) y‖ < ε) (by
      intro y _
      exact (hnorm.continuousAt ((hJ.prod isOpen_univ).mem_nhds ⟨ht, Set.mem_univ y⟩)).eventually
        (gt_mem_nhds (by simpa using hε)))
  exact hevent.mono (fun _ hp y => (hp y (Set.mem_univ y)).le)

#check @originalNegativeSmoothL2_hasDerivAt_of_uniform_remainder
#print axioms originalNegativeSmoothL2_hasDerivAt_of_uniform_remainder
#check @originalNegativeSmoothL2_hasDerivAt_of_uniform_derivative
#print axioms originalNegativeSmoothL2_hasDerivAt_of_uniform_derivative
#check @originalNegativeSmoothL2_hasDerivAt_of_joint_derivative
#print axioms originalNegativeSmoothL2_hasDerivAt_of_joint_derivative

end IndexTheory.SpinCIndex.ProTimeDependentL2Consumer
