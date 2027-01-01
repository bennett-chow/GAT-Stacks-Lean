import SpinCIndex.evidence.ProSmoothL2NormConsumer
import SpinCIndex.evidence.ProHermitianMetricConsumer
import DifferentialGeometry.Bundle.Section
import SpinCIndex.evidence.ProTimeDependentL2Consumer

/-! Original L2 derivatives from an actual OPEN time-parameter family.

The derivative sections are supplied only on the true open time domain.
Their joint smoothness yields the required uniform fiber continuity. -/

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
open IndexTheory.SpinCIndex.ProTimeDependentL2Consumer
namespace IndexTheory.SpinCIndex.ProOpenTimeL2Consumer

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

/-- Open-domain derivative sections suffice for the SAME original-L2 time
derivative; no regularity outside that domain is required. -/
theorem originalPositiveSmoothL2_hasDerivAt_of_open_time
    (J : TopologicalSpace.Opens ℝ) (σ : ℝ → PositiveSmoothL2 C g)
    (τ : J → PositiveSmoothL2 C g)
    (hτ : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun z : J × M => (⟨z.2, toSection I (riemannianVolumeMeasure I M g) (τ z.1) z.2⟩ :
        TotalSpace positiveSpinors C.positiveCore.Fiber)))
    (hd : ∀ r : J, ∀ y,
      HasDerivAt (fun ρ => toSection I (riemannianVolumeMeasure I M g) (σ ρ) y)
        (toSection I (riemannianVolumeMeasure I M g) (τ r) y) (r : ℝ)) (t : J) :
    HasDerivAt (fun r => positiveSmoothEmbedding C g (σ r))
      (positiveSmoothEmbedding C g (τ t)) (t : ℝ) := by
  classical
  let : IsContMDiffRiemannianBundle I ∞ positiveSpinors C.positiveCore.Fiber :=
    originalPositiveRealMetric
  let σ' : ℝ → PositiveSmoothL2 C g := fun r => if hr : r ∈ J then τ ⟨r, hr⟩ else 0
  have hσ' (r : J) : σ' (r : ℝ) = τ r := by simp [σ', r.property]
  have hmap : Filter.map (Subtype.val : J → ℝ) (𝓝 t) = 𝓝 (t : ℝ) :=
    map_nhds_subtype_coe_eq_nhds t.property (J.isOpen.mem_nhds t.property)
  rw [← hσ' t]
  apply originalPositiveSmoothL2_hasDerivAt_of_uniform_derivative C g σ σ' (t : ℝ)
  · rw [← hmap]
    simp only [Filter.eventually_map]
    filter_upwards [] with r y
    simpa only [hσ'] using hd r y
  · intro ε hε
    have hfixed : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
        (fun z : J × M => (⟨z.2, toSection I (riemannianVolumeMeasure I M g) (τ t) z.2⟩ :
          TotalSpace positiveSpinors C.positiveCore.Fiber)) :=
      (toSection I (riemannianVolumeMeasure I M g) (τ t)).contMDiff.comp contMDiff_snd
    have hdiff : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
        (fun z : J × M => (⟨z.2, toSection I (riemannianVolumeMeasure I M g) (τ z.1) z.2 -
          toSection I (riemannianVolumeMeasure I M g) (τ t) z.2⟩ :
            TotalSpace positiveSpinors C.positiveCore.Fiber)) := by
      simpa only [neg_one_smul, sub_eq_add_neg] using
        hτ.add_bundle ((contMDiff_const (c := (-1 : ℝ))).smul_bundle hfixed)
    have hnorm : Continuous (fun z : J × M =>
        ‖toSection I (riemannianVolumeMeasure I M g) (τ z.1) z.2 -
          toSection I (riemannianVolumeMeasure I M g) (τ t) z.2‖) := by
      simpa only [real_inner_self_eq_norm_sq, Real.sqrt_sq_eq_abs, abs_norm] using
        (hdiff.inner_bundle hdiff).continuous.sqrt
    have hevent := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := t)
      (P := fun r y => ‖toSection I (riemannianVolumeMeasure I M g) (τ r) y -
        toSection I (riemannianVolumeMeasure I M g) (τ t) y‖ < ε)
      (fun y _ => hnorm.continuousAt.eventually (gt_mem_nhds (by simpa using hε)))
    rw [← hmap]
    simp only [Filter.eventually_map]
    filter_upwards [hevent] with r hr y
    simpa only [hσ'] using (hr y (Set.mem_univ y)).le

#check @originalPositiveSmoothL2_hasDerivAt_of_open_time
#print axioms originalPositiveSmoothL2_hasDerivAt_of_open_time

/-- Open-domain derivative sections suffice for the SAME original-L2 time
derivative; no regularity outside that domain is required. -/
theorem originalNegativeSmoothL2_hasDerivAt_of_open_time
    (J : TopologicalSpace.Opens ℝ) (σ : ℝ → NegativeSmoothL2 C g)
    (τ : J → NegativeSmoothL2 C g)
    (hτ : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun z : J × M => (⟨z.2, toSection I (riemannianVolumeMeasure I M g) (τ z.1) z.2⟩ :
        TotalSpace negativeSpinors C.negativeCore.Fiber)))
    (hd : ∀ r : J, ∀ y,
      HasDerivAt (fun ρ => toSection I (riemannianVolumeMeasure I M g) (σ ρ) y)
        (toSection I (riemannianVolumeMeasure I M g) (τ r) y) (r : ℝ)) (t : J) :
    HasDerivAt (fun r => negativeSmoothEmbedding C g (σ r))
      (negativeSmoothEmbedding C g (τ t)) (t : ℝ) := by
  classical
  let : IsContMDiffRiemannianBundle I ∞ negativeSpinors C.negativeCore.Fiber :=
    originalNegativeRealMetric
  let σ' : ℝ → NegativeSmoothL2 C g := fun r => if hr : r ∈ J then τ ⟨r, hr⟩ else 0
  have hσ' (r : J) : σ' (r : ℝ) = τ r := by simp [σ', r.property]
  have hmap : Filter.map (Subtype.val : J → ℝ) (𝓝 t) = 𝓝 (t : ℝ) :=
    map_nhds_subtype_coe_eq_nhds t.property (J.isOpen.mem_nhds t.property)
  rw [← hσ' t]
  apply originalNegativeSmoothL2_hasDerivAt_of_uniform_derivative C g σ σ' (t : ℝ)
  · rw [← hmap]
    simp only [Filter.eventually_map]
    filter_upwards [] with r y
    simpa only [hσ'] using hd r y
  · intro ε hε
    have hfixed : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
        (fun z : J × M => (⟨z.2, toSection I (riemannianVolumeMeasure I M g) (τ t) z.2⟩ :
          TotalSpace negativeSpinors C.negativeCore.Fiber)) :=
      (toSection I (riemannianVolumeMeasure I M g) (τ t)).contMDiff.comp contMDiff_snd
    have hdiff : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
        (fun z : J × M => (⟨z.2, toSection I (riemannianVolumeMeasure I M g) (τ z.1) z.2 -
          toSection I (riemannianVolumeMeasure I M g) (τ t) z.2⟩ :
            TotalSpace negativeSpinors C.negativeCore.Fiber)) := by
      simpa only [neg_one_smul, sub_eq_add_neg] using
        hτ.add_bundle ((contMDiff_const (c := (-1 : ℝ))).smul_bundle hfixed)
    have hnorm : Continuous (fun z : J × M =>
        ‖toSection I (riemannianVolumeMeasure I M g) (τ z.1) z.2 -
          toSection I (riemannianVolumeMeasure I M g) (τ t) z.2‖) := by
      simpa only [real_inner_self_eq_norm_sq, Real.sqrt_sq_eq_abs, abs_norm] using
        (hdiff.inner_bundle hdiff).continuous.sqrt
    have hevent := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := t)
      (P := fun r y => ‖toSection I (riemannianVolumeMeasure I M g) (τ r) y -
        toSection I (riemannianVolumeMeasure I M g) (τ t) y‖ < ε)
      (fun y _ => hnorm.continuousAt.eventually (gt_mem_nhds (by simpa using hε)))
    rw [← hmap]
    simp only [Filter.eventually_map]
    filter_upwards [hevent] with r hr y
    simpa only [hσ'] using (hr y (Set.mem_univ y)).le

#check @originalNegativeSmoothL2_hasDerivAt_of_open_time
#print axioms originalNegativeSmoothL2_hasDerivAt_of_open_time

end IndexTheory.SpinCIndex.ProOpenTimeL2Consumer
