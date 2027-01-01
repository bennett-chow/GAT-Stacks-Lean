/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import DifferentialGeometry.Geometry.Operator.Gradient.LipschitzBound
import DifferentialGeometry.Geometry.Metric.SmoothLipschitz
import DifferentialGeometry.Analysis.Integration.Measure.Gradient
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.DenseEmbedding

/-!
# Probability energy bounds and completed heat-test Lipschitz estimates

The cross-surgery energy inequality is an input. The physical gradient bound and
the Lipschitz estimate on the densely marked completion are conclusions.
-/
noncomputable section

open Bundle Manifold MeasureTheory Set
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian
open scoped ENNReal Manifold NNReal Topology ContDiff

namespace DifferentialGeometry.Geometry.Metric

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [I.Boundaryless] [T2Space N] [LindelofSpace N]
  [MeasurableSpace N] [BorelSpace N]

/-- An intrinsic unit test has measurable physical energy at most one in every probability row. -/
theorem probability_gradient_energy_le_one
    (g : SmoothRiemannianMetric I N) (f : N → ℝ)
    (hf : ∀ p q, edist (f p) (f q) ≤ riemannianEDistOf g p q)
    (ν : ProbabilityMeasure N) :
    Measurable (normGradSqFun g f) ∧
    Integrable (normGradSqFun g f) (ν : Measure N) ∧
    (∀ p, 0 ≤ normGradSqFun g f p ∧ normGradSqFun g f p ≤ 1) ∧
    0 ≤ (∫ p, normGradSqFun g f p ∂(ν : Measure N)) ∧
    (∫ p, normGradSqFun g f p ∂(ν : Measure N)) ≤ 1 := by
  have hm : Measurable (normGradSqFun g f) :=
    Analysis.measurable_inner_gradFun g f f
  have hb (p : N) : 0 ≤ normGradSqFun g f p ∧ normGradSqFun g f p ≤ 1 := by
    have h0 := normGradSqFun_nonneg g f p
    have hs : Real.sqrt (normGradSqFun g f p) ≤ 1 := by
      simpa only [normGradSqFun_def, ENNReal.coe_one, one_mul, NNReal.coe_one] using
        grad_norm_le_lip_all g (L := 1) (x := p) (by simpa using hf)
    exact ⟨h0, by nlinarith [Real.sq_sqrt h0, Real.sqrt_nonneg (normGradSqFun g f p)]⟩
  have hi : Integrable (normGradSqFun g f) (ν : Measure N) :=
    (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun p => by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (hb p).1] using (hb p).2))
  refine ⟨hm, hi, hb, integral_nonneg (fun p => (hb p).1), ?_⟩
  calc
    _ ≤ ∫ _ : N, (1 : ℝ) ∂(ν : Measure N) :=
      integral_mono hi (integrable_const _) (fun p => (hb p).2)
    _ = 1 := by simp

section Completion
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {E' H' M X : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M] [MetricSpace X]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem completed_test_lipschitz
    (h : SmoothRiemannianMetric J M) (i : M → X) (hi : DenseRange i)
    (hd : ∀ p q, riemannianEDistOf h p q = edist (i p) (i q))
    (F : C(X, ℝ)) (hF : ContMDiff J 𝓘(ℝ, ℝ) 1 (fun p => F (i p)))
    (hgrad : ∀ p, Real.sqrt (normGradSqFun h (fun q => F (i q)) p) ≤ 1) :
    LipschitzWith 1 F ∧ ∀ x x', |F x - F x'| ≤ dist x x' := by
  have hreg (p q : M) : edist (F (i p)) (F (i q)) ≤ edist (i p) (i q) := by
    have hder (p : M) (v : TangentSpace J p) :
        ‖(mfderiv J 𝓘(ℝ, ℝ) (fun q => F (i q)) p v : ℝ)‖ ≤
          (1 : ℝ≥0) * Real.sqrt (h.inner p v v) := by
      change |(show ℝ from mfderiv J 𝓘(ℝ, ℝ) (fun q => F (i q)) p v)| ≤
        (1 : ℝ) * Real.sqrt (h.inner p v v)
      rw [← inner_gradFun h (fun q => F (i q)) p v]
      exact (abs_inner_le_sqrt_mul_sqrt h p _ v).trans
        (mul_le_mul_of_nonneg_right (hgrad p) (Real.sqrt_nonneg _))
    have ht := Geometry.edist_map_le_of_metric_mfderiv_bound h
      (C := 1) (by norm_num) hF hder p q
    simpa only [ENNReal.coe_one, one_mul, hd] using ht
  have hdist (x x' : X) : |F x - F x'| ≤ dist x x' := by
    refine hi.induction_on₂ (p := fun x x' => |F x - F x'| ≤ dist x x') ?_ ?_ x x'
    · exact isClosed_le
        (((F.continuous.comp continuous_fst).sub
          (F.continuous.comp continuous_snd)).abs)
        (continuous_fst.dist continuous_snd)
    · intro p q
      simpa only [edist_dist, Real.dist_eq, ENNReal.ofReal_le_ofReal_iff dist_nonneg]
        using hreg p q
  refine ⟨LipschitzWith.of_dist_le_mul (fun x x' => ?_), hdist⟩
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hdist x x'

variable {Y : Type*} [Nonempty Y]

/-- The same probability-row energy inequality forces the completed test to be unit Lipschitz. -/
theorem completed_heat_test_lipschitz
    (g : SmoothRiemannianMetric I N) (h : SmoothRiemannianMetric J M)
    (i : M → X) (hi : DenseRange i)
    (hd : ∀ p q, riemannianEDistOf h p q = edist (i p) (i q))
    (ν : Y → ProbabilityMeasure N) (f : N → ℝ)
    (hf : ∀ p q, edist (f p) (f q) ≤ riemannianEDistOf g p q)
    (F : C(X, ℝ)) (hF : ContMDiff J 𝓘(ℝ, ℝ) 1 (fun p => F (i p)))
    (henergy : ∀ p, normGradSqFun h (fun q => F (i q)) p ≤
      sSup (Set.range (fun y => ∫ q, normGradSqFun g f q ∂(ν y : Measure N)))) :
    BddAbove (Set.range (fun y => ∫ q, normGradSqFun g f q ∂(ν y : Measure N))) ∧
    0 ≤ sSup (Set.range (fun y => ∫ q, normGradSqFun g f q ∂(ν y : Measure N))) ∧
    sSup (Set.range (fun y => ∫ q, normGradSqFun g f q ∂(ν y : Measure N))) ≤ 1 ∧
    (∀ p, Real.sqrt (normGradSqFun h (fun q => F (i q)) p) ≤ 1) ∧
    LipschitzWith 1 F ∧ (∀ x x', |F x - F x'| ≤ dist x x') := by
  have hrow (y : Y) := probability_gradient_energy_le_one g f hf (ν y)
  have hb : BddAbove (Set.range (fun y => ∫ q, normGradSqFun g f q ∂(ν y : Measure N))) := by
    refine ⟨1, ?_⟩
    rintro z ⟨y, rfl⟩
    exact (hrow y).2.2.2.2
  have hzero : 0 ≤ sSup (Set.range (fun y => ∫ q, normGradSqFun g f q ∂(ν y : Measure N))) :=
    (hrow (Classical.arbitrary Y)).2.2.2.1.trans
      (le_csSup hb ⟨Classical.arbitrary Y, rfl⟩)
  have hone : sSup (Set.range (fun y => ∫ q, normGradSqFun g f q ∂(ν y : Measure N))) ≤ 1 := by
    apply csSup_le (Set.range_nonempty _)
    rintro z ⟨y, rfl⟩
    exact (hrow y).2.2.2.2
  have hgrad (p : M) : Real.sqrt (normGradSqFun h (fun q => F (i q)) p) ≤ 1 := by
    exact (Real.sqrt_le_sqrt ((henergy p).trans hone)).trans_eq Real.sqrt_one
  exact ⟨hb, hzero, hone, hgrad, completed_test_lipschitz h i hi hd F hF hgrad⟩

end Completion
end DifferentialGeometry.Geometry.Metric
