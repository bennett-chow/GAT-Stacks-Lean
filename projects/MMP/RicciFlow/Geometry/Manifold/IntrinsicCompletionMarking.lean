/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Topology.MetricSpace.CompactCompletionMap
import DifferentialGeometry.Geometry.Metric.Distance.Topology
import DifferentialGeometry.Geometry.Metric.Path.Composition

/-!
# Native Riemannian derivative control and completion marking

The actual pointwise quadratic mfderiv bound controls native path lengths
and their infima, for unrelated source and target dimensions. The resulting
map extends uniquely to the actual intrinsic completion with exact image.
-/

noncomputable section
open Set Filter MeasureTheory Manifold Bundle UniformSpace
open scoped Topology ENNReal ContDiff

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]

/-- A literal quadratic bound on the actual derivative controls the original
Riemannian extended distances, without a local diffeomorphism hypothesis. -/
theorem riemannianEDistOf_map_le_of_quad_bound
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (f : M → N) (C : NNReal) (hC : 0 < C) (hf : ContMDiff I J 1 f)
    (hquad : ∀ x (v : TangentSpace I x),
      h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x v) ≤
        (C : ℝ) ^ 2 * g.inner x v v) (x y : M) :
    riemannianEDistOf h (f x) (f y) ≤ C * riemannianEDistOf g x y := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : RiemannianBundle (TangentSpace J : N → Type _) := ⟨h.toRiemannianMetric⟩
  have hnorm (z : M) (v : TangentSpace I z) :
      ‖mfderiv I J f z v‖ₑ ≤ (C : ENNReal) * ‖v‖ₑ := by
    have hs := Real.sqrt_le_sqrt (hquad z v)
    rw [Real.sqrt_mul (sq_nonneg (C : ℝ)), Real.sqrt_sq C.coe_nonneg] at hs
    have hb := ENNReal.ofReal_le_ofReal hs
    have hn (z : M) (v : TangentSpace I z) :
        ENNReal.ofReal (Real.sqrt (g.inner z v v)) = ‖v‖ₑ := by
      rw [← ofReal_norm, norm_eq_sqrt_real_inner]
      rfl
    have hn' (z : N) (v : TangentSpace J z) :
        ENNReal.ofReal (Real.sqrt (h.inner z v v)) = ‖v‖ₑ := by
      rw [← ofReal_norm, norm_eq_sqrt_real_inner]
      rfl
    simpa only [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal, hn, hn'] using hb
  have hpath (γ : ℝ → M) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 1)) :
      riemannianEDist J (f (γ 0)) (f (γ 1)) ≤ (C : ENNReal) * pathELength I γ 0 1 := by
    have hmap : ContMDiffOn 𝓘(ℝ, ℝ) J 1 (f ∘ γ) (Icc 0 1) :=
      hf.comp_contMDiffOn hγ
    apply (riemannianEDist_le_pathELength hmap rfl rfl zero_le_one).trans
    apply pathELength_comp_le_of_enorm_mfderiv_le f C
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact (hγ.contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt one_ne_zero
    · exact Eventually.of_forall fun _ => hf.mdifferentiable (by norm_num) _
    · exact Eventually.of_forall fun t => hnorm (γ t) _
  have hC0 : (C : ENNReal) ≠ 0 := by exact_mod_cast hC.ne'
  change riemannianEDist J (f x) (f y) ≤ (C : ENNReal) * riemannianEDist I x y
  conv_rhs => rw [riemannianEDist]
  rw [ENNReal.mul_iInf_of_ne hC0 ENNReal.coe_ne_top]
  apply le_iInf
  intro γ
  rw [ENNReal.mul_iInf_of_ne hC0 ENNReal.coe_ne_top]
  apply le_iInf
  intro hγ
  rw [lintegral_norm_mfderiv_Icc_eq_pathELength_projIcc]
  have hb := hpath (γ ∘ projIcc 0 1 zero_le_one)
    (hγ.comp_contMDiffOn contMDiffOn_projIcc)
  simp only [Function.comp_apply, projIcc_left, projIcc_right] at hb
  change riemannianEDist J (f (γ 0)) (f (γ 1)) ≤ _ at hb
  simpa only [γ.source, γ.target] using hb

/-- The actual intrinsic completion marking is uniquely determined, and its
image is exactly the closure of the original image in the target manifold. -/
theorem exists_unique_intrinsic_completion_marking
    [FiniteDimensional ℝ E] [T2Space M] [PreconnectedSpace M]
    [CompactSpace N] [T2Space N] [PreconnectedSpace N]
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (f : M → N) (C : NNReal) (hC : 0 < C) (hf : ContMDiff I J 1 f)
    (hquad : ∀ x (v : TangentSpace I x),
      h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x v) ≤
        (C : ℝ) ^ 2 * g.inner x v v) :
    let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
    let : PseudoMetricSpace M := g.toPseudoMetricSpace
    let : PseudoMetricSpace N := h.toPseudoMetricSpace
    let : MetricSpace N := MetricSpace.ofT0PseudoMetricSpace N
    CompactSpace (Completion M) →
    ∃ mark : Completion M → N, LipschitzWith C mark ∧
      (∀ x : M, mark (x : Completion M) = f x) ∧
      range mark = closure (range f) ∧
      ∀ Ψ : Completion M → N, Continuous Ψ →
        (∀ x : M, Ψ (x : Completion M) = f x) → Ψ = mark := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : PseudoMetricSpace N := h.toPseudoMetricSpace
  let : MetricSpace N := MetricSpace.ofT0PseudoMetricSpace N
  dsimp only
  intro hc
  let := hc
  have hLip : LipschitzWith C f := fun x y =>
    riemannianEDistOf_map_le_of_quad_bound g h f C hC hf hquad x y
  exact hLip.exists_unique_completion_extension_of_compact

end DifferentialGeometry
