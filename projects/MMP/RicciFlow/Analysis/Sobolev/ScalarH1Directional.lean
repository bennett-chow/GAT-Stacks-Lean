/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarGlobalWeakGradient
import RicciFlow.Analysis.Sobolev.ScalarGlobalGradientEnergy

/-! # Actual scalar H1 directional derivatives -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry CovariantDerivative
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology InnerProductSpace NNReal BigOperators
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Directional differentiation uses the actual canonical scalar gradient and physical energy. -/
def scalarH1DirectionalContract (g : SmoothRiemannianMetric I M)
    (V : compactlySupportedSmoothTangentSections (I := I) (M := M)) : Prop :=
  (∃ B : ℝ, 0 ≤ B ∧ ∀ x, Real.sqrt (g.inner x (V.val x) (V.val x)) ≤ B) ∧
    ∃! D : TensorH1Compl g 0 0 →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g),
      (∀ u, D u =ᵐ[riemannianVolumeMeasure I M g]
        fun x => g.inner x (scalarGlobalGradient g u x) (V.val x)) ∧
      (∀ B : ℝ, 0 ≤ B → (∀ x, Real.sqrt (g.inner x (V.val x) (V.val x)) ≤ B) →
        (∀ u, ‖D u‖ ^ 2 ≤ B ^ 2 * (‖u‖ ^ 2 - ‖scalarH1ToL2 g u‖ ^ 2)) ∧ ‖D‖ ≤ B) ∧
      ∀ S : SmoothCcTensorH1 g 0 0,
        D (smoothToTensorH1Compl g 0 0 S) =ᵐ[riemannianVolumeMeasure I M g]
          fun x => mvfderiv I (TensorRSField.scalar0 S.toCcTensor.toSection) x (V.val x)

private abbrev Core := compactlySupportedSmoothTangentSections (I := I) (M := M)
open private raw_norm_sq from RicciFlow.Analysis.Sobolev.ScalarGlobalGradientEnergy

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma field_bound (g : SmoothRiemannianMetric I M) (V : Core (I := I) (M := M)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, Real.sqrt (g.inner x (V.val x) (V.val x)) ≤ B := by
  have hs : HasCompactSupport (fun x => g.inner x (V.val x) (V.val x)) := by
    apply V.property.mono
    intro x hx hz
    apply hx
    change g.inner x (V.val x) (V.val x) = 0
    have hzV : V.val x = 0 := by
      apply (tangentSpaceModelContinuousLinearEquiv (I := I) x).injective
      rw [map_zero]
      exact hz
    rw [hzV, map_zero]
  have hc := (TangentBundle.continuous_g_inner_of_smooth_sections g V.val V.val).sqrt
  obtain ⟨B, hB⟩ := (hs.comp_left Real.sqrt_zero).exists_bound_of_continuous hc
  refine ⟨max B 0, le_max_right _ _, fun x => ?_⟩
  exact (le_abs_self _).trans ((hB x).trans (le_max_left _ _))

private abbrev raw (g : SmoothRiemannianMetric I M) (V : Core (I := I) (M := M))
    (u : TensorH1Compl g 0 0) (x : M) :=
  g.inner x (scalarGlobalGradient g u x) (V.val x)

private lemma raw_bound (g : SmoothRiemannianMetric I M) (V : Core (I := I) (M := M))
    (B : ℝ) (hb : ∀ x, Real.sqrt (g.inner x (V.val x) (V.val x)) ≤ B)
    (u : TensorH1Compl g 0 0) (x : M) :
    |raw g V u x| ≤ B * Real.sqrt (g.inner x
      (scalarGlobalGradient g u x) (scalarGlobalGradient g u x)) := by
  have h := g.abs_metric_inner_le_sqrt_metric_quadratic x (scalarGlobalGradient g u x) (V.val x)
  calc
    _ ≤ Real.sqrt (g.inner x (scalarGlobalGradient g u x) (scalarGlobalGradient g u x)) *
        Real.sqrt (g.inner x (V.val x) (V.val x)) := h
    _ ≤ Real.sqrt (g.inner x (scalarGlobalGradient g u x) (scalarGlobalGradient g u x)) * B :=
      mul_le_mul_of_nonneg_left (hb x) (Real.sqrt_nonneg _)
    _ = _ := mul_comm _ _

private lemma directional_memLp (g : SmoothRiemannianMetric I M)
    (V : Core (I := I) (M := M)) (u : TensorH1Compl g 0 0) :
    MemLp (raw g V u) 2 (riemannianVolumeMeasure I M g) := by
  obtain ⟨B, _hB, hb⟩ := field_bound g V
  apply ((scalarGlobalGradient_energy g u).2.1.const_mul B).mono'
    (scalarGlobalGradient_pairing_aestronglyMeasurable g u V.val)
  exact ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using raw_bound g V B hb u x)

private def directionalLinear (g : SmoothRiemannianMetric I M)
    (V : Core (I := I) (M := M)) :
    TensorH1Compl g 0 0 →ₗ[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g) where
  toFun u := (directional_memLp g V u).toLp _
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(directional_memLp g V (u + v)).coeFn_toLp,
      Lp.coeFn_add ((directional_memLp g V u).toLp _)
        ((directional_memLp g V v).toLp _),
      (directional_memLp g V u).coeFn_toLp, (directional_memLp g V v).coeFn_toLp,
      scalarGlobalGradient_add g u v] with x hx ha hu hv hg
    change scalarGlobalGradient g (u + v) x =
      scalarGlobalGradient g u x + scalarGlobalGradient g v x at hg
    rw [hx, ha, Pi.add_apply, hu, hv]
    simp only [raw, hg, map_add, add_apply]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [(directional_memLp g V (c • u)).coeFn_toLp,
      Lp.coeFn_smul c ((directional_memLp g V u).toLp _),
      (directional_memLp g V u).coeFn_toLp, scalarGlobalGradient_smul g c u]
      with x hx hc hu hg
    change scalarGlobalGradient g (c • u) x = c • scalarGlobalGradient g u x at hg
    rw [RingHom.id_apply, hx, hc, Pi.smul_apply, hu]
    simp only [raw, hg, map_smul, smul_apply, smul_eq_mul]

private lemma directional_energy (g : SmoothRiemannianMetric I M)
    (V : Core (I := I) (M := M)) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ x, Real.sqrt (g.inner x (V.val x) (V.val x)) ≤ B)
    (u : TensorH1Compl g 0 0) :
    ‖directionalLinear g V u‖ ^ 2 ≤ B ^ 2 * (‖u‖ ^ 2 - ‖scalarH1ToL2 g u‖ ^ 2) := by
  have he := scalarGlobalGradient_energy g u
  have hp (x : M) : raw g V u x ^ 2 ≤ B ^ 2 *
      g.inner x (scalarGlobalGradient g u x) (scalarGlobalGradient g u x) := by
    have hh := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hB (Real.sqrt_nonneg _))).mpr
      (raw_bound g V B hb u x)
    simpa only [sq_abs, mul_pow,
      Real.sq_sqrt (metric_inner_self_nonneg g x _)] using hh
  change ‖(directional_memLp g V u).toLp (raw g V u)‖ ^ 2 ≤ _
  rw [raw_norm_sq]
  calc
    _ ≤ ∫ x, B ^ 2 * g.inner x (scalarGlobalGradient g u x)
        (scalarGlobalGradient g u x) ∂riemannianVolumeMeasure I M g :=
      integral_mono (directional_memLp g V u).integrable_sq (he.1.const_mul _) hp
    _ = _ := by
      rw [integral_const_mul]
      congr 1
      linarith [he.2.2]

private lemma directional_norm (g : SmoothRiemannianMetric I M)
    (V : Core (I := I) (M := M)) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ x, Real.sqrt (g.inner x (V.val x) (V.val x)) ≤ B)
    (u : TensorH1Compl g 0 0) : ‖directionalLinear g V u‖ ≤ B * ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB (norm_nonneg _))).mp
  rw [mul_pow]
  exact (directional_energy g V B hB hb u).trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (sq_nonneg B))

/-- The canonical scalar gradient yields the unique actual completed directional derivative. -/
theorem scalar_h1_directional (g : SmoothRiemannianMetric I M)
    (V : Core (I := I) (M := M)) : scalarH1DirectionalContract g V := by
  obtain ⟨B, hB, hb⟩ := field_bound g V
  let D := (directionalLinear g V).mkContinuous B (directional_norm g V B hB hb)
  have hD (u : TensorH1Compl g 0 0) :
      D u =ᵐ[riemannianVolumeMeasure I M g] raw g V u :=
    (directional_memLp g V u).coeFn_toLp
  refine ⟨⟨B, hB, hb⟩, D, ⟨hD, ?_, ?_⟩, ?_⟩
  · intro C hC hc
    exact ⟨directional_energy g V C hC hc,
      ContinuousLinearMap.opNorm_le_bound D hC (directional_norm g V C hC hc)⟩
  · intro S
    filter_upwards [hD (smoothToTensorH1Compl g 0 0 S),
      scalarGlobalGradient_apply_core g S] with x hx hg
    change scalarGlobalGradient g (smoothToTensorH1Compl g 0 0 S) x =
      gradFun g (TensorRSField.scalar0 S.toCcTensor.toSection) x at hg
    rw [hx]
    change g.inner x (scalarGlobalGradient g (smoothToTensorH1Compl g 0 0 S) x) (V.val x) = _
    rw [hg]
    exact inner_gradFun g _ x (V.val x)
  · intro D' hD'
    apply ContinuousLinearMap.ext
    intro u
    exact Lp.ext ((hD'.1 u).trans (hD u).symm)

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
