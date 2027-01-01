/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Measure.ContinuousIntrinsicNet
import RicciFlow.Geometry.Metric.SmoothMetricTopology

/-!
# Common intrinsic nets from smooth convergence of the actual metrics

The existing smooth metric topology controls genuine component jets. Evaluation
on the actual tangent bundle is continuous. A convergent sequence together with
its limit is compact in that metric-field topology, even when the manifold is
not compact; hence it has the local bounds required for one common finite net.
-/

noncomputable section
open Set Filter Manifold MeasureTheory UniformSpace Bundle
open scoped Topology ContDiff ENNReal

namespace DifferentialGeometry
open Tensor0SBundle

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

namespace SmoothRiemannianMetric

/-- A continuous family in the existing smooth metric topology has continuous
quadratic evaluation on the original tangent bundle. -/
theorem continuous_inner_self_tangent
    {P : Type*} [TopologicalSpace P]
    (g : P → SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : Continuous g) :
    Continuous (fun q : P × TangentBundle 𝓘(ℝ, E) M =>
      (g q.1).inner q.2.proj q.2.2 q.2.2) := by
  have hb : Continuous (fun q : P × TangentBundle 𝓘(ℝ, E) M => q.2.proj) :=
    (FiberBundle.continuous_proj E (TangentSpace 𝓘(ℝ, E))).comp continuous_snd
  have ht : Continuous (fun q : P × TangentBundle 𝓘(ℝ, E) M =>
      TotalSpace.mk' (Tensor0SModel 2 ℝ E) q.2.proj (metricTensorField (g q.1) q.2.proj)) :=
    SmoothTensorTopology.continuous_eval.comp
      (((continuous_metricTensorField.comp hg).comp continuous_fst).prodMk hb)
  have hv (i : Fin 2) : Continuous (fun q : P × TangentBundle 𝓘(ℝ, E) M =>
      TotalSpace.mk' E q.2.proj q.2.2) := continuous_snd
  have he := TensorMultilinear.continuous_section_apply_base
    (fun q : P × TangentBundle 𝓘(ℝ, E) M => q.2.proj) hb
    (fun q => metricTensorField (g q.1) q.2.proj) ht
    (fun (_ : Fin 2) q => q.2.2) hv
  convert he using 1
  funext q
  change (g q.1).inner q.2.proj q.2.2 q.2.2 =
    (g q.1).inner q.2.proj q.2.2 q.2.2
  rfl

end SmoothRiemannianMetric

namespace Geometry.Measure
open Integral.Measure
variable [T2Space M]

/-- Smooth convergence supplies one compact-set quadratic bound for every
source metric and the actual terminal metric. -/
theorem exists_uniform_metric_quad_bound_of_tendsto
    (g : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (g₀ gRef : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : Tendsto g atTop (𝓝 g₀)) {K : Set M} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧
      (∀ x ∈ K, ∀ v : TangentSpace 𝓘(ℝ, E) x,
        g₀.inner x v v ≤ C ^ 2 * gRef.inner x v v) ∧
      ∀ n x, x ∈ K → ∀ v : TangentSpace 𝓘(ℝ, E) x,
        (g n).inner x v v ≤ C ^ 2 * gRef.inner x v v := by
  let S := insert g₀ (range g)
  let : CompactSpace S := isCompact_iff_compactSpace.mp hg.isCompact_insert_range
  have hc := SmoothRiemannianMetric.continuous_inner_self_tangent
    (fun p : S => p.val) continuous_subtype_val
  obtain ⟨C, hC, hb⟩ := exists_uniform_metric_quad_bound_on_compact
    (fun p : S => p.val) gRef hc hK
  exact ⟨C, hC, hb ⟨g₀, mem_insert _ _⟩, fun n =>
    hb ⟨g n, mem_insert_of_mem _ (mem_range_self n)⟩⟩

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual smooth convergence and physical volume bounds give one finite set of
original centers for the terminal completion and every source completion. -/
theorem exists_common_finite_intrinsic_net_of_tendsto
    [SigmaCompactSpace M] [PreconnectedSpace M]
    (g : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (g₀ gRef : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : Tendsto g atTop (𝓝 g₀))
    (Ω : MeasureTheory.Measure M) [IsFiniteMeasure Ω]
    {r b : ℝ} (hr : 0 < r) (hb : 0 < b)
    (hdom₀ : riemannianVolumeMeasure 𝓘(ℝ, E) M g₀ ≤ Ω)
    (hdom : ∀ n, riemannianVolumeMeasure 𝓘(ℝ, E) M (g n) ≤ Ω)
    (hlower₀ : ∀ x : M, ENNReal.ofReal b ≤
      riemannianVolumeMeasure 𝓘(ℝ, E) M g₀
        {y | riemannianEDistOf g₀ x y < ENNReal.ofReal (r / 4)})
    (hlower : ∀ n (x : M), ENNReal.ofReal b ≤
      riemannianVolumeMeasure 𝓘(ℝ, E) M (g n)
        {y | riemannianEDistOf (g n) x y < ENNReal.ofReal (r / 4)}) :
    let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
    ∃ A : Finset M,
      (let : PseudoMetricSpace M := g₀.toPseudoMetricSpace
       ∀ z : Completion M, ∃ x ∈ A, dist z (x : Completion M) < r) ∧
      ∀ n,
        let : PseudoMetricSpace M := (g n).toPseudoMetricSpace
        ∀ z : Completion M, ∃ x ∈ A, dist z (x : Completion M) < r := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
  dsimp only
  let S := insert g₀ (range g)
  let : CompactSpace S := isCompact_iff_compactSpace.mp hg.isCompact_insert_range
  let : Nonempty S := ⟨⟨g₀, mem_insert _ _⟩⟩
  have hc := SmoothRiemannianMetric.continuous_inner_self_tangent
    (fun p : S => p.val) continuous_subtype_val
  have hdomS (p : S) : riemannianVolumeMeasure 𝓘(ℝ, E) M p.val ≤ Ω := by
    rcases p.property with h | ⟨n, h⟩
    · simpa only [h] using hdom₀
    · simpa only [← h] using hdom n
  have hlowerS (p : S) (x : M) : ENNReal.ofReal b ≤
      riemannianVolumeMeasure 𝓘(ℝ, E) M p.val
        {y | riemannianEDistOf p.val x y < ENNReal.ofReal (r / 4)} := by
    rcases p.property with h | ⟨n, h⟩
    · simpa only [h] using hlower₀ x
    · simpa only [← h] using hlower n x
  obtain ⟨A, hnet⟩ := exists_common_finite_intrinsic_net_of_continuous_family
    (fun p : S => p.val) gRef hc Ω hr hb hdomS hlowerS
  exact ⟨A, hnet ⟨g₀, mem_insert _ _⟩,
    fun n => hnet ⟨g n, mem_insert_of_mem _ (mem_range_self n)⟩⟩

end Geometry.Measure
end DifferentialGeometry
