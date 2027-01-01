/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted work on the terminal trace.
-/
import TraceOrder

/-! # A continuous approximation on the open comparison locus suffices -/
noncomputable section
open Set Filter MeasureTheory Manifold ComplexManifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace MMPCheck
attribute [local instance] ComplexManifold.realIsManifold
variable {E Y N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y] [TopologicalSpace N]

local notation "II" => 𝓘(ℝ, E)
private local instance : MeasurableSpace Y := borel Y
private local instance : BorelSpace Y := ⟨rfl⟩
private local instance (Ω : TopologicalSpace.Opens Y) : MeasurableSpace Ω := borel Ω
private local instance (Ω : TopologicalSpace.Opens Y) : BorelSpace Ω := ⟨rfl⟩

/-- Transfer the two-sided error through the omitted sets before taking
the uniform limit on the target. The approximants need no disc inequalities. -/
theorem open_approximation (k : SmoothRiemannianMetric II Y)
    (e : Y → OpenPartialHomeomorph Y E) (U : Y → Set E) (Q : Y → E → ℝ)
    (he : ∀ p, e p ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ Y)
    (hu : ∀ p, p ∈ (e p).source ∧ IsOpen (U p) ∧ U p ⊆ (e p).target ∧ e p p ∈ U p)
    (hq : ∀ p, ∀ z ∈ U p, ContinuousAt (Q p) z)
    (F : Y → ℝ) (hF : UpperSemicontinuous F) (hb : ∃ K : ℝ, ∀ x, |F x| ≤ K)
    (disc : ∀ p, ∀ (G : ℂ → E) (R : ℝ), 1 < R →
      (∀ z ∈ Metric.ball (0 : ℂ) R, ContDiffAt ℂ 2 G z ∧ G z ∈ U p) →
      let A := fun z => F ((e p).symm (G z)) + Q p (G z)
      A 0 ≤ Real.circleAverage A 0 1)
    (Ω : TopologicalSpace.Opens Y) [SigmaCompactSpace Ω] (D : TopologicalSpace.Opens Ω)
    (ho : ∀ᵐ y ∂riemannianVolumeMeasure II Y k, y ∈ Ω)
    (hd : ∀ᵐ x ∂riemannianVolumeMeasure II Ω (k.restrictOpen Ω), x ∈ D)
    {q : Y → N} (cq : Continuous q) (sq : Function.Surjective q) {Ψ : N → ℝ}
    (heq : F = Ψ ∘ q) {p T C : ℝ} (hp : p < T)
    (ha : ∀ s ∈ Ioo p T, ∃ A : N → ℝ, Continuous A ∧ ∀ x : D,
      |Ψ (q x.val.val) - A (q x.val.val)| ≤ C * (T - s)) : Continuous Ψ := by
  let μ := riemannianVolumeMeasure II Y k
  let ν := riemannianVolumeMeasure II Ω (k.restrictOpen Ω)
  have hm : ν.map Subtype.val = μ := by
    unfold μ ν
    rw [map_riemannianVolumeMeasure_restrictOpen k Ω]
    exact Measure.restrict_eq_self_of_ae_mem ho
  apply continuous_of_uniform_approx_of_continuous
  intro u h
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_uniformity_dist.mp h
  have hlim : Tendsto (fun t => C * (T - t)) (𝓝[<] T) (𝓝 0) := by
    have hid : Tendsto (fun t : ℝ => t) (𝓝[<] T) (𝓝 T) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := C)).mul ((tendsto_const_nhds (x := T)).sub hid)
  have hw : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo p T := Ioo_mem_nhdsLT hp
  obtain ⟨s, hs, hs'⟩ := (hw.and (hlim.eventually (gt_mem_nhds hε))).exists
  obtain ⟨A, hA, herr⟩ := ha s hs
  have bd : ∀ᵐ y ∂μ, |F y - (A ∘ q) y| ≤ C * (T - s) := by
    have hj : Topology.IsOpenEmbedding (Subtype.val : Ω → Y) := Ω.isOpen.isOpenEmbedding_subtypeVal
    have mj : MeasurableEmbedding (Subtype.val : Ω → Y) := hj.measurableEmbedding
    rw [← hm, mj.ae_map_iff]
    filter_upwards [hd] with x hx
    rw [heq]
    exact herr ⟨x, hx⟩
  have all := trace_order k e U Q he hu hq F hF hb disc (A ∘ q) (hA.comp cq) bd
  refine ⟨A, hA, fun z => ?_⟩
  obtain ⟨y, rfl⟩ := sq z
  apply hsub
  rw [Real.dist_eq]
  rw [heq] at all
  exact (all y).trans_lt hs'

end MMPCheck
end
