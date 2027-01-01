/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.OuterTangentChartBallVolume

/-! # Retaining the actual heat mass near the basepoint of any sufficiently large chart -/
noncomputable section
open Set Filter Function MeasureTheory TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]
  {d : ℕ} {D : Type*} [TopologicalSpace D] [ChartedSpace (EuclideanSpace ℝ (Fin d)) D]
  [IsManifold (𝓡 d) ∞ D] [T2Space D]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

omit [FiniteDimensional ℝ E] [T2Space N] in
/-- The same threshold works in every chart about the specified point that contains
its radius-two closed ball. It depends only on the actual limiting mass at radius one. -/
theorem RegularSliceComparison.eventually_retains_basepoint_heat_mass
    {g : SmoothRiemannianMetric (𝓡 d) D} {p : D} {G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) N}
    {μ : ℕ → Measure N} {m : Set D → ℝ} (A : RegularSliceComparison g p G μ m)
    (prob : ∀ᶠ i in atTop, IsProbabilityMeasure (μ i))
    (compact : ∀ r, IsCompact (riemannianClosedBallOf g p r))
    (inside : riemannianClosedBallOf g p 2 ⊆ A.domain)
    {β : ℝ} (less : β < m (riemannianClosedBallOf g p 1)) :
    ∀ᶠ i in atTop, β ≤ (μ (A.seq i)).real
      (riemannianClosedBallOf (G (A.seq i)) (A.embed i ⟨p,A.contains⟩) 3) := by
  let K (r : ℝ) := (Subtype.val : A.domain → D) ⁻¹' riemannianClosedBallOf g p r
  have sub {r : ℝ} (hr : r ≤ 2) : riemannianClosedBallOf g p r ⊆ A.domain :=
    fun _ h => inside (h.trans (ENNReal.ofReal_le_ofReal hr))
  have kc {r : ℝ} (hr : r ≤ 2) : IsCompact (K r) :=
    Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' (compact r)
      (fun y hy => ⟨⟨y,sub hr hy⟩,rfl⟩)
  have img : Subtype.val '' K 1 = riemannianClosedBallOf g p 1 := by
    ext y
    exact ⟨fun ⟨x,hx,eq⟩ => eq ▸ hx,fun hy => ⟨⟨y,sub (by norm_num) hy⟩,hy,rfl⟩⟩
  have conv := A.compactMass (K 1) (kc (by norm_num))
  rw [img] at conv
  filter_upwards [conv.eventually (lt_mem_nhds less),A.strict.tendsto_atTop.eventually prob,
    (A.metric (K 2) (kc le_rfl) 0).eventually_quadratic_bounds (kc le_rfl)
      (by norm_num : (0 : ℝ) < 1)] with i mass hprob metric
  have capture := image_closedBall_subset_ball_of_metric_upper_on_opens (G (A.seq i)) g
    A.domain (A.embed i) (A.localDiffeo i) (A.injective i) ⟨p,A.contains⟩ zero_lt_one
    (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3)
    inside (by
      intro x hx v
      have upper := (metric x hx v).2
      rw [localPullMetric_inner,SmoothRiemannianMetric.restrictOpen_inner] at upper
      linarith [metric_inner_self_nonneg g x.val v])
  exact mass.le.trans (measureReal_mono (fun y hy => by
    have h := capture hy
    change riemannianEDistOf _ _ y < ENNReal.ofReal (3 * 1) at h
    rw [mul_one] at h
    exact h.le))

end RicciFlow.VolumeDichotomy
