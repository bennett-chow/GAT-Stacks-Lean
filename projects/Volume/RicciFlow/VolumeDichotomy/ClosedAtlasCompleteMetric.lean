/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Geometry.Metric.CompleteMetricExists
import DifferentialGeometry.Topology.Manifold.LocalExtrema

/-! # Completing the regular slice without changing its metric on a cutoff plateau

A Cauchy filter either approaches a point of the atlas in the complete ambient
slice, or eventually leaves the cutoff support. In the latter case a proper
smooth function controls the filter. The constructed metric agrees with the
given slice metric wherever the cutoff equals one.
-/
noncomputable section
open Bundle Filter Function Manifold Set Topology DifferentialGeometry
open scoped ContDiff ENNReal Manifold Topology
namespace RicciFlow.VolumeDichotomy

/-- An embedding into a complete space and a real barrier which is proper
outside the retained region suffice for completeness. -/
theorem closedAtlas_complete_of_barrier
    {X Y : Type*} [UniformSpace X] [UniformSpace Y] [CompleteSpace Y]
    (e : X → Y) (he : IsEmbedding e) (ue : UniformContinuous e)
    (B : Set X) (inside : closure (e '' B) ⊆ range e) (F ρ : X → ℝ)
    (uF : UniformContinuous F) (outside : ∀ x ∉ B, F x = ρ x)
    (proper : ∀ c : ℝ, IsCompact {x | ρ x ≤ c}) : CompleteSpace X := by
  refine ⟨fun {l} hl => ?_⟩
  obtain ⟨y, hy⟩ := CompleteSpace.complete (hl.map ue)
  by_cases hit : y ∈ range e
  · obtain ⟨x, rfl⟩ := hit
    refine ⟨x, ?_⟩
    rw [he.isInducing.nhds_eq_comap x]
    exact map_le_iff_le_comap.mp hy
  · have avoid : ∀ᶠ x in l, e x ∉ closure (e '' B) :=
      hy (isClosed_closure.isOpen_compl.mem_nhds fun h => hit (inside h))
    obtain ⟨b, hb⟩ := CompleteSpace.complete (hl.map uF)
    have bounded : ∀ᶠ x in l, F x < b + 1 := hb (Iio_mem_nhds (by linarith : b < b + 1))
    have tail : {x | ρ x ≤ b + 1} ∈ l := by
      filter_upwards [avoid, bounded] with x hx hF
      have away : x ∉ B := fun h => hx (subset_closure (mem_image_of_mem e h))
      exact (outside x away).symm.trans_le hF.le
    obtain ⟨x, _, hx⟩ := (proper (b + 1)).isComplete l hl (le_principal_iff.mpr tail)
    exact ⟨x, hx⟩

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A smooth complete metric agreeing with the original inner products on the
entire unit plateau, even when that plateau is noncompact or disconnected. -/
theorem closedAtlas_exists_complete_metric_on_cutoff_plateau
    {Y : Type*} [PseudoEMetricSpace Y] [CompleteSpace Y] (e : M → Y) (he : IsEmbedding e)
    (g : SmoothRiemannianMetric I M)
    (contract : ∀ x y, edist (e x) (e y) ≤ riemannianEDistOf g x y)
    (β : M → ℝ) (smooth : ContMDiff I 𝓘(ℝ) ∞ β) (upper : ∀ x, β x ≤ 1)
    (inside : closure (e '' support β) ⊆ range e) :
    ∃ G : SmoothRiemannianMetric I M, RiemannianMetricComplete G ∧
      (∀ x, β x = 1 → G.inner x = g.inner x) ∧
      ∀ x v, g.inner x v v ≤ G.inner x v v := by
  obtain ⟨ρ, _, sρ, _, _, _, nonneg, proper⟩ :=
    exists_contMDiff_properFun_eqZero_of_isCompact (I := I) (∅ : Set M) isCompact_empty
  let f (x : M) := (1 - β x) * ρ x
  have sf : ContMDiff I 𝓘(ℝ) ∞ f := (contMDiff_const.sub smooth).mul sρ
  let G := g.addGradSq f sf
  have dominates := g.le_addGradSq_inner f sf
  refine ⟨G, ?_, ?_, dominates⟩
  · let : IsManifold I 1 M := IsManifold.of_le (I := I) (M := M) (n := ∞)
      (by decide : (1 : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞))
    let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    let : T3Space M := inferInstance
    refine ⟨?_⟩
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨G.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
      ⟨G.inner, G.contMDiff.continuous, fun _ _ _ => rfl⟩
    let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
    have lip : LipschitzWith 1 e := by
      intro x y
      rw [ENNReal.coe_one,one_mul]
      change edist (e x) (e y) ≤ riemannianEDistOf G x y
      exact (contract x y).trans (edistOf_mono g G dominates x y)
    have height : LipschitzWith 1 f := by
      intro x y
      rw [ENNReal.coe_one,one_mul,edist_dist,Real.dist_eq]
      change ENNReal.ofReal |f x - f y| ≤ riemannianEDistOf G x y
      exact ofReal_abs_sub_le_riemannianEDistOf G f sf (g.sq_mvfderiv_le_addGradSq_inner f sf) x y
    apply closedAtlas_complete_of_barrier e he lip.uniformContinuous (support β) inside
      f ρ height.uniformContinuous _ proper
    intro x hx
    simp [f, notMem_support.mp hx]
  · intro x hx
    have low : IsLocalMin f x := Eventually.of_forall fun y => by
      change (1 - β x) * ρ x ≤ (1 - β y) * ρ y
      rw [hx, sub_self, zero_mul]
      exact mul_nonneg (sub_nonneg.mpr (upper y)) (nonneg y)
    have van := low.mvfderiv_eq_zero (I := I) BoundarylessManifold.isInteriorPoint
    ext v w
    simp only [G, SmoothRiemannianMetric.addGradSq_inner, van, zero_apply, zero_mul, add_zero]

end RicciFlow.VolumeDichotomy
