import RicciFlow.CheegerNaber2015.CodimensionTwo.MetricAtlas.GlobalMetric
import DifferentialGeometry.Geometry.Metric.CurveVariation.Basic
import DifferentialGeometry.Geometry.Metric.Completeness.Transport

/-! Equality of the global length distances from exact model neighborhoods. -/
noncomputable section
open Bundle Manifold Set Filter Metric
open scoped Manifold ContDiff Topology ENNReal unitInterval
namespace DifferentialGeometry
open DifferentialGeometry.Geometry Geometry.Riemannian Geometry.Metric
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} {Z : Type*} [MetricSpace Z] [ChartedSpace (Euc n) Z] [IsManifold (𝓡 n) ∞ Z]

private theorem exists_fine_distance_partition {Q : Z → Z → ℝ≥0∞}
    (h : ∀ z : Z, ∃ U ∈ 𝓝 z, ∀ x ∈ U, ∀ y ∈ U, Q x y = edist x y)
    (γ : unitInterval → Z) (hc : Continuous γ) :
    ∃ t : ℕ → unitInterval, t 0 = 0 ∧ Monotone t ∧ ∃ N, t N = 1 ∧
      ∀ i, Q (γ (t i)) (γ (t (i + 1))) = edist (γ (t i)) (γ (t (i + 1))) := by
  choose U hU hQ using h
  obtain ⟨t, h0, hm, ⟨N, hN⟩, hw⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun z => γ ⁻¹' interior (U z)) (fun z => isOpen_interior.preimage hc)
    (fun z _ => mem_iUnion.mpr ⟨γ z, mem_interior_iff_mem_nhds.mpr (hU (γ z))⟩)
  refine ⟨t, h0, hm, N, hN N le_rfl, fun i => ?_⟩
  obtain ⟨z, hz⟩ := hw i
  have hi := hm (Nat.le_succ i)
  exact hQ z _ (interior_subset (hz (left_mem_Icc.mpr hi))) _
    (interior_subset (hz (right_mem_Icc.mpr hi)))

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem exists_curveVariation_lt (g : SmoothRiemannianMetric (𝓡 n) Z) {x y : Z}
    {R : ℝ≥0∞} (h : riemannianEDistOf g x y < R) :
    ∃ γ : ℝ → Z, γ 0 = x ∧ γ 1 = y ∧ ContinuousOn γ (Icc 0 1) ∧
      riemannianCurveVariation g γ 0 1 < R := by
  let : RiemannianBundle (TangentSpace (𝓡 n) : Z → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Euc n) (TangentSpace (𝓡 n) : Z → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : PseudoEMetricSpace Z := .ofRiemannianMetric (𝓡 n) Z
  obtain ⟨γ, h0, h1, hγ, hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt h
  exact ⟨γ, h0, h1, hγ.continuousOn, (riemannianCurveVariation_le_pathELength g hγ).trans_lt hlen⟩

/-- Distances agreeing with a Riemannian metric locally are bounded above globally by
its intrinsic distance, by subdivision of arbitrary nearly minimizing smooth paths. -/
theorem edist_le_riemannianEDistOf_of_local (g : SmoothRiemannianMetric (𝓡 n) Z)
    (h : ∀ z : Z, ∃ U ∈ 𝓝 z, ∀ x ∈ U, ∀ y ∈ U, riemannianEDistOf g x y = edist x y)
    (x y : Z) : edist x y ≤ riemannianEDistOf g x y := by
  refine le_of_forall_gt_imp_ge_of_dense fun R hR => ?_
  obtain ⟨γ, h0, h1, hc, hlen⟩ := exists_curveVariation_lt g hR
  let c (t : unitInterval) := γ t
  obtain ⟨t, ht0, hm, N, htN, hf⟩ := exists_fine_distance_partition h c hc.domRestrict
  let u (i : ℕ) := (t i : ℝ)
  have hstep (i : ℕ) : edist (c (t i)) (c (t (i + 1))) =
      riemannianEDistOf g (γ (u (i + 1))) (γ (u i)) :=
    (hf i).symm.trans (riemannianEDistOf_comm g _ _)
  have hsum (j : ℕ) : edist (c (t 0)) (c (t j)) ≤
      ∑ i ∈ Finset.range j, riemannianEDistOf g (γ (u (i + 1))) (γ (u i)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ]
      exact (edist_triangle _ (c (t j)) _).trans (add_le_add ih (hstep j).le)
  have hvar : edist (c (t 0)) (c (t N)) ≤ riemannianCurveVariation g γ 0 1 := by
    apply (hsum N).trans
    unfold riemannianCurveVariation
    exact le_iSup_of_le ⟨N, ⟨u, fun _ _ hij => hm hij, fun i => (t i).property⟩⟩ le_rfl
  have hc0 : c 0 = x := h0
  have hc1 : c 1 = y := h1
  simpa only [ht0, htN, hc0, hc1] using hvar.trans hlen.le

private theorem edist_geodesic_add {x y : Z} (γ : Path x y)
    (hd : ∀ s t, dist (γ s) (γ t) = dist s t * dist x y)
    {a b c : unitInterval} (hab : a ≤ b) (hbc : b ≤ c) :
    edist (γ a) (γ b) + edist (γ b) (γ c) = edist (γ a) (γ c) := by
  have hsub {s t : unitInterval} (hst : s ≤ t) : dist s t = (t : ℝ) - (s : ℝ) := by
    change |(s : ℝ) - t| = _
    rw [abs_of_nonpos (sub_nonpos.mpr (show (s : ℝ) ≤ (t : ℝ) from hst))]
    ring
  rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
    hd, hd, hd, hsub hab, hsub hbc, hsub (hab.trans hbc)]
  congr 1
  ring

/-- On a geodesic metric space, a smooth Riemannian metric with the same local
pairwise distances realizes the entire original ambient metric. -/
theorem riemannianEDistOf_eq_edist_of_local_of_geodesic (g : SmoothRiemannianMetric (𝓡 n) Z)
    (h : ∀ z : Z, ∃ U ∈ 𝓝 z, ∀ x ∈ U, ∀ y ∈ U, riemannianEDistOf g x y = edist x y)
    (hgeo : ∀ x y : Z, ∃ γ : Path x y, ∀ s t, dist (γ s) (γ t) = dist s t * dist x y)
    (x y : Z) : riemannianEDistOf g x y = edist x y := by
  apply le_antisymm _ (edist_le_riemannianEDistOf_of_local g h x y)
  obtain ⟨γ, hd⟩ := hgeo x y
  obtain ⟨t, h0, hm, N, hN, hf⟩ := exists_fine_distance_partition h γ γ.continuous
  have hh (j) : riemannianEDistOf g (γ (t 0)) (γ (t j)) ≤ edist (γ (t 0)) (γ (t j)) := by
    induction j with
    | zero => rw [riemannianEDistOf_self]; exact bot_le
    | succ j ih =>
      apply (riemannianEDistOf_triangle g _ (γ (t j)) _).trans
      exact (add_le_add ih (hf j).le).trans_eq (edist_geodesic_add γ hd (hm (Nat.zero_le j))
        (hm (Nat.le_succ _)))
  simpa only [h0, hN, γ.source, γ.target] using hh N

end DifferentialGeometry
