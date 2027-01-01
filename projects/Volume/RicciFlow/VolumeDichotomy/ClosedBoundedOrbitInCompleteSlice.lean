/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedBoundedFieldInCompleteSlice

/-! # Complete trajectories from finite-band orbit closure

Only the closure of each individual orbit on bounded time bands is used.
The closure of the entire nonzero locus need not stay in the smooth slice.
-/
noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Geometry
open scoped Topology ContDiff Manifold ENNReal NNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {Z : Type*} [EMetricSpace Z] [CompleteSpace Z]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The two finite-endpoint continuation tests imply completeness of the
literal maximal trajectory. No global flow is part of either test. -/
theorem maximalInterval_eq_univ_of_endpoint_clusters
    (v : (x : M) → TangentSpace I x)
    (hv : CMDiff 1 (fun y => (⟨y, v y⟩ : TangentBundle I M))) (x : M)
    (upper : ∀ b : ℝ, IsLUB (maximalIntegralCurveInterval v x) b →
      ∃ y : M, MapClusterPt y (𝓝[<] b) (maximalIntegralCurve v x))
    (lower : ∀ a : ℝ, IsGLB (maximalIntegralCurveInterval v x) a →
      ∃ y : M, MapClusterPt y (𝓝[>] a) (maximalIntegralCurve v x)) :
    maximalIntegralCurveInterval v x = univ := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h0 := zero_mem_maximalIntegralCurveInterval (v := v) (x := x) hv.contMDiffAt
  apply maximalIntegralCurveInterval_eq_univ_of_not_bddAbove_not_bddBelow h0
  · intro hbd
    have hb := isLUB_csSup ⟨0, h0⟩ hbd
    obtain ⟨y, hy⟩ := upper _ hb
    exact not_mapClusterPt_nhdsLT_maximalIntegralCurve hv h0 hb y hy
  · intro hbd
    have ha := isGLB_csInf ⟨0, h0⟩ hbd
    obtain ⟨y, hy⟩ := lower _ ha
    exact not_mapClusterPt_nhdsGT_maximalIntegralCurve hv h0 ha y hy

omit [CompleteSpace Z] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Bounded speed controls the ambient distance along a maximal trajectory
before any completeness or endpoint closure has been established. -/
theorem maximalCurve_bounded_ambient_lipschitzOn
    (g : SmoothRiemannianMetric I M)
    (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun y => (⟨y, v y⟩ : TangentBundle I M)))
    (ι : M → Z)
    (hshort : ∀ x y, edist (ι x) (ι y) ≤ riemannianEDistOf g x y)
    (C : ℝ≥0) (hC : ∀ x, Real.sqrt (g.inner x (v x) (v x)) ≤ C)
    (x : M) : LipschitzOnWith C (ι ∘ maximalIntegralCurve v x)
      (maximalIntegralCurveInterval v x) := by
  have hv1 : CMDiff 1 (fun y => (⟨y, v y⟩ : TangentBundle I M)) := hv.of_le (by norm_num)
  let J := maximalIntegralCurveInterval v x
  let γ := maximalIntegralCurve v x
  have hγ : IsMIntegralCurveOn γ v J := isMIntegralCurveOn_maximalIntegralCurve hv1
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ J := by
    have joint := TauCeti.contMDiffOn_maximalIntegralCurve (I := I) (n := 1) le_rfl hv1
    have hc : ContMDiff 𝓘(ℝ, ℝ) I 1 (fun _ : ℝ => x) := contMDiff_const
    have hi : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (fun t : ℝ => t) := contMDiff_id
    have pair : ContMDiff 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) 1
        (fun t : ℝ => (x, t)) := hc.prodMk hi
    have pairOn : ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) 1
        (fun t : ℝ => (x, t)) J := pair.contMDiffOn
    have maps : MapsTo (fun t : ℝ => (x, t)) J
        (TauCeti.maximalIntegralCurveFlowDomain v) := by
      intro t ht
      change t ∈ J
      exact ht
    change ContMDiffOn 𝓘(ℝ, ℝ) I 1 (fun t : ℝ => maximalIntegralCurve v x t) J
    exact joint.comp pairOn maps
  have hLip : LipschitzOnWith C (ι ∘ γ) J := by
    intro a ha b hb
    rcases le_total a b with hab | hba
    · have bound := bounded_field_finite_interval_edist_le g isOpen_maximalIntegralCurveInterval
        hγ hsm hshort hC hab (ordConnected_maximalIntegralCurveInterval.out ha hb)
      simpa only [Function.comp_apply, edist_dist, Real.dist_eq,
        abs_of_nonpos (sub_nonpos.mpr hab), neg_sub] using bound
    · have bound := bounded_field_finite_interval_edist_le g isOpen_maximalIntegralCurveInterval
        hγ hsm hshort hC hba (ordConnected_maximalIntegralCurveInterval.out hb ha)
      simpa only [Function.comp_apply, edist_comm (ι (γ b)) (ι (γ a)), edist_comm a b, edist_dist,
        Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hba), neg_sub] using bound
  exact hLip

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A bounded orbit cannot have a finite endpoint if every finite-band
ambient closure of that orbit remains in the embedded manifold. -/
theorem maximalInterval_eq_univ_of_bounded_embedded_orbit_closure
    (g : SmoothRiemannianMetric I M)
    (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun y => (⟨y, v y⟩ : TangentBundle I M)))
    (ι : M → Z) (hι : Topology.IsEmbedding ι)
    (hshort : ∀ x y, edist (ι x) (ι y) ≤ riemannianEDistOf g x y)
    (C : ℝ≥0) (hC : ∀ x, Real.sqrt (g.inner x (v x) (v x)) ≤ C)
    (x : M)
    (hclosed : ∀ T : ℝ, 0 < T → closure ((ι ∘ maximalIntegralCurve v x) ''
      (maximalIntegralCurveInterval v x ∩ Icc (-T) T)) ⊆ range ι) :
    maximalIntegralCurveInterval v x = univ := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hv1 : CMDiff 1 (fun y => (⟨y, v y⟩ : TangentBundle I M)) := hv.of_le (by norm_num)
  by_cases hx : v x = 0
  · exact (maximalIntegralCurveInterval_eq_univ_iff hv1).mpr
      ⟨fun _ => x, rfl, isMIntegralCurve_const hx⟩
  let J := maximalIntegralCurveInterval v x
  let γ := maximalIntegralCurve v x
  have h0 : (0 : ℝ) ∈ J := zero_mem_maximalIntegralCurveInterval hv1.contMDiffAt
  have hLip := maximalCurve_bounded_ambient_lipschitzOn g v hv ι hshort C hC x
  have endpoint {l : Filter ℝ} [l.NeBot] (hl : Cauchy l)
      (hJ : ∀ᶠ t in l, t ∈ J) {T : ℝ} (hT : 0 < T)
      (hband : ∀ᶠ t in l, t ∈ Icc (-T) T) : ∃ y : M, Tendsto γ l (𝓝 y) := by
    have hc : Cauchy (map (ι ∘ γ) l) :=
      hl.map_of_le hLip.uniformContinuousOn (le_principal_iff.mpr hJ)
    obtain ⟨z, hz⟩ := cauchy_map_iff_exists_tendsto.mp hc
    have hcl : z ∈ closure ((ι ∘ γ) '' (J ∩ Icc (-T) T)) :=
      isClosed_closure.mem_of_tendsto hz
        ((hJ.and hband).mono fun t ht => subset_closure ⟨t, ht, rfl⟩)
    obtain ⟨y, rfl⟩ := hclosed T hT hcl
    exact ⟨y, hι.tendsto_nhds_iff.mpr hz⟩
  have band {a b : ℝ} {t : ℝ} (ht : t ∈ Ioo a b) :
      t ∈ Icc (-(|a| + |b| + 1)) (|a| + |b| + 1) := by
    constructor <;>
      linarith [ht.1, ht.2, neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b]
  apply maximalInterval_eq_univ_of_endpoint_clusters v hv1 x
  · intro b hb
    obtain ⟨a, ha, hb0, hsub⟩ := exists_Ioo_subset_maximalIntegralCurveInterval_of_isLUB h0 hb
    have near : ∀ᶠ t in 𝓝[<] b, t ∈ Ioo a b := Ioo_mem_nhdsLT (ha.trans hb0)
    obtain ⟨y, hy⟩ := endpoint (cauchy_nhds.mono nhdsWithin_le_nhds)
      (near.mono fun _ ht => hsub ht) (T := |a| + |b| + 1) (by positivity)
      (near.mono fun _ ht => band ht)
    exact ⟨y, hy.mapClusterPt⟩
  · intro a ha
    obtain ⟨b, hb, ha0, hsub⟩ := exists_Ioo_subset_maximalIntegralCurveInterval_of_isGLB h0 ha
    have near : ∀ᶠ t in 𝓝[>] a, t ∈ Ioo a b := Ioo_mem_nhdsGT (ha0.trans hb)
    obtain ⟨y, hy⟩ := endpoint (cauchy_nhds.mono nhdsWithin_le_nhds)
      (near.mono fun _ ht => hsub ht) (T := |a| + |b| + 1) (by positivity)
      (near.mono fun _ ht => band ht)
    exact ⟨y, hy.mapClusterPt⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Orbit-specific finite-time closure gives the actual global smooth real
action, including the zero orbits. -/
theorem exists_smooth_real_action_of_bounded_embedded_orbit_closure
    (g : SmoothRiemannianMetric I M)
    (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun y => (⟨y, v y⟩ : TangentBundle I M)))
    (ι : M → Z) (hι : Topology.IsEmbedding ι)
    (hshort : ∀ x y, edist (ι x) (ι y) ≤ riemannianEDistOf g x y)
    (C : ℝ≥0) (hC : ∀ x, Real.sqrt (g.inner x (v x) (v x)) ≤ C)
    (hclosed : ∀ (x : M) (T : ℝ), 0 < T →
      closure ((ι ∘ maximalIntegralCurve v x) ''
        (maximalIntegralCurveInterval v x ∩ Icc (-T) T)) ⊆ range ι) :
    ∃ φ : ℝ → M → M,
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (Function.uncurry φ) ∧
      (∀ x, φ 0 x = x) ∧ (∀ s t x, φ s (φ t x) = φ (s + t) x) ∧
      ∀ x, IsMIntegralCurve (fun t => φ t x) v := by
  apply exists_smooth_real_action_of_complete_vector_field v hv
  intro x
  have hv1 : CMDiff 1 (fun y => (⟨y, v y⟩ : TangentBundle I M)) := hv.of_le (by norm_num)
  exact (maximalIntegralCurveInterval_eq_univ_iff hv1).mp
    (maximalInterval_eq_univ_of_bounded_embedded_orbit_closure
      g v hv ι hι hshort C hC x (hclosed x))

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Actual finite-endpoint cluster points on each maximal trajectory
produce a global smooth real action of the same field. -/
theorem exists_smooth_real_action_of_endpoint_clusters
    (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun y => (⟨y, v y⟩ : TangentBundle I M)))
    (upper : ∀ (x : M) (b : ℝ), IsLUB (maximalIntegralCurveInterval v x) b →
      ∃ y : M, MapClusterPt y (𝓝[<] b) (maximalIntegralCurve v x))
    (lower : ∀ (x : M) (a : ℝ), IsGLB (maximalIntegralCurveInterval v x) a →
      ∃ y : M, MapClusterPt y (𝓝[>] a) (maximalIntegralCurve v x)) :
    ∃ φ : ℝ → M → M,
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (Function.uncurry φ) ∧
      (∀ x, φ 0 x = x) ∧ (∀ s t x, φ s (φ t x) = φ (s + t) x) ∧
      ∀ x, IsMIntegralCurve (fun t => φ t x) v := by
  apply exists_smooth_real_action_of_complete_vector_field v hv
  intro x
  have hv1 : CMDiff 1 (fun y => (⟨y, v y⟩ : TangentBundle I M)) := hv.of_le (by norm_num)
  exact (maximalIntegralCurveInterval_eq_univ_iff hv1).mp
    (maximalInterval_eq_univ_of_endpoint_clusters v hv1 x (upper x) (lower x))

end RicciFlow.VolumeDichotomy
