/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Geometry.Metric.CurveSpeed
import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import Mathlib.Topology.UniformSpace.Cauchy

/-! # Bounded fields whose nonzero locus cannot escape an open complete slice

The ambient space need not be a manifold or proper. Finite-time Cauchy
limits are supplied by ambient completeness and lifted through the embedding.
The closure condition concerns the actual nonzero locus, not compact support.
-/
noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Geometry
open scoped Topology ContDiff Manifold ENNReal NNReal
namespace RicciFlow.VolumeDichotomy

private theorem curve_endpoint_in_embedded_nonzero_locus
    {M Z : Type*} [TopologicalSpace M] [EMetricSpace Z] [CompleteSpace Z]
    {ι : M → Z} (hι : Topology.IsEmbedding ι) {A : Set M}
    (hclosed : closure (ι '' A) ⊆ range ι)
    {γ : ℝ → M} {J : Set ℝ} {C : ℝ≥0}
    (hLip : LipschitzOnWith C (ι ∘ γ) J) (hA : MapsTo γ J A)
    {l : Filter ℝ} [l.NeBot] (hl : Cauchy l) (hJ : ∀ᶠ t in l, t ∈ J) :
    ∃ y : M, Tendsto γ l (𝓝 y) := by
  have hc : Cauchy (map (ι ∘ γ) l) :=
    hl.map_of_le hLip.uniformContinuousOn (le_principal_iff.mpr hJ)
  obtain ⟨z, hz⟩ := cauchy_map_iff_exists_tendsto.mp hc
  have hzclosed : z ∈ closure (ι '' A) :=
    isClosed_closure.mem_of_tendsto hz (hJ.mono fun t ht => subset_closure ⟨γ t, hA ht, rfl⟩)
  obtain ⟨y, rfl⟩ := hclosed hzclosed
  exact ⟨y, hι.tendsto_nhds_iff.mpr hz⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {Z : Type*} [EMetricSpace Z] [CompleteSpace Z]

omit [FiniteDimensional ℝ E] [T2Space M] [CompleteSpace Z] [I.Boundaryless] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The finite-interval speed bound remains valid without completeness of the
Riemannian manifold. The ambient distance may be strictly smaller. -/
theorem bounded_field_finite_interval_edist_le
    (g : SmoothRiemannianMetric I M) {v : (x : M) → TangentSpace I x}
    {γ : ℝ → M} {J : Set ℝ} (hJ : IsOpen J)
    (hγ : IsMIntegralCurveOn γ v J)
    (hsmooth : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ J)
    {ι : M → Z} (hshort : ∀ x y, edist (ι x) (ι y) ≤ riemannianEDistOf g x y)
    {C : ℝ≥0} (hC : ∀ x, Real.sqrt (g.inner x (v x) (v x)) ≤ C)
    {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ J) :
    edist (ι (γ a)) (ι (γ b)) ≤ (C : ℝ≥0∞) * ENNReal.ofReal (b - a) := by
  refine (hshort _ _).trans ?_
  have bound := riemannianEDistOf_le_of_curve_speed_bound (C := (C : ℝ))
    g hab (hsmooth.mono hsub) (by
    intro t ht
    have hd := (hγ.isMIntegralCurveAt (hJ.mem_nhds (hsub ⟨ht.1.le, ht.2.le⟩))).hasMFDerivAt
    have he : mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) = v (γ t) := by
      rw [hd.mfderiv]
      change (1 : ℝ) • v (γ t) = v (γ t)
      exact one_smul ℝ (v (γ t))
    exact Eq.mpr (congrArg (fun W : TangentSpace I (γ t) =>
      Real.sqrt (g.inner (γ t) W W) ≤ (C : ℝ)) he) (hC (γ t)))
  simpa only [ENNReal.ofReal_coe_nnreal] using bound

omit [FiniteDimensional ℝ E] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem maximal_curve_avoids_zero
    {v : (x : M) → TangentSpace I x}
    (hv : CMDiff 1 (fun y => (⟨y, v y⟩ : TangentBundle I M)))
    {x : M} (hx : v x ≠ 0) :
    MapsTo (maximalIntegralCurve v x) (maximalIntegralCurveInterval v x) {y | v y ≠ 0} := by
  intro t ht hz
  obtain ⟨δ, a, b, hδ, hδ0, h0, ht', he⟩ :=
    exists_isMIntegralCurveOn_maximalIntegralCurve_eq ht
  have hz' : v (δ t) = 0 := Eq.mp (congrArg (fun y : M => v y = 0) he) hz
  have same := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless ht' hv hδ
    ((isMIntegralCurve_const hz').isMIntegralCurveOn (Ioo a b)) rfl
  have eq : x = δ t := hδ0.symm.trans (same h0)
  apply hx
  exact Eq.mpr (congrArg (fun y : M => v y = 0) eq) hz'

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A smooth bounded field is complete if its embedded nonzero locus has no
boundary escape in a complete ambient metric space. No intrinsic completeness,
ambient properness, or compact support is assumed. -/
theorem exists_globalIntegralCurve_of_bounded_embedded_nonzero_closure
    (g : SmoothRiemannianMetric I M)
    (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun y => (⟨y, v y⟩ : TangentBundle I M)))
    (ι : M → Z) (hι : Topology.IsEmbedding ι)
    (hshort : ∀ x y, edist (ι x) (ι y) ≤ riemannianEDistOf g x y)
    (hclosed : closure (ι '' {y | v y ≠ 0}) ⊆ range ι)
    (C : ℝ≥0) (hC : ∀ x, Real.sqrt (g.inner x (v x) (v x)) ≤ C)
    (x : M) : ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  by_cases hx : v x = 0
  · exact ⟨fun _ => x, rfl, isMIntegralCurve_const hx⟩
  have hv1 : CMDiff 1 (fun y => (⟨y, v y⟩ : TangentBundle I M)) := hv.of_le (by norm_num)
  let J := maximalIntegralCurveInterval v x
  let γ := maximalIntegralCurve v x
  have h0 : (0 : ℝ) ∈ J := zero_mem_maximalIntegralCurveInterval hv1.contMDiffAt
  have hγ : IsMIntegralCurveOn γ v J := isMIntegralCurveOn_maximalIntegralCurve hv1
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ J := by
    have hc : ContMDiff 𝓘(ℝ, ℝ) I 1 (fun _ : ℝ => x) := contMDiff_const
    have hi : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (fun t : ℝ => t) := contMDiff_id
    have hpair : ContMDiff 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) 1 (fun t => (x, t)) :=
      hc.prodMk hi
    have pairOn : ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) 1
        (fun t : ℝ => (x, t)) J := hpair.contMDiffOn
    have maps : MapsTo (fun t : ℝ => (x, t)) J
        (TauCeti.maximalIntegralCurveFlowDomain v) := by
      intro t ht
      change t ∈ J
      exact ht
    change ContMDiffOn 𝓘(ℝ, ℝ) I 1 (fun t : ℝ => maximalIntegralCurve v x t) J
    exact (TauCeti.contMDiffOn_maximalIntegralCurve (n := 1) le_rfl hv1).comp pairOn maps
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
  have endpoint {l : Filter ℝ} [l.NeBot] (hl : Cauchy l) (hJ : ∀ᶠ t in l, t ∈ J) :
      ∃ y : M, Tendsto γ l (𝓝 y) :=
    curve_endpoint_in_embedded_nonzero_locus hι hclosed hLip
      (maximal_curve_avoids_zero hv1 hx) hl hJ
  have hup : ¬ BddAbove J := by
    intro hbd
    have hb := isLUB_csSup ⟨0, h0⟩ hbd
    obtain ⟨a, ha, hb0, hsub⟩ := exists_Ioo_subset_maximalIntegralCurveInterval_of_isLUB h0 hb
    obtain ⟨y, hy⟩ := endpoint (cauchy_nhds.mono nhdsWithin_le_nhds)
      (mem_of_superset (Ioo_mem_nhdsLT (ha.trans hb0)) hsub)
    exact not_mapClusterPt_nhdsLT_maximalIntegralCurve hv1 h0 hb y hy.mapClusterPt
  have hlow : ¬ BddBelow J := by
    intro hbd
    have ha := isGLB_csInf ⟨0, h0⟩ hbd
    obtain ⟨b, hb, ha0, hsub⟩ := exists_Ioo_subset_maximalIntegralCurveInterval_of_isGLB h0 ha
    obtain ⟨y, hy⟩ := endpoint (cauchy_nhds.mono nhdsWithin_le_nhds)
      (mem_of_superset (Ioo_mem_nhdsGT (ha0.trans hb)) hsub)
    exact not_mapClusterPt_nhdsGT_maximalIntegralCurve hv1 h0 ha y hy.mapClusterPt
  exact (maximalIntegralCurveInterval_eq_univ_iff hv1).mp
    (maximalIntegralCurveInterval_eq_univ_of_not_bddAbove_not_bddBelow h0 hup hlow)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Pointwise complete smooth integral curves assemble into the standard
jointly smooth real action, with the actual field as each orbital derivative. -/
theorem exists_smooth_real_action_of_complete_vector_field
    (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun y => (⟨y, v y⟩ : TangentBundle I M)))
    (hcomplete : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v) :
    ∃ φ : ℝ → M → M,
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (Function.uncurry φ) ∧
      (∀ x, φ 0 x = x) ∧ (∀ s t x, φ s (φ t x) = φ (s + t) x) ∧
      ∀ x, IsMIntegralCurve (fun t => φ t x) v := by
  have hv1 : CMDiff 1 (fun y => (⟨y, v y⟩ : TangentBundle I M)) := hv.of_le (by norm_num)
  have hmax (x : M) : maximalIntegralCurveInterval v x = univ :=
    (maximalIntegralCurveInterval_eq_univ_iff hv1).mpr (hcomplete x)
  let φ := TauCeti.globalFlow v hv1 hmax
  refine ⟨fun t x => φ t x, ?_, fun x => congrFun φ.map_zero x,
    fun s t x => (φ.map_add s t x).symm, ?_⟩
  · change ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
      (fun p : ℝ × M => TauCeti.globalFlow v hv1 hmax p.1 p.2)
    exact TauCeti.contMDiff_globalFlow_uncurry hmax (n := (⊤ : ℕ∞)) le_top hv
  · exact TauCeti.isMIntegralCurve_globalFlow hv1 hmax

end RicciFlow.VolumeDichotomy
