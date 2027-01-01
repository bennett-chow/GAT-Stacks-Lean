/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.VectorBundle.UniformDisk
import RicciFlow.Geometry.Metric.Family.Exponential
import RicciFlow.Geometry.Metric.Family.ExponentialInverse
import DifferentialGeometry.Geometry.Comparison.Volume.Segment.Domain.Basic
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.PartialDiffeomorph
import Mathlib.Topology.VectorBundle.Constructions

/-!
# A uniform exponential graph tube for a smooth metric family

The canonical graph `(t,x,v) ↦ (t,x,exp(g(t),x,v))` is a smooth partial
diffeomorphism on a single actual metric disk over an open collar of a compact
base set. Its source lies inside any prescribed open zero-section neighborhood
and the genuine exponential domain. The family is a smooth section of bilinear
forms in one fixed bundle topology; no common family-dependent norm is installed.

The proof combines the accepted zero-section local inverse with the pinned
compact-injective local-diffeomorphism theorem, then shrinks its source by the
explicit gauge `sqrt(g(t)(v,v))`. Empty compact sets are handled separately.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle
open scoped Topology
namespace DifferentialGeometry.Geometry.Riemannian.Exponential
variable {P B F : Type*} [TopologicalSpace P] [TopologicalSpace B] [TopologicalSpace F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle F E]

/-- Actual pullback of a bundle by the second projection is its product with the parameter space. -/
private def pullbackSndHomeomorph :
    TotalSpace F ((Prod.snd : P × B → B) *ᵖ E) ≃ₜ P × TotalSpace F E where
  toFun q := (q.proj.1, ⟨q.proj.2, q.snd⟩)
  invFun q := ⟨(q.1, q.2.proj), q.2.snd⟩
  left_inv q := rfl
  right_inv q := rfl
  continuous_toFun :=
    (continuous_fst.comp (Pullback.continuous_proj F E (Prod.snd : P × B → B))).prodMk
      (Pullback.continuous_lift F E (Prod.snd : P × B → B))
  continuous_invFun := by
    apply (inducing_pullbackTotalSpaceEmbedding F E (Prod.snd : P × B → B)).continuous_iff.mpr
    exact (continuous_fst.prodMk ((FiberBundle.continuous_proj F E).comp continuous_snd)).prodMk
      continuous_snd

end DifferentialGeometry.Geometry.Riemannian.Exponential
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold
open DifferentialGeometry
namespace DifferentialGeometry.Geometry.Riemannian.Exponential
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Continuity of the actual metric norm as a scalar function; all ambient norms stay fixed. -/
private theorem continuousOn_family_metric_norm
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (hg : ContinuousOn
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (J ×ˢ (Set.univ : Set M))) :
    ContinuousOn (fun q : ℝ × TangentBundle I M =>
      Real.sqrt ((g q.1).inner q.2.proj q.2.snd q.2.snd))
      (J ×ˢ (Set.univ : Set (TangentBundle I M))) := by
  have hmetric : ContinuousOn
      (fun q : ℝ × TangentBundle I M =>
        (⟨q.2.proj, (g q.1).inner q.2.proj⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (J ×ˢ univ) := hg.comp
    (continuous_fst.prodMk ((FiberBundle.continuous_proj E (TangentSpace I)).comp
      continuous_snd)).continuousOn (fun q hq => ⟨hq.1, mem_univ _⟩)
  have hquad : ContinuousOn (fun q : ℝ × TangentBundle I M =>
      (g q.1).inner q.2.proj q.2.snd q.2.snd) (J ×ˢ univ) := by
    intro q hq
    have hpair : ContinuousWithinAt
        (fun q : ℝ × TangentBundle I M => TotalSpace.mk' ℝ
          (E := Bundle.Trivial M ℝ) q.2.proj ((g q.1).inner q.2.proj q.2.snd q.2.snd))
        (J ×ˢ univ) q :=
      (hmetric q hq).clm_bundle_apply₂ (F₁ := E) (F₂ := E)
        continuousWithinAt_snd continuousWithinAt_snd
    simp only [FiberBundle.continuousWithinAt_totalSpace] at hpair
    exact hpair.2
  exact hquad.sqrt

private theorem family_metric_norm_homogeneous
    (g : SmoothRiemannianMetric I M) (p : M) (r : ℝ) (v : TangentSpace I p) :
    Real.sqrt (g.inner p (r • v) (r • v)) = |r| * Real.sqrt (g.inner p v v) := by
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← pow_two, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs]

end DifferentialGeometry.Geometry.Riemannian.Exponential
namespace DifferentialGeometry.Geometry.Riemannian.Exponential
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Actual family metric disks fit into a prescribed open zero-section neighborhood.
The pullback bundle changes no fiber norm instance; the metric norm is the explicit square root. -/
private theorem uniform_family_metric_disk_subset
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContinuousOn
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (J ×ˢ (Set.univ : Set M)))
    {C : Set (ℝ × M)} (hC : IsCompact C) (hCJ : C ⊆ J ×ˢ univ)
    {D : Set (ℝ × TangentBundle I M)} (hD : IsOpen D)
    (hCD : ∀ b ∈ C, (b.1, (⟨b.2, (0 : E)⟩ : TangentBundle I M)) ∈ D) :
    ∃ V : Set (ℝ × M), IsOpen V ∧ C ⊆ V ∧ V ⊆ J ×ˢ univ ∧ ∃ r : ℝ, 0 < r ∧
      ∀ q : ℝ × TangentBundle I M, (q.1, q.2.proj) ∈ V →
        Real.sqrt ((g q.1).inner q.2.proj q.2.snd q.2.snd) < r → q ∈ D := by
  let f : C(ℝ × M, M) := ⟨Prod.snd, continuous_snd⟩
  let Y := (f : ℝ × M → M) *ᵖ (TangentSpace I)
  let e : TotalSpace E Y ≃ₜ ℝ × TangentBundle I M := pullbackSndHomeomorph
  let ρ : TotalSpace E Y → ℝ := fun q =>
    Real.sqrt ((g q.proj.1).inner q.proj.2 q.snd q.snd)
  have hρ : ContinuousOn ρ (TotalSpace.proj ⁻¹' (J ×ˢ univ)) :=
    (continuousOn_family_metric_norm g hg).comp e.continuous.continuousOn
      (fun q hq => ⟨hq.1, mem_univ _⟩)
  have hhom : ∀ b ∈ J ×ˢ (univ : Set M), ∀ r : ℝ, ∀ v : Y b,
      ρ ⟨b, r • v⟩ = |r| * ρ ⟨b, v⟩ := by
    intro b _ r v
    exact family_metric_norm_homogeneous (g b.1) b.2 r v
  have hpos : ∀ b ∈ J ×ˢ (univ : Set M), ∀ v : Y b, v ≠ 0 → 0 < ρ ⟨b, v⟩ := by
    intro b _ v hv
    exact Real.sqrt_pos.mpr ((g b.1).pos b.2 v hv)
  have hzero : ∀ b ∈ C, zeroSection E Y b ∈ e ⁻¹' D := hCD
  obtain ⟨V, hV, hCV, hVJ, r, hr, hsub⟩ :=
    Bundle.exists_uniform_gauge_disk_subset (hJ.prod isOpen_univ) ρ hρ hhom hpos hC hCJ
      (hD.preimage e.continuous) hzero
  refine ⟨V, hV, hCV, hVJ, r, hr, ?_⟩
  intro q hq hnorm
  have h := hsub (e.symm q) hq hnorm
  change e (e.symm q) ∈ D at h
  simpa only [e.apply_symm_apply] using h

end DifferentialGeometry.Geometry.Riemannian.Exponential
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold
open DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
namespace DifferentialGeometry.Geometry.Riemannian.Exponential
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]

/-- A genuine inverse on one open neighborhood of the compact actual zero section.
No family of inverse maps or preselected radius is assumed. The source is also
restricted to any prescribed open true-domain neighborhood D. -/
private theorem compact_exp_graph_partialDiffeomorph
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hcomplete : ∀ t ∈ J, RiemannianMetricComplete (g t))
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (J ×ˢ (Set.univ : Set M)))
    {C : Set (ℝ × M)} (hC : IsCompact C) (hne : C.Nonempty)
    (hCJ : ∀ b ∈ C, b.1 ∈ J)
    {D : Set (ℝ × TangentBundle I M)} (hD : IsOpen D)
    (hCD : ∀ b ∈ C, (b.1, (⟨b.2, (0 : E)⟩ : TangentBundle I M)) ∈ D) :
    ∃ Φ : PartialDiffeomorph (𝓘(ℝ, ℝ).prod I.tangent)
        (𝓘(ℝ, ℝ).prod (I.prod I)) (ℝ × TangentBundle I M) (ℝ × (M × M)) ∞,
      (∀ b ∈ C, (b.1, (⟨b.2, (0 : E)⟩ : TangentBundle I M)) ∈ Φ.source) ∧
      Φ.source ⊆ D ∧
      Φ.toFun = (fun q : ℝ × TangentBundle I M =>
        (q.1, q.2.proj, expMap (g q.1) q.2.proj q.2.snd)) := by
  let Z : ℝ × M → ℝ × TangentBundle I M :=
    fun b => (b.1, (⟨b.2, (0 : E)⟩ : TangentBundle I M))
  let F : ℝ × TangentBundle I M → ℝ × (M × M) :=
    fun q => (q.1, q.2.proj, expMap (g q.1) q.2.proj q.2.snd)
  have hZ : Continuous Z := continuous_fst.prodMk
    ((Bundle.Trivialization.continuous_zeroSection ℝ).comp continuous_snd)
  have hloc : IsLocalDiffeomorphOn (𝓘(ℝ, ℝ).prod I.tangent)
      (𝓘(ℝ, ℝ).prod (I.prod I)) ∞ F (Z '' C) := by
    rintro ⟨q, hq⟩
    obtain ⟨b, hb, rfl⟩ := hq
    exact expMap_parameter_graph_local_diffeomorph g hJ hcomplete hg b.2 (hCJ b hb)
  have hinj : Set.InjOn F (Z '' C) := by
    rintro q ⟨b, _, rfl⟩ q' ⟨b', _, rfl⟩ heq
    have hbase : b = b' := congrArg (fun z : ℝ × (M × M) => (z.1, z.2.1)) heq
    exact congrArg Z hbase
  obtain ⟨Φ, hsrc, hF⟩ := hloc.exists_partialDiffeomorph_of_isCompact
    (hC.image hZ) (hne.image Z) hinj
  let Ψ := DifferentialGeometry.Topology.PartialDiffeomorph.restrict Φ D hD
  refine ⟨Ψ, ?_, ?_, hF⟩
  · intro b hb
    exact ⟨hsrc ⟨b, hb, rfl⟩, hCD b hb⟩
  · exact inter_subset_right

end DifferentialGeometry.Geometry.Riemannian.Exponential
namespace DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison (gBall)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]

/-- One actual canonical graph inverse on the entire common metric disk over an
open collar of any compact base set. The source stays inside prescribed D. -/
theorem exists_expMap_parameter_graph_uniform_tube
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hcomplete : ∀ t ∈ J, RiemannianMetricComplete (g t))
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (J ×ˢ (Set.univ : Set M)))
    {C : Set (ℝ × M)} (hC : IsCompact C) (hCJ : C ⊆ J ×ˢ univ)
    {D : Set (ℝ × TangentBundle I M)} (hD : IsOpen D)
    (hCD : ∀ b ∈ C, (b.1, (⟨b.2, (0 : E)⟩ : TangentBundle I M)) ∈ D) :
    let G := fun q : ℝ × TangentBundle I M =>
      (q.1, q.2.proj, expMap (g q.1) q.2.proj q.2.snd)
    ∃ V : Set (ℝ × M), IsOpen V ∧ C ⊆ V ∧ V ⊆ J ×ˢ univ ∧ ∃ r : ℝ, 0 < r ∧
      ∃ Φ : PartialDiffeomorph (𝓘(ℝ, ℝ).prod I.tangent)
        (𝓘(ℝ, ℝ).prod (I.prod I)) (ℝ × TangentBundle I M) (ℝ × (M × M)) ∞,
        Φ.source = {q | (q.1, q.2.proj) ∈ V ∧ q.2.snd ∈ gBall (g q.1) q.2.proj r} ∧
        Φ.target = G '' Φ.source ∧ Φ.source ⊆ D ∧
        (∀ q ∈ Φ.source, q.2.snd ∈ expDomain (g q.1) q.2.proj) ∧ Φ.toFun = G := by
  classical
  let G := fun q : ℝ × TangentBundle I M =>
    (q.1, q.2.proj, expMap (g q.1) q.2.proj q.2.snd)
  change ∃ V, IsOpen V ∧ C ⊆ V ∧ V ⊆ J ×ˢ univ ∧ ∃ r, 0 < r ∧ ∃ Φ, _
  by_cases hne : C.Nonempty
  · choose W hW hWzero _ hWdomain using (fun b : C =>
      exists_expMap_joint_contMDiffOn_near_zero_of_complete g hJ hcomplete hg b.1.2
        (hCJ b.2).1)
    let A := ⋃ b : C, W b
    have hA : IsOpen A := isOpen_iUnion hW
    have hCA : ∀ b ∈ C, (b.1, (⟨b.2, (0 : E)⟩ : TangentBundle I M)) ∈ A := by
      intro b hb
      exact mem_iUnion.mpr ⟨⟨b, hb⟩, hWzero ⟨b, hb⟩⟩
    have hAdomain : ∀ q ∈ A, q.2.snd ∈ expDomain (g q.1) q.2.proj := by
      intro q hq
      obtain ⟨b, hb⟩ := mem_iUnion.mp hq
      exact (hWdomain b q hb).2
    obtain ⟨φ, hzero, hφD, hφG⟩ := compact_exp_graph_partialDiffeomorph g hJ hcomplete hg
      hC hne (fun b hb => (hCJ hb).1) (hD.inter hA)
      (fun b hb => ⟨hCD b hb, hCA b hb⟩)
    obtain ⟨V, hV, hCV, hVJ, r, hr, hsub⟩ := uniform_family_metric_disk_subset g hJ
      hg.continuousOn hC hCJ φ.open_source hzero
    let L : Set (ℝ × TangentBundle I M) :=
      {q | (q.1, q.2.proj) ∈ V ∧ q.2.snd ∈ gBall (g q.1) q.2.proj r}
    have hLφ : L ⊆ φ.source := fun q hq => hsub q hq.1 hq.2
    have hbase : Continuous (fun q : ℝ × TangentBundle I M => (q.1, q.2.proj)) :=
      continuous_fst.prodMk ((FiberBundle.continuous_proj E (TangentSpace I)).comp continuous_snd)
    have hnorm : ContinuousOn (fun q : ℝ × TangentBundle I M =>
        Real.sqrt ((g q.1).inner q.2.proj q.2.snd q.2.snd))
        ((fun q : ℝ × TangentBundle I M => (q.1, q.2.proj)) ⁻¹' V) :=
      (continuousOn_family_metric_norm g hg.continuousOn).mono
        (fun q hq => ⟨(hVJ hq).1, mem_univ _⟩)
    have hL : IsOpen L := hnorm.isOpen_inter_preimage (hV.preimage hbase) isOpen_Iio
    let Φ := DifferentialGeometry.Topology.PartialDiffeomorph.restrict φ L hL
    have hsource : Φ.source = L := inter_eq_right.mpr hLφ
    have hforward : Φ.toFun = G := hφG
    have htarget : Φ.target = G '' Φ.source := by
      rw [← Φ.toPartialEquiv.image_source_eq_target]
      exact congrArg (fun f => f '' Φ.source) hforward
    exact ⟨V, hV, hCV, hVJ, r, hr, Φ, hsource, htarget,
      (fun q hq => (hφD hq.1).1),
      (fun q hq => hAdomain q (hφD hq.1).2), hforward⟩
  · have hCempty : C = ∅ := not_nonempty_iff_eq_empty.mp hne
    let Φ : PartialDiffeomorph (𝓘(ℝ, ℝ).prod I.tangent)
        (𝓘(ℝ, ℝ).prod (I.prod I)) (ℝ × TangentBundle I M) (ℝ × (M × M)) ∞ :=
      { toFun := G
        invFun := fun q => (q.1, (⟨q.2.1, (0 : E)⟩ : TangentBundle I M))
        source := ∅
        target := ∅
        map_source' := fun _ h => h.elim
        map_target' := fun _ h => h.elim
        left_inv' := fun _ h => h.elim
        right_inv' := fun _ h => h.elim
        open_source := isOpen_empty
        open_target := isOpen_empty
        contMDiffOn_toFun := contMDiffOn_empty
        contMDiffOn_invFun := contMDiffOn_empty }
    refine ⟨∅, isOpen_empty, by simp [hCempty], empty_subset _, 1, one_pos, Φ, ?_, ?_, ?_, ?_, rfl⟩
    · ext q
      simp only [Φ, mem_empty_iff_false, mem_ofPred_eq, false_and]
    · exact (image_empty G).symm
    · exact empty_subset _
    · exact fun _ h => h.elim

end DifferentialGeometry.Geometry.Riemannian.Exponential
