/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorOrthonormalCore
import DifferentialGeometry.Geometry.Metric.BundleHom
import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative

/-!
# Countable compact smooth vector H¹ cores

The graph of a smooth tangent field and its actual covariant derivative carries
both compact-open topologies. On each fixed compact support, physical H¹ pairing
is continuous in this topology. A compact exhaustion then supplies separability
of the existing intrinsic H¹ completion and compatible finite trial spaces.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory TopologicalSpace
open scoped Manifold ContDiff Topology InnerProductSpace Bundle
namespace DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The canonical compact tangent lift into the actual H¹ completion. -/
def compactVectorToH1 (g : SmoothRiemannianMetric I M) :
    compactlySupportedSmoothTangentSections I M →ₗ[ℝ] TensorH1Compl g 1 0 :=
  (smoothToTensorH1Compl g 1 0).toLinearMap.comp (vectorCoreToTensorH1 g
    (compactlySupportedSmoothTangentSections I M).subtype
    compactlySupportedSmoothTangentSections_support)

private abbrev TangentHomBundle := TotalSpace (E →L[ℝ] E)
  (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)

private def tangentSectionMap (U : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    C(M, TangentBundle I M) := ⟨fun x => ⟨x, U x⟩, U.contMDiff.continuous⟩

private def derivativeSectionMap (g : SmoothRiemannianMetric I M)
    (U : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    C(M, TangentHomBundle (I := I) (M := M)) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  refine ⟨fun x => ⟨x, (LeviCivita g).toFun U x⟩, ?_⟩
  have h := (leviCivitaConnectionOfMetric_contMDiffCovariantDerivative g).contMDiff.contMDiff
    (show ContMDiffOn I (I.prod 𝓘(ℝ, E)) (∞ + 1)
      (fun x => (⟨x, U x⟩ : TangentBundle I M)) Set.univ from by
        simpa using U.contMDiff.contMDiffOn)
  rw [contMDiffOn_univ] at h
  exact h.continuous

private abbrev SupportedGraph (g : SmoothRiemannianMetric I M) (k : Set M) :=
  {f : C(M, TangentBundle I M) × C(M, TangentHomBundle (I := I) (M := M)) //
    ∃ U : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
      f = (tangentSectionMap U, derivativeSectionMap g U) ∧
      tsupport (U : ∀ x, TangentSpace I x) ⊆ k}

private def graphField {g : SmoothRiemannianMetric I M} {k : Set M}
    (f : SupportedGraph g k) : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  f.property.choose

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma graphField_maps {g : SmoothRiemannianMetric I M} {k : Set M}
    (f : SupportedGraph g k) :
    (tangentSectionMap (graphField f), derivativeSectionMap g (graphField f)) = f.val :=
  f.property.choose_spec.1.symm

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma graphField_support {g : SmoothRiemannianMetric I M} {k : Set M}
    (f : SupportedGraph g k) : tsupport (graphField f : ∀ x, TangentSpace I x) ⊆ k :=
  f.property.choose_spec.2

omit [I.Boundaryless] [SigmaCompactSpace M] in
private lemma continuous_graphField [LocallyCompactSpace M]
    {g : SmoothRiemannianMetric I M} {k : Set M} :
    Continuous (fun p : SupportedGraph g k × M =>
      (⟨p.2, graphField p.1 p.2⟩ : TangentBundle I M)) := by
  have h : Continuous (fun p : SupportedGraph g k × M => p.1.val.1 p.2) :=
    (continuous_subtype_val.comp continuous_fst).fst.eval continuous_snd
  apply h.congr
  intro p
  exact (congrArg (fun f => f.1 p.2) (graphField_maps p.1)).symm

omit [I.Boundaryless] [SigmaCompactSpace M] in
private lemma continuous_graphDerivative [LocallyCompactSpace M]
    {g : SmoothRiemannianMetric I M} {k : Set M} :
    Continuous (fun p : SupportedGraph g k × M =>
      (⟨p.2, (LeviCivita g).toFun (graphField p.1) p.2⟩ :
        TangentHomBundle (I := I) (M := M))) := by
  have h : Continuous (fun p : SupportedGraph g k × M => p.1.val.2 p.2) :=
    (continuous_subtype_val.comp continuous_fst).snd.eval continuous_snd
  apply h.congr
  intro p
  exact (congrArg (fun f => f.2 p.2) (graphField_maps p.1)).symm

private lemma secondCountable_totalSpace {B F : Type*} [TopologicalSpace B]
    [TopologicalSpace F] [SecondCountableTopology B] [SecondCountableTopology F]
    (V : B → Type*) [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
    [FiberBundle F V] : SecondCountableTopology (TotalSpace F V) := by
  let t := fun x : B => trivializationAt F V x
  obtain ⟨c, hc, hcover⟩ := isLindelof_univ.elim_countable_subcover
    (fun x => (t x).baseSet) (fun x => (t x).open_baseSet)
    (show (univ : Set B) ⊆ ⋃ x, (t x).baseSet from fun x _ =>
      mem_iUnion.mpr ⟨x, mem_baseSet_trivializationAt F V x⟩)
  let : Countable c := hc.to_subtype
  let : ∀ x : c, SecondCountableTopology (t x.val).source := fun x =>
    (t x.val).toOpenPartialHomeomorph.secondCountableTopology_source
  apply TopologicalSpace.secondCountableTopology_of_countable_cover
    (fun x : c => (t x.val).open_source)
  apply eq_univ_of_forall
  intro z
  obtain ⟨x, hx⟩ := mem_iUnion.mp (hcover (mem_univ z.1))
  obtain ⟨hxc, hz⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨⟨x, hxc⟩, (t x).mem_source.mpr hz⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma continuous_homPairing {X : Type*} [TopologicalSpace X]
    (g : SmoothRiemannianMetric I M) {b : X → M} (hb : Continuous b)
    {A B : ∀ z, TangentSpace I (b z) →L[ℝ] TangentSpace I (b z)}
    (hA : Continuous (fun z => (⟨b z, A z⟩ : TangentHomBundle (I := I) (M := M))))
    (hB : Continuous (fun z => (⟨b z, B z⟩ : TangentHomBundle (I := I) (M := M)))) :
    Continuous (fun z => (MetricFiberData.hom (tangentMetricData g (b z)).metric
      (tangentMetricData g (b z)).metric).inner (A z).toLinearMap (B z).toLinearMap) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let G := Bundle.homContMDiffRiemannianMetric (IB := I) (n := ∞)
    (FU := E) (FV := E) (TangentSpace I : M → Type _) (TangentSpace I : M → Type _)
  have hm := G.contMDiff.continuous.comp hb
  have ht := Continuous.clm_bundle_apply₂ (𝕜 := ℝ)
    (F₁ := E →L[ℝ] E) (F₂ := E →L[ℝ] E) (F₃ := ℝ)
    (E₁ := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
    (E₂ := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
    (E₃ := Bundle.Trivial M ℝ) (b := b) hm hA hB
  have h := continuous_snd.comp ((Bundle.Trivial.homeomorphProd M ℝ).continuous.comp ht)
  apply h.congr
  intro z
  change G.inner (b z) (A z) (B z) = _
  change G.toRiemannianMetric.inner (b z) (A z) (B z) = _
  rw [Bundle.homContMDiffRiemannianMetric_toRiemannianMetric,
    Bundle.homRiemannianMetric_eq_metricFiberData]
  exact MetricFiberData.hom_inner_congr
    (tangentMetricData g (b z)).metric (tangentMetricData g (b z)).metric
    (MetricFiberData.ofInnerProductSpace (F := TangentSpace I (b z)))
    (MetricFiberData.ofInnerProductSpace (F := TangentSpace I (b z)))
    (LinearEquiv.refl ℝ _) (LinearEquiv.refl ℝ _) (fun _ _ => rfl) (fun _ _ => rfl)
    (A z).toLinearMap (B z).toLinearMap

private def graphCompactField {g : SmoothRiemannianMetric I M} {k : Set M}
    (hk : IsCompact k) (f : SupportedGraph g k) :
    compactlySupportedSmoothTangentSections I M :=
  ⟨graphField f, hk.of_isClosed_subset (isClosed_tsupport _) (graphField_support f)⟩

private def graphToH1 (g : SmoothRiemannianMetric I M) {k : Set M} (hk : IsCompact k)
    (f : SupportedGraph g k) : TensorH1Compl g 1 0 :=
  compactVectorToH1 g (graphCompactField hk f)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma continuous_metricPairing {X : Type*} [TopologicalSpace X]
    (g : SmoothRiemannianMetric I M) {b : X → M} (hb : Continuous b)
    {v w : ∀ z, TangentSpace I (b z)}
    (hv : Continuous (fun z => (⟨b z, v z⟩ : TangentBundle I M)))
    (hw : Continuous (fun z => (⟨b z, w z⟩ : TangentBundle I M))) :
    Continuous (fun z => g.inner (b z) (v z) (w z)) := by
  have hm := g.contMDiff.continuous.comp hb
  have ht := Continuous.clm_bundle_apply₂ (𝕜 := ℝ) (F₁ := E) (F₂ := E) (F₃ := ℝ)
    (E₁ := TangentSpace I) (E₂ := TangentSpace I) (E₃ := Bundle.Trivial M ℝ)
    (b := b) hm hv hw
  exact continuous_snd.comp ((Bundle.Trivial.homeomorphProd M ℝ).continuous.comp ht)

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma graphDerivative_zero_off {g : SmoothRiemannianMetric I M} {k : Set M}
    (f : SupportedGraph g k) {x : M} (hx : x ∉ k) :
    (LeviCivita g).toFun (graphField f) x = 0 := by
  have hn : (tsupport (graphField f : ∀ x, TangentSpace I x))ᶜ ∈ 𝓝 x :=
    (isClosed_tsupport _).isOpen_compl.mem_nhds (fun h => hx (graphField_support f h))
  have he : ∀ᶠ y in 𝓝 x, graphField f y = (0 : TangentSpace I y) := by
    filter_upwards [hn] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have hc := (LeviCivita g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (graphField f).mdifferentiableAt
    (0 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯).mdifferentiableAt Filter.univ_mem he
  exact hc.trans ((LeviCivita g).isCovariantDerivativeOnUniv.zero (by trivial))

private lemma continuous_graphInner [LocallyCompactSpace M]
    (g : SmoothRiemannianMetric I M) {k : Set M} (hk : IsCompact k) :
    Continuous (fun p : SupportedGraph g k × SupportedGraph g k =>
      ⟪graphToH1 g hk p.1, graphToH1 g hk p.2⟫_ℝ) := by
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hm : Continuous (fun p : (SupportedGraph g k × SupportedGraph g k) × M =>
      g.inner p.2 (graphField p.1.1 p.2) (graphField p.1.2 p.2)) :=
    continuous_metricPairing g continuous_snd
      (continuous_graphField.comp (continuous_fst.fst.prodMk continuous_snd))
      (continuous_graphField.comp (continuous_fst.snd.prodMk continuous_snd))
  have hd : Continuous (fun p : (SupportedGraph g k × SupportedGraph g k) × M =>
      (MetricFiberData.hom (tangentMetricData g p.2).metric
        (tangentMetricData g p.2).metric).inner
        ((LeviCivita g).toFun (graphField p.1.1) p.2).toLinearMap
        ((LeviCivita g).toFun (graphField p.1.2) p.2).toLinearMap) :=
    continuous_homPairing g continuous_snd
      (continuous_graphDerivative.comp (continuous_fst.fst.prodMk continuous_snd))
      (continuous_graphDerivative.comp (continuous_fst.snd.prodMk continuous_snd))
  have him := continuousOn_integral_of_compact_support
    (μ := riemannianVolumeMeasure I M g) (s := Set.univ)
    (f := fun (p : SupportedGraph g k × SupportedGraph g k) x =>
      g.inner x (graphField p.1 x) (graphField p.2 x)) hk hm.continuousOn
    (fun p x _ hx => by
      have hz : graphField p.1 x = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => hx (graphField_support p.1 h))
      simp only [hz, map_zero, zero_apply])
  have hid := continuousOn_integral_of_compact_support
    (μ := riemannianVolumeMeasure I M g) (s := Set.univ)
    (f := fun (p : SupportedGraph g k × SupportedGraph g k) x =>
      (MetricFiberData.hom (tangentMetricData g x).metric
        (tangentMetricData g x).metric).inner
        ((LeviCivita g).toFun (graphField p.1) x).toLinearMap
        ((LeviCivita g).toFun (graphField p.2) x).toLinearMap) hk hd.continuousOn
    (fun p x _ hx => by
      rw [graphDerivative_zero_off p.1 hx]
      simp only [ContinuousLinearMap.toLinearMap_zero, MetricFiberData.inner, map_zero,
        LinearMap.zero_apply])
  rw [continuousOn_univ] at him hid
  apply (him.add hid).congr
  intro p
  exact (inner_vectorCoreToTensorH1 g (compactlySupportedSmoothTangentSections I M).subtype
    compactlySupportedSmoothTangentSections_support
    (graphCompactField hk p.1) (graphCompactField hk p.2)).symm

private lemma continuous_graphToH1 [LocallyCompactSpace M]
    (g : SmoothRiemannianMetric I M) {k : Set M} (hk : IsCompact k) :
    Continuous (graphToH1 g hk) := by
  rw [continuous_iff_continuous_dist]
  have h := continuous_graphInner g hk
  have hh := ((h.comp (continuous_fst.prodMk continuous_fst)).sub
    ((continuous_const (y := (2 : ℝ))).mul h)).add
      (h.comp (continuous_snd.prodMk continuous_snd))
  apply hh.sqrt.congr
  intro p
  rw [dist_eq_norm]
  have he : ⟪graphToH1 g hk p.1, graphToH1 g hk p.1⟫_ℝ -
      2 * ⟪graphToH1 g hk p.1, graphToH1 g hk p.2⟫_ℝ +
      ⟪graphToH1 g hk p.2, graphToH1 g hk p.2⟫_ℝ =
      ‖graphToH1 g hk p.1 - graphToH1 g hk p.2‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      inner_sub_right, real_inner_comm (graphToH1 g hk p.2)]
    ring
  change Real.sqrt (⟪graphToH1 g hk p.1, graphToH1 g hk p.1⟫_ℝ -
    2 * ⟪graphToH1 g hk p.1, graphToH1 g hk p.2⟫_ℝ +
      ⟪graphToH1 g hk p.2, graphToH1 g hk p.2⟫_ℝ) = _
  rw [he, Real.sqrt_sq (norm_nonneg _)]

private instance supportedGraphSecondCountable [LocallyCompactSpace M]
    [SecondCountableTopology M] [SecondCountableTopology (TangentBundle I M)]
    [SecondCountableTopology (TangentHomBundle (I := I) (M := M))]
    (g : SmoothRiemannianMetric I M) (k : Set M) :
    SecondCountableTopology (SupportedGraph g k) := by
  let : SecondCountableTopology C(M, TangentBundle I M) :=
    ContinuousMap.instSecondCountableTopology
  let : SecondCountableTopology C(M, TangentHomBundle (I := I) (M := M)) :=
    ContinuousMap.instSecondCountableTopology
  exact Topology.IsEmbedding.subtypeVal.secondCountableTopology

/-- The actual vector H¹ completion is separable, including empty manifolds and
zero-dimensional tangent fibers. -/
instance instSeparableSpaceTensorH1Vector (g : SmoothRiemannianMetric I M) :
    SeparableSpace (TensorH1Compl g 1 0) := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let : SecondCountableTopology (TangentBundle I M) :=
    secondCountable_totalSpace (F := E) (TangentSpace I : M → Type _)
  let : SecondCountableTopology (TangentHomBundle (I := I) (M := M)) :=
    secondCountable_totalSpace (F := E →L[ℝ] E)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
  let K := CompactExhaustion.choice M
  have hr : Set.range (compactVectorToH1 g) =
      ⋃ n, Set.range (graphToH1 g (K.isCompact n)) := by
    ext z
    constructor
    · rintro ⟨U, rfl⟩
      obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact
        (compactlySupportedSmoothTangentSections_support U)
      let f : SupportedGraph g (K n) :=
        ⟨(tangentSectionMap U.val, derivativeSectionMap g U.val), ⟨U.val, rfl, hn⟩⟩
      refine Set.mem_iUnion.mpr ⟨n, f, ?_⟩
      have hf : graphField f = U.val := by
        apply ContMDiffSection.ext
        intro x
        exact TotalSpace.mk_inj.mp (congrArg (fun q => q.1 x) (graphField_maps f))
      change compactVectorToH1 g (graphCompactField (K.isCompact n) f) = _
      congr 1
      exact Subtype.ext hf
    · intro hz
      obtain ⟨n, f, rfl⟩ := Set.mem_iUnion.mp hz
      exact ⟨graphCompactField (K.isCompact n) f, rfl⟩
  have hs : IsSeparable (Set.range (compactVectorToH1 g)) := by
    rw [hr]
    exact IsSeparable.iUnion fun n => isSeparable_range
      (continuous_graphToH1 g (K.isCompact n))
  exact (denseRange_compactTangentTensorH1 g).isSeparable_iff.mp hs

/-- The native forgetful map agrees with compact tangent realization. -/
@[simp] theorem TensorH1ComplToTensorL2_compactVectorToH1
    (g : SmoothRiemannianMetric I M) (U : compactlySupportedSmoothTangentSections I M) :
    TensorH1ComplToTensorL2 g 1 0 (compactVectorToH1 g U) = compactVectorToL2 g U :=
  TensorH1ComplToTensorL2_vectorCoreToTensorH1 g
    (compactlySupportedSmoothTangentSections I M).subtype
    compactlySupportedSmoothTangentSections_support U

/-- The existing H¹-to-L² map has genuinely dense range. -/
theorem denseRange_vectorH1ToL2 (g : SmoothRiemannianMetric I M) :
    DenseRange (TensorH1ComplToTensorL2 g 1 0) := by
  apply (denseRange_compactTangentTensorL2 g).mono
  rintro _ ⟨U, rfl⟩
  exact ⟨compactVectorToH1 g U, TensorH1ComplToTensorL2_compactVectorToH1 g U⟩

/-- One countable family of actual compact smooth tangent fields is dense in H¹,
and its canonical images are dense in L². -/
theorem exists_dense_compactTangent_H1_L2 (g : SmoothRiemannianMetric I M) :
    ∃ U : ℕ → compactlySupportedSmoothTangentSections I M,
      DenseRange (fun n => compactVectorToH1 g (U n)) ∧
      DenseRange (fun n => compactVectorToL2 g (U n)) := by
  let A : Set (TensorH1Compl g 1 0) := Set.range (compactVectorToH1 g)
  let : Nonempty A := ⟨⟨compactVectorToH1 g 0, ⟨0, rfl⟩⟩⟩
  let d : ℕ → A := denseSeq A
  choose U hU using fun n => (d n).property
  have hd : DenseRange (fun n => (d n).val) :=
    (denseRange_compactTangentTensorH1 g).denseRange_val.comp
      (denseRange_denseSeq A) continuous_subtype_val
  have hH : DenseRange (fun n => compactVectorToH1 g (U n)) := by
    simpa only [← hU] using hd
  refine ⟨U, hH, ?_⟩
  have hL := (denseRange_vectorH1ToL2 g).comp hH (TensorH1ComplToTensorL2 g 1 0).continuous
  simpa only [Function.comp_def, TensorH1ComplToTensorL2_compactVectorToH1] using hL

/-- Literal finite H¹ spans; zero, repeated and dependent generators are allowed. -/
def vectorH1CountableSpan (g : SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M) (n : ℕ) :
    Submodule ℝ (TensorH1Compl g 1 0) :=
  Submodule.span ℝ (Set.range (fun i : Fin n => compactVectorToH1 g (U i)))

/-- Each actual finite span inherits its genuine H¹ Hilbert inner product. -/
instance instFiniteDimensionalVectorH1CountableSpan (g : SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M) (n : ℕ) :
    FiniteDimensional ℝ (vectorH1CountableSpan g U n) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

/-- Prefix spans increase without any independence hypothesis. -/
theorem vectorH1CountableSpan_mono (g : SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M) :
    Monotone (vectorH1CountableSpan g U) := by
  intro m n hmn
  apply Submodule.span_mono
  rintro w ⟨i, rfl⟩
  exact ⟨⟨i, lt_of_lt_of_le i.isLt hmn⟩, rfl⟩

/-- Every finite H¹ span of arbitrary compact tangent generators admits an
injective compact smooth realization whose completed H¹ map is inclusion. -/
theorem exists_vectorH1Core_on_spans (g : SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M) :
    ∃ (J : ∀ n, vectorH1CountableSpan g U n →ₗ[ℝ]
        Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
      (hJ : ∀ n v, HasCompactSupport (J n v : ∀ x, TangentSpace I x)),
      (∀ n, Function.Injective (J n)) ∧
      ∀ n (v : vectorH1CountableSpan g U n),
        smoothToTensorH1Compl g 1 0 (vectorCoreToTensorH1 g (J n) (hJ n) v) = v.val := by
  let K := compactVectorToH1 g
  have hle (n : ℕ) : vectorH1CountableSpan g U n ≤ K.range := by
    apply Submodule.span_le.mpr
    rintro w ⟨i, rfl⟩
    exact ⟨U i, rfl⟩
  let : Module.Free ℝ K.range := Module.Free.of_divisionRing ℝ K.range
  let : Module.Projective ℝ K.range := Module.Projective.of_free
  obtain ⟨L, hL⟩ := K.rangeRestrict.exists_rightInverse_of_surjective K.range_rangeRestrict
  let J : ∀ n, vectorH1CountableSpan g U n →ₗ[ℝ]
      Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := fun n =>
    (compactlySupportedSmoothTangentSections I M).subtype.comp
      (L.comp (Submodule.inclusion (hle n)))
  have hJ : ∀ n v, HasCompactSupport (J n v : ∀ x, TangentSpace I x) :=
    fun n v => compactlySupportedSmoothTangentSections_support
      (L (Submodule.inclusion (hle n) v))
  have hK (n : ℕ) (v : vectorH1CountableSpan g U n) :
      K (L (Submodule.inclusion (hle n) v)) = v.val :=
    congrArg Subtype.val (LinearMap.congr_fun hL (Submodule.inclusion (hle n) v))
  refine ⟨J, hJ, ?_, ?_⟩
  · intro n v w h
    apply Subtype.ext
    have he : L (Submodule.inclusion (hle n) v) = L (Submodule.inclusion (hle n) w) :=
      Subtype.ext h
    exact (hK n v).symm.trans ((congrArg K he).trans (hK n w))
  · intro n v
    exact hK n v

/-- The physical H¹ pairing of compact tangent fields is actual mass plus
actual Levi-Civita covariant-gradient energy, with coefficient one. -/
theorem inner_compactVectorToH1 (g : SmoothRiemannianMetric I M)
    (U V : compactlySupportedSmoothTangentSections I M) :
    ⟪compactVectorToH1 g U, compactVectorToH1 g V⟫_ℝ =
      (∫ x, g.inner x (U.val x) (V.val x) ∂riemannianVolumeMeasure I M g) +
      ∫ x, (MetricFiberData.hom (tangentMetricData g x).metric
        (tangentMetricData g x).metric).inner
        ((LeviCivita g).toFun U.val x).toLinearMap
        ((LeviCivita g).toFun V.val x).toLinearMap ∂riemannianVolumeMeasure I M g :=
  inner_vectorCoreToTensorH1 g (compactlySupportedSmoothTangentSections I M).subtype
    compactlySupportedSmoothTangentSections_support U V

/-- Compact finite H¹ trials have increasing dense H¹ ranges and compatible
increasing dense L² images under the existing forgetful map. -/
theorem exists_dense_vectorH1Core_family (g : SmoothRiemannianMetric I M) :
    ∃ U : ℕ → compactlySupportedSmoothTangentSections I M,
      DenseRange (fun n => compactVectorToH1 g (U n)) ∧
      DenseRange (fun n => compactVectorToL2 g (U n)) ∧
      ∃ (J : ∀ n, vectorH1CountableSpan g U n →ₗ[ℝ]
          Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
        (hJ : ∀ n v, HasCompactSupport (J n v : ∀ x, TangentSpace I x)),
        (∀ n, Function.Injective (J n)) ∧
        (∀ n (v : vectorH1CountableSpan g U n),
          smoothToTensorH1Compl g 1 0 (vectorCoreToTensorH1 g (J n) (hJ n) v) = v.val) ∧
        (∀ n (v : vectorH1CountableSpan g U n),
          TensorH1ComplToTensorL2 g 1 0 v.val = vectorCoreToL2 g (J n) (hJ n) v) ∧
        Monotone (fun n => Set.range (fun v : vectorH1CountableSpan g U n =>
          smoothToTensorH1Compl g 1 0 (vectorCoreToTensorH1 g (J n) (hJ n) v))) ∧
        Dense (⋃ n, Set.range (fun v : vectorH1CountableSpan g U n =>
          smoothToTensorH1Compl g 1 0 (vectorCoreToTensorH1 g (J n) (hJ n) v))) ∧
        Monotone (fun n => Set.range (vectorCoreToL2 g (J n) (hJ n))) ∧
        Dense (⋃ n, Set.range (vectorCoreToL2 g (J n) (hJ n))) := by
  obtain ⟨U, hU, hUL⟩ := exists_dense_compactTangent_H1_L2 g
  obtain ⟨J, hJ, hJi, hH⟩ := exists_vectorH1Core_on_spans g U
  have hL (n : ℕ) (v : vectorH1CountableSpan g U n) :
      TensorH1ComplToTensorL2 g 1 0 v.val = vectorCoreToL2 g (J n) (hJ n) v := by
    rw [← hH n v]
    exact TensorH1ComplToTensorL2_vectorCoreToTensorH1 g (J n) (hJ n) v
  have hr (n : ℕ) : Set.range (fun v : vectorH1CountableSpan g U n =>
      smoothToTensorH1Compl g 1 0 (vectorCoreToTensorH1 g (J n) (hJ n) v)) =
      (vectorH1CountableSpan g U n : Set (TensorH1Compl g 1 0)) := by
    ext z
    constructor
    · rintro ⟨v, rfl⟩
      dsimp only
      rw [hH]
      exact v.property
    · intro hz
      exact ⟨⟨z, hz⟩, hH n ⟨z, hz⟩⟩
  have hrl (n : ℕ) : Set.range (vectorCoreToL2 g (J n) (hJ n)) =
      TensorH1ComplToTensorL2 g 1 0 '' (vectorH1CountableSpan g U n) := by
    ext z
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨v.val, v.property, hL n v⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, hv⟩, (hL n ⟨v, hv⟩).symm⟩
  refine ⟨U, hU, hUL, J, hJ, hJi, hH, hL, ?_, ?_, ?_, ?_⟩
  · intro m n hmn
    dsimp only
    rw [hr m, hr n]
    exact vectorH1CountableSpan_mono g U hmn
  · apply hU.mono
    rintro z ⟨i, rfl⟩
    apply Set.mem_iUnion.mpr
    refine ⟨i + 1, ?_⟩
    rw [hr]
    exact Submodule.subset_span ⟨⟨i, Nat.lt_succ_self i⟩, rfl⟩
  · intro m n hmn
    dsimp only
    rw [hrl m, hrl n]
    exact Set.image_mono (vectorH1CountableSpan_mono g U hmn)
  · apply hUL.mono
    rintro z ⟨i, rfl⟩
    apply Set.mem_iUnion.mpr
    refine ⟨i + 1, ?_⟩
    rw [hrl]
    exact ⟨compactVectorToH1 g (U i),
      Submodule.subset_span ⟨⟨i, Nat.lt_succ_self i⟩, rfl⟩,
      TensorH1ComplToTensorL2_compactVectorToH1 g (U i)⟩

end DifferentialGeometry.Integral.L2
