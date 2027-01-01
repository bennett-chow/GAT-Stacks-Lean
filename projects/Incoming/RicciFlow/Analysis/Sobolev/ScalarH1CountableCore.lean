/-
Copyright (c) 2026 Yuan Liao. All rights reserved.
No license is granted by this file.
Authors: Yuan Liao (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarMinimalForm
import DifferentialGeometry.Topology.Covering.Separation
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Countable compact smooth scalar H¹ cores

Fixed-support scalar functions are represented by their joint scalar and actual
gradient evaluation graph. Continuity of both physical pairings gives continuity
in the native H¹ norm. Compact exhaustion then proves native H¹ separability and
produces a countable family dense in both native H¹ and actual scalar L².

The literal finite prefix spans admit injective linear compact smooth scalar
realizations. Their canonical H¹ completions are the actual inclusions, and their
physical mass and gradient pairings have the original coefficient-one identities.
The algebraic right inverse is used only on the range of actual compact tests.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory TopologicalSpace
open scoped Manifold ContDiff Topology InnerProductSpace RealInnerProductSpace ENNReal
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] in
private lemma compactScalar_hasCompactSupport
    (f : compactlySupportedSmoothFunctions I M) : HasCompactSupport (f.val : M → ℝ) :=
  f.property

private def compactScalarLift (g : SmoothRiemannianMetric I M)
    (f : compactlySupportedSmoothFunctions I M) : TensorH1Compl g 0 0 :=
  smoothToTensorH1Compl g 0 0
    ⟨SmoothCcTensor.ofScalar g f.val f.val.contMDiff (compactScalar_hasCompactSupport f)⟩

private lemma scalarH1ToL2_compactScalarLift (g : SmoothRiemannianMetric I M)
    (f : compactlySupportedSmoothFunctions I M) :
    scalarH1ToL2 g (compactScalarLift g f) =
      (compactlySupportedSmoothFunctions_memLp g f.property).toLp f.val := by
  rw [compactScalarLift, scalarH1ToL2_smoothToTensorH1Compl]
  apply MemLp.toLp_congr
  exact Filter.Eventually.of_forall fun x =>
    congrFun (SmoothCcTensor.scalar0_ofScalar g f.val f.val.contMDiff
      (compactScalar_hasCompactSupport f)) x

private def compactScalarToH1 (g : SmoothRiemannianMetric I M) :
    compactlySupportedSmoothFunctions I M →ₗ[ℝ] TensorH1Compl g 0 0 where
  toFun := compactScalarLift g
  map_add' f h := by
    apply scalarH1ToL2_injective g
    rw [map_add, scalarH1ToL2_compactScalarLift, scalarH1ToL2_compactScalarLift,
      scalarH1ToL2_compactScalarLift]
    simpa only [Submodule.coe_add, ContMDiffMap.coe_add] using
      MemLp.toLp_add (compactlySupportedSmoothFunctions_memLp g f.property)
        (compactlySupportedSmoothFunctions_memLp g h.property)
  map_smul' c f := by
    apply scalarH1ToL2_injective g
    rw [map_smul, scalarH1ToL2_compactScalarLift, scalarH1ToL2_compactScalarLift]
    simpa only [Submodule.coe_smul, ContMDiffMap.coe_smul, RingHom.id_apply] using
      MemLp.toLp_const_smul c (compactlySupportedSmoothFunctions_memLp g f.property)

private lemma inner_compactScalarToH1 (g : SmoothRiemannianMetric I M)
    (f h : compactlySupportedSmoothFunctions I M) :
    ⟪compactScalarToH1 g f, compactScalarToH1 g h⟫_ℝ =
      (∫ x, f.val x * h.val x ∂riemannianVolumeMeasure I M g) +
      ∫ x, g.inner x (gradFun g f.val x) (gradFun g h.val x)
        ∂riemannianVolumeMeasure I M g := by
  change ⟪((⟨SmoothCcTensor.ofScalar g f.val f.val.contMDiff (compactScalar_hasCompactSupport f)⟩ :
      SmoothCcTensorH1 g 0 0) : TensorH1Compl g 0 0),
    ((⟨SmoothCcTensor.ofScalar g h.val h.val.contMDiff (compactScalar_hasCompactSupport h)⟩ :
      SmoothCcTensorH1 g 0 0) : TensorH1Compl g 0 0)⟫_ℝ = _
  rw [UniformSpace.Completion.inner_coe, SmoothCcTensorH1.inner_eq_scalar0_energy]
  dsimp only
  rw [SmoothCcTensor.scalar0_ofScalar, SmoothCcTensor.scalar0_ofScalar]

private lemma denseRange_compactScalarToH1 (g : SmoothRiemannianMetric I M) :
    DenseRange (compactScalarToH1 (I := I) (M := M) g) := by
  apply Dense.mono ?_ (dense_scalar_lifts_tensorH1Compl g)
  rintro a ⟨f, hf, hfc, rfl⟩
  exact ⟨⟨⟨f, hf⟩, hfc⟩, rfl⟩

private def scalarGradientGraph (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) : C(M, ℝ) × C(M, TangentBundle I M) :=
  (⟨f, f.contMDiff.continuous⟩,
    ⟨fun x => ⟨x, gradFun g f x⟩, (gradFun_contMDiff_total g f.contMDiff).continuous⟩)

omit [T2Space M] [SigmaCompactSpace M] in
private lemma scalarGradientGraph_injective (g : SmoothRiemannianMetric I M) :
    Function.Injective (scalarGradientGraph (I := I) (M := M) g) := by
  intro f h heq
  apply ContMDiffMap.ext
  intro x
  exact congrArg (fun p : C(M, ℝ) × C(M, TangentBundle I M) => p.1 x) heq

private abbrev SupportedScalarGraph (g : SmoothRiemannianMetric I M) (k : Set M) :=
  {p : C(M, ℝ) × C(M, TangentBundle I M) //
    ∃ f : C^∞⟮I, M; ℝ⟯, p = scalarGradientGraph g f ∧ tsupport (f : M → ℝ) ⊆ k}

private def supportedScalar {g : SmoothRiemannianMetric I M} {k : Set M}
    (p : SupportedScalarGraph g k) : C^∞⟮I, M; ℝ⟯ := p.property.choose

omit [T2Space M] [SigmaCompactSpace M] in
private lemma supportedScalar_graph {g : SmoothRiemannianMetric I M} {k : Set M}
    (p : SupportedScalarGraph g k) :
    scalarGradientGraph g (supportedScalar p) = p.val := p.property.choose_spec.1.symm

omit [T2Space M] [SigmaCompactSpace M] in
private lemma supportedScalar_support {g : SmoothRiemannianMetric I M} {k : Set M}
    (p : SupportedScalarGraph g k) :
    tsupport (supportedScalar p : M → ℝ) ⊆ k := p.property.choose_spec.2

omit [T2Space M] [SigmaCompactSpace M] in
private lemma continuous_supportedScalar [LocallyCompactSpace M]
    {g : SmoothRiemannianMetric I M} {k : Set M} :
    Continuous (fun p : SupportedScalarGraph g k × M => supportedScalar p.1 p.2) := by
  have h : Continuous (fun p : SupportedScalarGraph g k × M => p.1.val.1 p.2) :=
    ((continuous_fst.comp continuous_subtype_val).comp continuous_fst).eval continuous_snd
  apply h.congr
  intro p
  exact (congrArg (fun f : C(M, ℝ) × C(M, TangentBundle I M) => f.1 p.2)
    (supportedScalar_graph p.1)).symm

omit [T2Space M] [SigmaCompactSpace M] in
private lemma continuous_supportedGradient [LocallyCompactSpace M]
    {g : SmoothRiemannianMetric I M} {k : Set M} :
    Continuous (fun p : SupportedScalarGraph g k × M =>
      (⟨p.2, gradFun g (supportedScalar p.1) p.2⟩ : TangentBundle I M)) := by
  have h : Continuous (fun p : SupportedScalarGraph g k × M => p.1.val.2 p.2) :=
    ((continuous_snd.comp continuous_subtype_val).comp continuous_fst).eval continuous_snd
  apply h.congr
  intro p
  exact (congrArg (fun f : C(M, ℝ) × C(M, TangentBundle I M) => f.2 p.2)
    (supportedScalar_graph p.1)).symm

private def supportedCompactScalar {g : SmoothRiemannianMetric I M} {k : Set M}
    (hk : IsCompact k) (p : SupportedScalarGraph g k) :
    compactlySupportedSmoothFunctions I M :=
  ⟨supportedScalar p,
    hk.of_isClosed_subset (isClosed_tsupport _) (supportedScalar_support p)⟩

private def supportedToH1 (g : SmoothRiemannianMetric I M) {k : Set M}
    (hk : IsCompact k) (p : SupportedScalarGraph g k) : TensorH1Compl g 0 0 :=
  compactScalarToH1 g (supportedCompactScalar hk p)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma continuous_metricPairing {X : Type*} [TopologicalSpace X]
    (g : SmoothRiemannianMetric I M) {b : X → M} (hb : Continuous b)
    {v w : ∀ z, TangentSpace I (b z)}
    (hv : Continuous (fun z => (⟨b z, v z⟩ : TangentBundle I M)))
    (hw : Continuous (fun z => (⟨b z, w z⟩ : TangentBundle I M))) :
    Continuous (fun z => g.inner (b z) (v z) (w z)) := by
  have hm := g.contMDiff.continuous.comp hb
  have ht := Continuous.clm_bundle_apply₂
    (𝕜 := ℝ) (F₁ := E) (F₂ := E) (F₃ := ℝ)
    (E₁ := TangentSpace I) (E₂ := TangentSpace I) (E₃ := Bundle.Trivial M ℝ)
    (b := b) hm hv hw
  exact continuous_snd.comp ((Bundle.Trivial.homeomorphProd M ℝ).continuous.comp ht)

private lemma continuous_supportedInner [LocallyCompactSpace M]
    (g : SmoothRiemannianMetric I M) {k : Set M} (hk : IsCompact k) :
    Continuous (fun p : SupportedScalarGraph g k × SupportedScalarGraph g k =>
      ⟪supportedToH1 g hk p.1, supportedToH1 g hk p.2⟫_ℝ) := by
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hc : Continuous (fun p : (SupportedScalarGraph g k × SupportedScalarGraph g k) × M =>
      supportedScalar p.1.1 p.2 * supportedScalar p.1.2 p.2) :=
    (continuous_supportedScalar.comp (continuous_fst.fst.prodMk continuous_snd)).mul
      (continuous_supportedScalar.comp (continuous_fst.snd.prodMk continuous_snd))
  have hi := continuousOn_integral_of_compact_support
    (μ := riemannianVolumeMeasure I M g) (s := Set.univ)
    (f := fun (p : SupportedScalarGraph g k × SupportedScalarGraph g k) x =>
      supportedScalar p.1 x * supportedScalar p.2 x) hk hc.continuousOn
    (fun p x _ hx => by
      have hz : supportedScalar p.1 x = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => hx (supportedScalar_support p.1 h))
      simp only [hz, zero_mul])
  have hgc : Continuous (fun p : (SupportedScalarGraph g k × SupportedScalarGraph g k) × M =>
      g.inner p.2 (gradFun g (supportedScalar p.1.1) p.2)
        (gradFun g (supportedScalar p.1.2) p.2)) :=
    continuous_metricPairing g continuous_snd
      (continuous_supportedGradient.comp (continuous_fst.fst.prodMk continuous_snd))
      (continuous_supportedGradient.comp (continuous_fst.snd.prodMk continuous_snd))
  have hgi := continuousOn_integral_of_compact_support
    (μ := riemannianVolumeMeasure I M g) (s := Set.univ)
    (f := fun (p : SupportedScalarGraph g k × SupportedScalarGraph g k) x =>
      g.inner x (gradFun g (supportedScalar p.1) x)
        (gradFun g (supportedScalar p.2) x)) hk hgc.continuousOn
    (fun p x _ hx => by
      have hz : gradFun g (supportedScalar p.1) x = 0 := by
        by_contra hne
        exact hx (supportedScalar_support p.1 (support_gradFun_subset g _ hne))
      simp only [hz, map_zero, zero_apply])
  rw [continuousOn_univ] at hi hgi
  apply (hi.add hgi).congr
  intro p
  exact (inner_compactScalarToH1 g
    (supportedCompactScalar hk p.1) (supportedCompactScalar hk p.2)).symm

private lemma continuous_supportedToH1 [LocallyCompactSpace M]
    (g : SmoothRiemannianMetric I M) {k : Set M} (hk : IsCompact k) :
    Continuous (supportedToH1 g hk) := by
  rw [continuous_iff_continuous_dist]
  have h := continuous_supportedInner g hk
  have hh := ((h.comp (continuous_fst.prodMk continuous_fst)).sub
    ((continuous_const (y := (2 : ℝ))).mul h)).add
      (h.comp (continuous_snd.prodMk continuous_snd))
  apply hh.sqrt.congr
  intro p
  rw [dist_eq_norm]
  have he : ⟪supportedToH1 g hk p.1, supportedToH1 g hk p.1⟫_ℝ -
      2 * ⟪supportedToH1 g hk p.1, supportedToH1 g hk p.2⟫_ℝ +
      ⟪supportedToH1 g hk p.2, supportedToH1 g hk p.2⟫_ℝ =
      ‖supportedToH1 g hk p.1 - supportedToH1 g hk p.2‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      inner_sub_right, real_inner_comm (supportedToH1 g hk p.2)]
    ring
  change Real.sqrt (⟪supportedToH1 g hk p.1, supportedToH1 g hk p.1⟫_ℝ -
    2 * ⟪supportedToH1 g hk p.1, supportedToH1 g hk p.2⟫_ℝ +
    ⟪supportedToH1 g hk p.2, supportedToH1 g hk p.2⟫_ℝ) = _
  rw [he, Real.sqrt_sq (norm_nonneg _)]

private instance supportedScalarGraphSecondCountable [LocallyCompactSpace M]
    [SecondCountableTopology M] [SecondCountableTopology (TangentBundle I M)]
    (g : SmoothRiemannianMetric I M) (k : Set M) :
    SecondCountableTopology (SupportedScalarGraph g k) := by
  let : SecondCountableTopology C(M, ℝ) := ContinuousMap.instSecondCountableTopology
  let : SecondCountableTopology C(M, TangentBundle I M) :=
    ContinuousMap.instSecondCountableTopology
  exact Topology.IsEmbedding.subtypeVal.secondCountableTopology

/-- The actual native scalar H¹ completion is separable without a compactness premise. -/
instance instSeparableSpaceTensorH1Scalar (g : SmoothRiemannianMetric I M) :
    SeparableSpace (TensorH1Compl g 0 0) := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let : SecondCountableTopology (TangentBundle I M) :=
    DifferentialGeometry.Topology.Covering.secondCountableTopology_totalSpace
      (tangentBundleCore I M).toFiberBundleCore
  let : SecondCountableTopology C(M, ℝ) := ContinuousMap.instSecondCountableTopology
  let : SecondCountableTopology C(M, TangentBundle I M) :=
    ContinuousMap.instSecondCountableTopology
  let K := CompactExhaustion.choice M
  have hr : Set.range (compactScalarToH1 g) =
      ⋃ n, Set.range (supportedToH1 g (K.isCompact n)) := by
    ext z
    constructor
    · rintro ⟨f, rfl⟩
      obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact f.property
      let p : SupportedScalarGraph g (K n) :=
        ⟨scalarGradientGraph g f.val, ⟨f.val, rfl, hn⟩⟩
      refine Set.mem_iUnion.mpr ⟨n, p, ?_⟩
      have hp : supportedScalar p = f.val :=
        scalarGradientGraph_injective g (supportedScalar_graph p)
      change compactScalarToH1 g (supportedCompactScalar (K.isCompact n) p) = _
      congr 1
      exact Subtype.ext hp
    · intro hz
      obtain ⟨n, p, rfl⟩ := Set.mem_iUnion.mp hz
      exact ⟨supportedCompactScalar (K.isCompact n) p, rfl⟩
  have hs : IsSeparable (Set.range (compactScalarToH1 g)) := by
    rw [hr]
    exact IsSeparable.iUnion fun n => isSeparable_range
      (continuous_supportedToH1 g (K.isCompact n))
  exact (denseRange_compactScalarToH1 g).isSeparable_iff.mp hs

private lemma exists_dense_compactScalar_family (g : SmoothRiemannianMetric I M) :
    ∃ (v : ℕ → M → ℝ)
      (hv : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (v i))
      (hc : ∀ i, HasCompactSupport (v i)),
      DenseRange (fun i => smoothToTensorH1Compl g 0 0
        (⟨SmoothCcTensor.ofScalar g (v i) (hv i) (hc i)⟩ : SmoothCcTensorH1 g 0 0)) := by
  let A : Set (TensorH1Compl g 0 0) := Set.range (compactScalarToH1 g)
  let : Nonempty A := ⟨⟨compactScalarToH1 g 0, ⟨0, rfl⟩⟩⟩
  let d : ℕ → A := denseSeq A
  choose s hs using fun n => (d n).property
  refine ⟨(fun n => (s n).val), (fun n => (s n).val.contMDiff),
    (fun n => compactScalar_hasCompactSupport (s n)), ?_⟩
  have hd : DenseRange (fun n => (d n).val) :=
    (denseRange_compactScalarToH1 g).denseRange_val.comp
      (denseRange_denseSeq A) continuous_subtype_val
  change DenseRange (fun n => compactScalarToH1 g (s n))
  simpa only [← hs] using hd

/-- The literal native H¹ span of the first `n` canonical compact scalar lifts. -/
def scalarH1CountableSpan (g : SmoothRiemannianMetric I M)
    (v : ℕ → M → ℝ) (hv : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (v i))
    (hc : ∀ i, HasCompactSupport (v i)) (n : ℕ) : Submodule ℝ (TensorH1Compl g 0 0) :=
  Submodule.span ℝ (Set.range (fun i : Fin n => smoothToTensorH1Compl g 0 0
    (⟨SmoothCcTensor.ofScalar g (v i) (hv i) (hc i)⟩ : SmoothCcTensorH1 g 0 0)))

/-- The actual finite span is finite-dimensional, including dependent and zero lists. -/
instance instFiniteDimensionalScalarH1CountableSpan (g : SmoothRiemannianMetric I M)
    (v : ℕ → M → ℝ) (hv : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (v i))
    (hc : ∀ i, HasCompactSupport (v i)) (n : ℕ) :
    FiniteDimensional ℝ (scalarH1CountableSpan g v hv hc n) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

/-- Literal prefix spans increase without an independence or density hypothesis. -/
theorem scalarH1CountableSpan_mono (g : SmoothRiemannianMetric I M)
    (v : ℕ → M → ℝ) (hv : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (v i))
    (hc : ∀ i, HasCompactSupport (v i)) :
    Monotone (scalarH1CountableSpan g v hv hc) := by
  intro m n hmn
  apply Submodule.span_mono
  rintro a ⟨i, rfl⟩
  exact ⟨⟨i, lt_of_lt_of_le i.isLt hmn⟩, rfl⟩

omit [I.Boundaryless] in
private lemma integrable_compactScalar_mul (g : SmoothRiemannianMetric I M)
    (f h : compactlySupportedSmoothFunctions I M) :
    Integrable (fun x => f.val x * h.val x) (riemannianVolumeMeasure I M g) := by
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  exact (f.val.contMDiff.continuous.mul h.val.contMDiff.continuous).integrable_of_hasCompactSupport
    (compactScalar_hasCompactSupport h).mul_left

private lemma integrable_compactScalar_gradientPairing (g : SmoothRiemannianMetric I M)
    (f h : compactlySupportedSmoothFunctions I M) :
    Integrable (fun x => g.inner x (gradFun g f.val x) (gradFun g h.val x))
      (riemannianVolumeMeasure I M g) := by
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hp : Continuous (fun x => g.inner x (gradFun g f.val x) (gradFun g h.val x)) :=
    continuous_metricPairing g continuous_id
      (gradFun_contMDiff_total g f.val.contMDiff).continuous
      (gradFun_contMDiff_total g h.val.contMDiff).continuous
  apply hp.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (compactScalar_hasCompactSupport f)
  intro x hx
  by_contra hnot
  have hz : gradFun g f.val x = 0 := by
    by_contra hne
    exact hnot (support_gradFun_subset g f.val hne)
  exact hx (by simp only [hz, map_zero, zero_apply])

/-- Every actual finite span has a linear injective compact smooth realization,
with canonical completion, scalar class, and coefficient-one physical pairings. -/
theorem exists_scalarH1CountableSpan_realization (g : SmoothRiemannianMetric I M)
    (v : ℕ → M → ℝ) (hv : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (v i))
    (hc : ∀ i, HasCompactSupport (v i)) (n : ℕ) :
    let V := scalarH1CountableSpan g v hv hc n
    ∃ (J : V →ₗ[ℝ] C^∞⟮I, M; ℝ⟯)
      (hJ : ∀ a : V, HasCompactSupport (J a : M → ℝ))
      (hmem : ∀ a : V, MemLp (J a : M → ℝ) 2 (riemannianVolumeMeasure I M g)),
      Function.Injective J ∧
      (∀ a : V, smoothToTensorH1Compl g 0 0
        (⟨SmoothCcTensor.ofScalar g (J a) (J a).contMDiff (hJ a)⟩ :
          SmoothCcTensorH1 g 0 0) = (a : TensorH1Compl g 0 0)) ∧
      (∀ a : V, scalarH1ToL2 g (a : TensorH1Compl g 0 0) = (hmem a).toLp (J a)) ∧
      (∀ a b : V, Integrable (fun x => J a x * J b x)
        (riemannianVolumeMeasure I M g)) ∧
      (∀ a b : V, Integrable
        (fun x => g.inner x (gradFun g (J a) x) (gradFun g (J b) x))
        (riemannianVolumeMeasure I M g)) ∧
      (∀ a b : V, ⟪(a : TensorH1Compl g 0 0), (b : TensorH1Compl g 0 0)⟫_ℝ =
        (∫ x, J a x * J b x ∂riemannianVolumeMeasure I M g) +
        ∫ x, g.inner x (gradFun g (J a) x) (gradFun g (J b) x)
          ∂riemannianVolumeMeasure I M g) ∧
      (∀ a : V, ‖(a : TensorH1Compl g 0 0)‖ ^ 2 =
        (∫ x, (J a x) ^ 2 ∂riemannianVolumeMeasure I M g) +
        ∫ x, g.inner x (gradFun g (J a) x) (gradFun g (J a) x)
          ∂riemannianVolumeMeasure I M g) := by
  let V := scalarH1CountableSpan g v hv hc n
  let K := compactScalarToH1 g
  have hle : V ≤ K.range := by
    apply Submodule.span_le.mpr
    rintro a ⟨i, rfl⟩
    exact ⟨⟨⟨v i, hv i⟩, hc i⟩, rfl⟩
  let : Module.Free ℝ K.range := Module.Free.of_divisionRing ℝ K.range
  let : Module.Projective ℝ K.range := Module.Projective.of_free
  obtain ⟨L, hL⟩ := K.rangeRestrict.exists_rightInverse_of_surjective K.range_rangeRestrict
  let J : V →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ :=
    (compactlySupportedSmoothFunctions I M).subtype.comp
      (L.comp (Submodule.inclusion hle))
  have hJ : ∀ a : V, HasCompactSupport (J a : M → ℝ) := fun a =>
    compactScalar_hasCompactSupport (L (Submodule.inclusion hle a))
  have hmem : ∀ a : V, MemLp (J a : M → ℝ) 2 (riemannianVolumeMeasure I M g) :=
    fun a => compactlySupportedSmoothFunctions_memLp g (L (Submodule.inclusion hle a)).property
  have hK (a : V) : K (L (Submodule.inclusion hle a)) = a.val :=
    congrArg Subtype.val (LinearMap.congr_fun hL (Submodule.inclusion hle a))
  have hJi : Function.Injective J := by
    intro a b he
    apply Subtype.ext
    have hraw : L (Submodule.inclusion hle a) = L (Submodule.inclusion hle b) :=
      Subtype.ext he
    exact (hK a).symm.trans ((congrArg K hraw).trans (hK b))
  have hcom (a : V) : smoothToTensorH1Compl g 0 0
      (⟨SmoothCcTensor.ofScalar g (J a) (J a).contMDiff (hJ a)⟩ :
        SmoothCcTensorH1 g 0 0) = (a : TensorH1Compl g 0 0) := hK a
  have hclass (a : V) : scalarH1ToL2 g (a : TensorH1Compl g 0 0) =
      (hmem a).toLp (J a) := by
    rw [← hK a]
    exact scalarH1ToL2_compactScalarLift g (L (Submodule.inclusion hle a))
  have hpair (a b : V) : ⟪(a : TensorH1Compl g 0 0), (b : TensorH1Compl g 0 0)⟫_ℝ =
      (∫ x, J a x * J b x ∂riemannianVolumeMeasure I M g) +
      ∫ x, g.inner x (gradFun g (J a) x) (gradFun g (J b) x)
        ∂riemannianVolumeMeasure I M g := by
    rw [← hK a, ← hK b]
    exact inner_compactScalarToH1 g
      (L (Submodule.inclusion hle a)) (L (Submodule.inclusion hle b))
  refine ⟨J, hJ, hmem, hJi, hcom, hclass, ?_, ?_, hpair, ?_⟩
  · intro a b
    exact integrable_compactScalar_mul g
      (L (Submodule.inclusion hle a)) (L (Submodule.inclusion hle b))
  · intro a b
    exact integrable_compactScalar_gradientPairing g
      (L (Submodule.inclusion hle a)) (L (Submodule.inclusion hle b))
  · intro a
    have hp := hpair a a
    rw [real_inner_self_eq_norm_sq] at hp
    simpa only [pow_two] using hp


/-- Constructed countable compact scalar H¹ trials, their scalar L² dense family,
finite spans and physical smooth realizations, without any separability premise. -/
theorem exists_dense_scalarH1CountableCore (g : SmoothRiemannianMetric I M) :
  SeparableSpace (TensorH1Compl g 0 0) ∧
  ∃ (v : ℕ → M → ℝ)
    (hv : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (v i))
    (hc : ∀ i, HasCompactSupport (v i)),
  let A : ℕ → TensorH1Compl g 0 0 := fun i =>
    smoothToTensorH1Compl g 0 0
      (⟨SmoothCcTensor.ofScalar g (v i) (hv i) (hc i)⟩ : SmoothCcTensorH1 g 0 0)
  let V : ℕ → Submodule ℝ (TensorH1Compl g 0 0) := fun n =>
    Submodule.span ℝ (Set.range (fun i : Fin n => A i))
  DenseRange A ∧
  DenseRange (fun i => scalarH1ToL2 g (A i)) ∧
  (∀ n, FiniteDimensional ℝ (V n)) ∧ Monotone V ∧
  Dense (⋃ n, (V n : Set (TensorH1Compl g 0 0))) ∧
  Dense ((scalarH1ToL2 g) '' (⋃ n, (V n : Set (TensorH1Compl g 0 0)))) ∧
  (∀ n : ℕ,
    ∃ (J : V n →ₗ[ℝ] C^∞⟮I, M; ℝ⟯)
      (hJ : ∀ a : V n, HasCompactSupport (J a : M → ℝ))
      (hmem : ∀ a : V n,
        MemLp (J a : M → ℝ) 2 (riemannianVolumeMeasure I M g)),
      Function.Injective J ∧
      (∀ a : V n,
        smoothToTensorH1Compl g 0 0
          (⟨SmoothCcTensor.ofScalar g (J a) (J a).contMDiff (hJ a)⟩ :
            SmoothCcTensorH1 g 0 0) = (a : TensorH1Compl g 0 0)) ∧
      (∀ a : V n, scalarH1ToL2 g (a : TensorH1Compl g 0 0) =
        (hmem a).toLp (J a)) ∧
      (∀ a b : V n, Integrable (fun x => J a x * J b x)
        (riemannianVolumeMeasure I M g)) ∧
      (∀ a b : V n, Integrable
        (fun x => g.inner x (gradFun g (J a) x) (gradFun g (J b) x))
        (riemannianVolumeMeasure I M g)) ∧
      (∀ a b : V n,
        ⟪(a : TensorH1Compl g 0 0), (b : TensorH1Compl g 0 0)⟫_ℝ =
          (∫ x, J a x * J b x ∂riemannianVolumeMeasure I M g) +
          ∫ x, g.inner x (gradFun g (J a) x) (gradFun g (J b) x)
            ∂riemannianVolumeMeasure I M g) ∧
      (∀ a : V n, ‖(a : TensorH1Compl g 0 0)‖ ^ 2 =
        (∫ x, (J a x) ^ 2 ∂riemannianVolumeMeasure I M g) +
        ∫ x, g.inner x (gradFun g (J a) x) (gradFun g (J a) x)
          ∂riemannianVolumeMeasure I M g)) := by
  obtain ⟨v, hv, hc, hd⟩ := exists_dense_compactScalar_family g
  let A : ℕ → TensorH1Compl g 0 0 := fun i => smoothToTensorH1Compl g 0 0
    (⟨SmoothCcTensor.ofScalar g (v i) (hv i) (hc i)⟩ : SmoothCcTensorH1 g 0 0)
  change DenseRange A at hd
  have hj : DenseRange (fun i => scalarH1ToL2 g (A i)) :=
    (scalarH1ToL2_denseRange g).comp hd (scalarH1ToL2 g).continuous
  have hgen (i : ℕ) : A i ∈ scalarH1CountableSpan g v hv hc (i + 1) :=
    Submodule.subset_span ⟨⟨i, Nat.lt_succ_self i⟩, rfl⟩
  have hdunion : Dense (⋃ n, (scalarH1CountableSpan g v hv hc n :
      Set (TensorH1Compl g 0 0))) := by
    apply hd.mono
    rintro a ⟨i, rfl⟩
    exact Set.mem_iUnion.mpr ⟨i + 1, hgen i⟩
  have hjunion : Dense ((scalarH1ToL2 g) '' (⋃ n,
      (scalarH1CountableSpan g v hv hc n : Set (TensorH1Compl g 0 0)))) := by
    apply hj.mono
    rintro a ⟨i, rfl⟩
    exact ⟨A i, Set.mem_iUnion.mpr ⟨i + 1, hgen i⟩, rfl⟩
  exact ⟨inferInstance, v, hv, hc, hd, hj,
    (fun n => instFiniteDimensionalScalarH1CountableSpan g v hv hc n),
    scalarH1CountableSpan_mono g v hv hc, hdunion, hjunion,
    fun n => exists_scalarH1CountableSpan_realization g v hv hc n⟩

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
