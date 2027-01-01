/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorCoreDensity
import RicciFlow.Analysis.Integration.L2.VectorProjection
import DifferentialGeometry.Topology.Covering.Separation
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Countable compact smooth vector cores

Fixed-support smooth sections inherit a second-countable compact-open topology.
Their physical L² pairing varies continuously, and a compact exhaustion gives
separability in the existing tensor completion.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory TopologicalSpace
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private def tangentSectionMap (U : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    C(M, TangentBundle I M) := ⟨fun x => ⟨x, U x⟩, U.contMDiff.continuous⟩

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
private lemma tangentSectionMap_injective : Function.Injective
    (tangentSectionMap (I := I) (M := M)) := by
  intro U V h
  apply ContMDiffSection.ext
  intro x
  have hx := congrArg (fun f : C(M, TangentBundle I M) => f x) h
  exact (TotalSpace.mk_inj.mp hx)

private abbrev SupportedTangent (k : Set M) :=
  {f : C(M, TangentBundle I M) // ∃ U : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
    f = tangentSectionMap U ∧ tsupport (U : ∀ x, TangentSpace I x) ⊆ k}

private def supportedField {k : Set M} (f : SupportedTangent (I := I) k) :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := f.property.choose

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
private lemma supportedField_map {k : Set M} (f : SupportedTangent (I := I) k) :
    tangentSectionMap (supportedField f) = f.val := f.property.choose_spec.1.symm

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
private lemma supportedField_support {k : Set M} (f : SupportedTangent (I := I) k) :
    tsupport (supportedField f : ∀ x, TangentSpace I x) ⊆ k := f.property.choose_spec.2

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
private lemma continuous_supportedField [LocallyCompactSpace M] {k : Set M} :
    Continuous (fun p : SupportedTangent (I := I) k × M =>
      (⟨p.2, supportedField p.1 p.2⟩ : TangentBundle I M)) := by
  have h : Continuous (fun p : SupportedTangent (I := I) k × M => p.1.val p.2) :=
    (continuous_subtype_val.comp continuous_fst).eval continuous_snd
  apply h.congr
  intro p
  exact (congrArg (fun f : C(M, TangentBundle I M) => f p.2)
    (supportedField_map p.1)).symm

private def supportedCompactField {k : Set M} (hk : IsCompact k)
    (f : SupportedTangent (I := I) k) : compactlySupportedSmoothTangentSections I M :=
  ⟨supportedField f, by
    change HasCompactSupport (supportedField f : ∀ x, TangentSpace I x)
    exact hk.of_isClosed_subset (isClosed_tsupport _) (supportedField_support f)⟩

private def compactFieldToL2 (g : SmoothRiemannianMetric I M) :
    compactlySupportedSmoothTangentSections I M →ₗ[ℝ] TensorL2 1 0 g :=
  (SmoothCcTensor.toL2 (g := g)).toLinearMap.comp (compactTangentTensorEquiv g).toLinearMap

private lemma inner_compactFieldToL2 (g : SmoothRiemannianMetric I M)
    (U V : compactlySupportedSmoothTangentSections I M) :
    ⟪compactFieldToL2 g U, compactFieldToL2 g V⟫_ℝ =
      ∫ x, g.inner x (U.val x) (V.val x) ∂riemannianVolumeMeasure I M g := by
  exact inner_vectorCoreToTensor g (compactlySupportedSmoothTangentSections I M).subtype
    compactlySupportedSmoothTangentSections_support U V

private def supportedToL2 (g : SmoothRiemannianMetric I M) {k : Set M} (hk : IsCompact k)
    (f : SupportedTangent (I := I) k) : TensorL2 1 0 g :=
  compactFieldToL2 g (supportedCompactField hk f)

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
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
    Continuous (fun p : SupportedTangent (I := I) k × SupportedTangent (I := I) k =>
      ⟪supportedToL2 g hk p.1, supportedToL2 g hk p.2⟫_ℝ) := by
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  have hc : Continuous (fun p : (SupportedTangent (I := I) k ×
      SupportedTangent (I := I) k) × M =>
      g.inner p.2 (supportedField p.1.1 p.2) (supportedField p.1.2 p.2)) :=
    continuous_metricPairing g continuous_snd
      (continuous_supportedField.comp (continuous_fst.fst.prodMk continuous_snd))
      (continuous_supportedField.comp (continuous_fst.snd.prodMk continuous_snd))
  have hi := continuousOn_integral_of_compact_support
    (μ := riemannianVolumeMeasure I M g) (s := Set.univ)
    (f := fun (p : SupportedTangent (I := I) k × SupportedTangent (I := I) k) x =>
      g.inner x (supportedField p.1 x) (supportedField p.2 x)) hk hc.continuousOn
    (fun p x _ hx => by
      have hz : supportedField p.1 x = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => hx (supportedField_support p.1 h))
      simp only [hz, map_zero, zero_apply])
  rw [continuousOn_univ] at hi
  simpa only [supportedToL2, inner_compactFieldToL2, supportedCompactField] using hi

private lemma continuous_supportedToL2 [LocallyCompactSpace M]
    (g : SmoothRiemannianMetric I M) {k : Set M} (hk : IsCompact k) :
    Continuous (supportedToL2 g hk) := by
  rw [continuous_iff_continuous_dist]
  have h := continuous_supportedInner g hk
  have hh := ((h.comp (continuous_fst.prodMk continuous_fst)).sub
    ((continuous_const (y := (2 : ℝ))).mul h)).add
      (h.comp (continuous_snd.prodMk continuous_snd))
  apply hh.sqrt.congr
  intro p
  rw [dist_eq_norm]
  have he : ⟪supportedToL2 g hk p.1, supportedToL2 g hk p.1⟫_ℝ -
      2 * ⟪supportedToL2 g hk p.1, supportedToL2 g hk p.2⟫_ℝ +
      ⟪supportedToL2 g hk p.2, supportedToL2 g hk p.2⟫_ℝ =
      ‖supportedToL2 g hk p.1 - supportedToL2 g hk p.2‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      inner_sub_right, real_inner_comm (supportedToL2 g hk p.2)]
    ring
  change Real.sqrt (⟪supportedToL2 g hk p.1, supportedToL2 g hk p.1⟫_ℝ -
    2 * ⟪supportedToL2 g hk p.1, supportedToL2 g hk p.2⟫_ℝ +
    ⟪supportedToL2 g hk p.2, supportedToL2 g hk p.2⟫_ℝ) = _
  rw [he, Real.sqrt_sq (norm_nonneg _)]

private instance supportedTangentSecondCountable [LocallyCompactSpace M]
    [SecondCountableTopology M] [SecondCountableTopology (TangentBundle I M)] (k : Set M) :
    SecondCountableTopology (SupportedTangent (I := I) k) := by
  let : SecondCountableTopology C(M, TangentBundle I M) :=
    ContinuousMap.instSecondCountableTopology
  exact Topology.IsEmbedding.subtypeVal.secondCountableTopology

/-- The existing intrinsic vector tensor L² completion is separable on every
finite-dimensional sigma-compact smooth Hausdorff manifold. -/
instance instSeparableSpaceTensorL2Vector (g : SmoothRiemannianMetric I M) :
    SeparableSpace (TensorL2 1 0 g) := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let : SecondCountableTopology (TangentBundle I M) :=
    DifferentialGeometry.Topology.Covering.secondCountableTopology_totalSpace
      (tangentBundleCore I M).toFiberBundleCore
  let K := CompactExhaustion.choice M
  have hr : Set.range (compactFieldToL2 g) =
      ⋃ n, Set.range (supportedToL2 g (K.isCompact n)) := by
    ext z
    constructor
    · rintro ⟨U, rfl⟩
      obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact
        (compactlySupportedSmoothTangentSections_support U)
      let f : SupportedTangent (I := I) (K n) :=
        ⟨tangentSectionMap U.val, ⟨U.val, rfl, hn⟩⟩
      refine Set.mem_iUnion.mpr ⟨n, f, ?_⟩
      have hf : supportedField f = U.val :=
        tangentSectionMap_injective (supportedField_map f)
      change compactFieldToL2 g (supportedCompactField (K.isCompact n) f) = _
      congr 1
      exact Subtype.ext hf
    · intro hz
      obtain ⟨n, f, rfl⟩ := Set.mem_iUnion.mp hz
      exact ⟨supportedCompactField (K.isCompact n) f, rfl⟩
  have hs : IsSeparable (Set.range (compactFieldToL2 g)) := by
    rw [hr]
    exact IsSeparable.iUnion fun n => isSeparable_range
      (continuous_supportedToL2 g (K.isCompact n))
  exact (denseRange_compactTangentTensorL2 g).isSeparable_iff.mp hs

/-- There is a countable dense sequence of actual compact smooth rank-(1,0)
tensors in the native completed L² space. -/
theorem exists_dense_smoothCcTensor_vector (g : SmoothRiemannianMetric I M) :
    ∃ s : ℕ → SmoothCcTensor g 1 0,
      DenseRange (fun n => (s n : TensorL2 1 0 g)) := by
  let A : Set (TensorL2 1 0 g) := Set.range (fun S : SmoothCcTensor g 1 0 =>
    (S : TensorL2 1 0 g))
  let : Nonempty A := ⟨⟨((0 : SmoothCcTensor g 1 0) : TensorL2 1 0 g), ⟨0, rfl⟩⟩⟩
  let d : ℕ → A := denseSeq A
  choose s hs using fun n => (d n).property
  refine ⟨s, ?_⟩
  have hd : DenseRange (fun n => (d n).val) :=
    (UniformSpace.Completion.denseRange_coe (α := SmoothCcTensor g 1 0)).denseRange_val.comp
      (denseRange_denseSeq A) continuous_subtype_val
  simpa only [← hs] using hd

/-- The actual completed span of the first `n` compact smooth generators.
Dependent and repeated generators contribute only their actual span. -/
def vectorCountableSpan (g : SmoothRiemannianMetric I M)
    (s : ℕ → SmoothCcTensor g 1 0) (n : ℕ) : Submodule ℝ (TensorL2 1 0 g) :=
  Submodule.span ℝ (Set.range (fun i : Fin n => (s i : TensorL2 1 0 g)))

/-- Each actual finite span inherits the native Hilbert inner product and is
finite-dimensional, including the zero span and dependent generator lists. -/
instance instFiniteDimensionalVectorCountableSpan (g : SmoothRiemannianMetric I M)
    (s : ℕ → SmoothCcTensor g 1 0) (n : ℕ) :
    FiniteDimensional ℝ (vectorCountableSpan g s n) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

/-- The finite-index definition is exactly the span of the first `n` values. -/
theorem vectorCountableSpan_eq (g : SmoothRiemannianMetric I M)
    (s : ℕ → SmoothCcTensor g 1 0) (n : ℕ) :
    vectorCountableSpan g s n = Submodule.span ℝ
      {w : TensorL2 1 0 g | ∃ i : ℕ, i < n ∧ w = (s i : TensorL2 1 0 g)} := by
  apply congrArg (Submodule.span ℝ)
  ext w
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, i.isLt, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, rfl⟩

/-- Actual finite spans increase with the number of generators. -/
theorem vectorCountableSpan_mono (g : SmoothRiemannianMetric I M)
    (s : ℕ → SmoothCcTensor g 1 0) : Monotone (vectorCountableSpan g s) := by
  intro m n hmn
  apply Submodule.span_mono
  rintro w ⟨i, rfl⟩
  exact ⟨⟨i, lt_of_lt_of_le i.isLt hmn⟩, rfl⟩

/-- Every finite span of arbitrary compact tensor generators has an injective
compact smooth tangent realization whose canonical completed map is inclusion. -/
theorem exists_vectorCore_on_spans (g : SmoothRiemannianMetric I M)
    (s : ℕ → SmoothCcTensor g 1 0) :
    ∃ (J : ∀ n, vectorCountableSpan g s n →ₗ[ℝ]
        Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
      (hJ : ∀ n v, HasCompactSupport (J n v : ∀ x, TangentSpace I x)),
      (∀ n, Function.Injective (J n)) ∧
      ∀ n (v : vectorCountableSpan g s n), vectorCoreToL2 g (J n) (hJ n) v = v.val := by
  let K := compactFieldToL2 g
  have hle (n : ℕ) : vectorCountableSpan g s n ≤ K.range := by
    apply Submodule.span_le.mpr
    rintro w ⟨i, rfl⟩
    refine ⟨(compactTangentTensorEquiv g).symm (s i), ?_⟩
    change ((compactTangentTensorEquiv g ((compactTangentTensorEquiv g).symm (s i))) :
      TensorL2 1 0 g) = _
    rw [LinearEquiv.apply_symm_apply]
  let : Module.Free ℝ K.range := Module.Free.of_divisionRing ℝ K.range
  let : Module.Projective ℝ K.range := Module.Projective.of_free
  obtain ⟨L, hL⟩ := K.rangeRestrict.exists_rightInverse_of_surjective K.range_rangeRestrict
  let J : ∀ n, vectorCountableSpan g s n →ₗ[ℝ]
      Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := fun n =>
    (compactlySupportedSmoothTangentSections I M).subtype.comp
      (L.comp (Submodule.inclusion (hle n)))
  have hJ : ∀ n v, HasCompactSupport (J n v : ∀ x, TangentSpace I x) :=
    fun n v => compactlySupportedSmoothTangentSections_support
      (L (Submodule.inclusion (hle n) v))
  have hK (n : ℕ) (v : vectorCountableSpan g s n) :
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

/-- There are actual finite-dimensional compact smooth vector trials with
injective canonical embeddings, increasing completed ranges, and dense union. -/
theorem exists_dense_vectorCore_family (g : SmoothRiemannianMetric I M) :
    ∃ s : ℕ → SmoothCcTensor g 1 0,
      DenseRange (fun n => (s n : TensorL2 1 0 g)) ∧
      ∃ (J : ∀ n, vectorCountableSpan g s n →ₗ[ℝ]
          Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
        (hJ : ∀ n v, HasCompactSupport (J n v : ∀ x, TangentSpace I x)),
        (∀ n, Function.Injective (J n)) ∧
        (∀ n (v : vectorCountableSpan g s n),
          vectorCoreToL2 g (J n) (hJ n) v = v.val) ∧
        Monotone (fun n => Set.range (vectorCoreToL2 g (J n) (hJ n))) ∧
        Dense (⋃ n, Set.range (vectorCoreToL2 g (J n) (hJ n))) := by
  obtain ⟨s, hs⟩ := exists_dense_smoothCcTensor_vector g
  obtain ⟨J, hJ, hJi, hcomm⟩ := exists_vectorCore_on_spans g s
  have hr (n : ℕ) : Set.range (vectorCoreToL2 g (J n) (hJ n)) =
      (vectorCountableSpan g s n : Set (TensorL2 1 0 g)) := by
    ext z
    constructor
    · rintro ⟨v, rfl⟩
      rw [hcomm]
      exact v.property
    · intro hz
      exact ⟨⟨z, hz⟩, hcomm n ⟨z, hz⟩⟩
  refine ⟨s, hs, J, hJ, hJi, hcomm, ?_, ?_⟩
  · intro m n hmn
    change Set.range (vectorCoreToL2 g (J m) (hJ m)) ⊆
      Set.range (vectorCoreToL2 g (J n) (hJ n))
    rw [hr m, hr n]
    exact vectorCountableSpan_mono g s hmn
  · apply hs.mono
    rintro z ⟨i, rfl⟩
    apply Set.mem_iUnion.mpr
    refine ⟨i + 1, ?_⟩
    rw [hr]
    exact Submodule.subset_span ⟨⟨i, Nat.lt_succ_self i⟩, rfl⟩

end DifferentialGeometry.Integral.L2
end
