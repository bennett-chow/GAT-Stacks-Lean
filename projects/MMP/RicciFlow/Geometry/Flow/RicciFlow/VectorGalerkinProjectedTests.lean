/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorH1TimeTestApproximation
import RicciFlow.Geometry.Flow.RicciFlow.VectorGalerkinVariableTests

/-!
# Canonical projected vector time tests

One fixed-reference native compact family supplies raw time tests, literal finite
generator support, and the physical identities for its actual finite evolution.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.PDE.RicciFlow.ProjectedVectorTests
open DifferentialGeometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Literal finite union of the original compact generators' closed supports. -/
def generatorSupport (U : ℕ → compactlySupportedSmoothTangentSections I M) (n : ℕ) :
    Set M := ⋃ i : Fin n, tsupport ((U i).val : ∀ x, TangentSpace I x)

/-- The raw spatial test is exactly the chosen realization of the native projection coefficient. -/
def rawTest (g : SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M)
    (J : ∀ n, vectorH1CountableSpan g U n →ₗ[ℝ]
      Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (n : ℕ) (β : ℝ → TensorH1Compl g 1 0) (t : ℝ) :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  J n (vectorH1TimeCoefficient g U n β t)

/-- Actual finite combinations, prefix coherence and one support bound for all coefficients. -/
def RealizationSupport (g : SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M)
    (J : ∀ n, vectorH1CountableSpan g U n →ₗ[ℝ]
      Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) : Prop :=
  (∀ n (v : vectorH1CountableSpan g U n), ∃ a : Fin n → ℝ,
    J n v = ∑ i : Fin n, a i • (U i).val) ∧
  (∀ m n (hmn : m ≤ n) (v : vectorH1CountableSpan g U m),
    J n (Submodule.inclusion (vectorH1CountableSpan_mono g U hmn) v) = J m v) ∧
  (∀ n, IsCompact (generatorSupport U n) ∧
    ∀ v, tsupport (J n v : ∀ x, TangentSpace I x) ⊆ generatorSupport U n) ∧
  (∀ n (β β' : ℝ → TensorH1Compl g 1 0) t,
    tsupport (rawTest g U J n β t : ∀ x, TangentSpace I x) ⊆ generatorSupport U n ∧
    tsupport (rawTest g U J n β' t : ∀ x, TangentSpace I x) ⊆ generatorSupport U n) ∧
  generatorSupport U 0 = ∅ ∧
  ∀ β : ℝ → TensorH1Compl g 1 0, ∀ t, rawTest g U J 0 β t = 0

/-- Within-slab time derivatives of the actual raw field at each spatial point. -/
def RawTimeRegularity (g : SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M)
    (J : ∀ n, vectorH1CountableSpan g U n →ₗ[ℝ]
      Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (a b : ℝ) (β β' : ℝ → TensorH1Compl g 1 0) : Prop :=
  ∀ n (x : M),
    ContinuousOn (fun t => rawTest g U J n β t x) (Icc a b) ∧
    ContinuousOn (fun t => rawTest g U J n β' t x) (Icc a b) ∧
    ∀ t ∈ Icc a b, HasDerivWithinAt (fun s => rawTest g U J n β s x)
      (rawTest g U J n β' t x) (Icc a b) t

/-- Every prescribed raw zero set and zero neighborhood is preserved, without path regularity. -/
def RawZeroPreservation (g : SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M)
    (J : ∀ n, vectorH1CountableSpan g U n →ₗ[ℝ]
      Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) : Prop :=
  ∀ β : ℝ → TensorH1Compl g 1 0,
    (∀ s : Set ℝ, EqOn β 0 s → ∀ n, EqOn (rawTest g U J n β) 0 s) ∧
    ∀ t, β =ᶠ[𝓝 t] 0 → ∀ n, rawTest g U J n β =ᶠ[𝓝 t] 0

/-- The entire accepted292 time-approximation conclusion, on the same constructed family. -/
def TimeApproximation (g : SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M)
    (J : ∀ n, vectorH1CountableSpan g U n →ₗ[ℝ]
      Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ n v, HasCompactSupport (J n v : ∀ x, TangentSpace I x)) : Prop :=
  VectorH1CompactUniform g U ∧
  (∀ β : ℝ → TensorH1Compl g 1 0, VectorH1TimeZeroPreservation g U J hJ β) ∧
  ∀ a b : ℝ, a < b → ∀ β β' : ℝ → TensorH1Compl g 1 0,
    ContinuousOn β (Icc a b) → ContinuousOn β' (Icc a b) →
    (∀ t ∈ Icc a b, HasDerivWithinAt β (β' t) (Icc a b) t) →
    VectorH1TimeRegularity g U a b β β' ∧
    VectorH1TimeRealization g U J hJ β ∧ VectorH1TimeRealization g U J hJ β' ∧
    VectorH1SlabUniform g U a b β β' ∧
    VectorH1TimeErrorLaws g U a b β ∧ VectorH1TimeErrorLaws g U a b β' ∧
    RawTimeRegularity g U J a b β β' ∧
    ∀ n,
      (β a = 0 → vectorH1TimeProjection g U n β a = 0 ∧
        vectorH1TimeCoefficient g U n β a = 0 ∧
        vectorH1ProjectionField g U J hJ n (β a) = 0 ∧ rawTest g U J n β a = 0) ∧
      (β b = 0 → vectorH1TimeProjection g U n β b = 0 ∧
        vectorH1TimeCoefficient g U n β b = 0 ∧
        vectorH1ProjectionField g U J hJ n (β b) = 0 ∧ rawTest g U J n β b = 0)

/-- Full physical variable-test identity for specified actual finite test paths. -/
def PhysicalTestIdentity {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x))
    (c T : ℝ) (γ q q' : ℝ → V) : Prop :=
  let g := fun t => S.family.metric (c - t)
  let m := fun t => vectorGalerkinMass (g t) J hJ (γ t) (q t)
  let p := fun t => vectorGalerkinMass (g t) J hJ (γ t) (q' t)
  let H := fun t => vectorDirichletForm (g t) J hJ (γ t) (q t)
  let R := fun t => ∫ x, ricciTensor (g t) x (J (γ t) x) (J (q t) x)
    ∂riemannianVolumeMeasure I M (g t)
  (∀ t ∈ Icc (0 : ℝ) T,
    Integrable (fun x => (g t).inner x (J (γ t) x) (J (q t) x))
      (riemannianVolumeMeasure I M (g t)) ∧
    Integrable (fun x => (g t).inner x (J (γ t) x) (J (q' t) x))
      (riemannianVolumeMeasure I M (g t)) ∧
    Integrable (fun x => (MetricFiberData.hom (tangentMetricData (g t) x).metric
      (tangentMetricData (g t) x).metric).inner
      ((LeviCivita (g t)).toFun (J (γ t)) x).toLinearMap
      ((LeviCivita (g t)).toFun (J (q t)) x).toLinearMap)
      (riemannianVolumeMeasure I M (g t)) ∧
    Integrable (fun x => ricciTensor (g t) x (J (γ t) x) (J (q t) x))
      (riemannianVolumeMeasure I M (g t))) ∧
  ContinuousOn m (Icc (0 : ℝ) T) ∧ ContinuousOn p (Icc (0 : ℝ) T) ∧
  ContinuousOn H (Icc (0 : ℝ) T) ∧ ContinuousOn R (Icc (0 : ℝ) T) ∧
  (∀ t ∈ Ico (0 : ℝ) T,
    HasDerivWithinAt m (p t + R t - H t) (Icc (0 : ℝ) T) t) ∧
  (∀ a ∈ Icc (0 : ℝ) T, ∀ b ∈ Icc (0 : ℝ) T,
    IntervalIntegrable p volume a b ∧ IntervalIntegrable H volume a b ∧
    IntervalIntegrable R volume a b ∧
    m b - m a = ∫ t in a..b, p t + R t - H t) ∧
  (q 0 = 0 → q T = 0 →
    (∫ t in (0 : ℝ)..T, p t) = ∫ t in (0 : ℝ)..T, H t - R t)

/-- Honest general actual-solution specialization: no injectivity or scalar premise. -/
def GeneralProjectedTests (g : SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M)
    (J : ∀ n, vectorH1CountableSpan g U n →ₗ[ℝ]
      Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ n v, HasCompactSupport (J n v : ∀ x, TangentSpace I x)) : Prop :=
  ∀ {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D), IsSolutionOn S →
    ∀ {c T : ℝ}, 0 < T → (∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular) →
    ∀ n (γ : ℝ → vectorH1CountableSpan g U n),
      IsReversedVectorGalerkinOn S (J n) (hJ n) c T γ →
    ∀ β β' : ℝ → TensorH1Compl g 1 0,
      ContinuousOn β (Icc (0 : ℝ) T) → ContinuousOn β' (Icc (0 : ℝ) T) →
      (∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt β (β' t) (Icc (0 : ℝ) T) t) →
      PhysicalTestIdentity S (J n) (hJ n) c T γ
        (vectorH1TimeCoefficient g U n β) (vectorH1TimeCoefficient g U n β')

/-- Exact native finite evolution and the physical identity against the same projected tests. -/
def CanonicalProjectedTests (g : SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M)
    (J : ∀ n, vectorH1CountableSpan g U n →ₗ[ℝ]
      Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ n v, HasCompactSupport (J n v : ∀ x, TangentSpace I x))
    (hJi : ∀ n, Function.Injective (J n)) : Prop :=
  ∀ {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T B : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hscalar : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      -B ≤ metricScalarAt (S.family.metric (c - t)) x) (n : ℕ)
    (u : TensorL2 1 0 (S.family.metric c)),
    let γ := vectorGalerkinPath S (J n) (hJ n) hS (hJi n) hT hreg hscalar u
    IsReversedVectorGalerkinOn S (J n) (hJ n) c T γ ∧
    γ 0 = vectorL2ProjectionCoeff (S.family.metric c) (J n) (hJ n) (hJi n) u ∧
    (∀ t : Icc (0 : ℝ) T,
      vectorGalerkinEvolution S (J n) (hJ n) hS (hJi n) hT hreg hscalar t u = γ t) ∧
    ∀ β β' : ℝ → TensorH1Compl g 1 0,
      ContinuousOn β (Icc (0 : ℝ) T) → ContinuousOn β' (Icc (0 : ℝ) T) →
      (∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt β (β' t) (Icc (0 : ℝ) T) t) →
      PhysicalTestIdentity S (J n) (hJ n) c T γ
        (vectorH1TimeCoefficient g U n β) (vectorH1TimeCoefficient g U n β')

/-- One family is constructed before every physical flow, datum, interval, path and tolerance. -/
def Family (g : SmoothRiemannianMetric I M) : Prop :=
  ∃ U : ℕ → compactlySupportedSmoothTangentSections I M,
    ∃ (J : ∀ n, vectorH1CountableSpan g U n →ₗ[ℝ]
        Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
      (hJ : ∀ n v, HasCompactSupport (J n v : ∀ x, TangentSpace I x))
      (hF : VectorH1ProjectionFamily g U J hJ),
      TimeApproximation g U J hJ ∧ RealizationSupport g U J ∧
      RawZeroPreservation g U J ∧ GeneralProjectedTests g U J hJ ∧
      CanonicalProjectedTests g U J hJ hF.2.2.1

private def evalLinear (x : M) :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ →ₗ[ℝ] TangentSpace I x where
  toFun W := W x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem compactH1_injective (g : SmoothRiemannianMetric I M) :
    Function.Injective (compactVectorToH1 g) :=
  smoothToTensorH1Compl_vectorCoreToTensorH1_injective g
    (compactlySupportedSmoothTangentSections I M).subtype
    compactlySupportedSmoothTangentSections_support Subtype.val_injective

section Realization
variable (g : SmoothRiemannianMetric I M)
  (U : ℕ → compactlySupportedSmoothTangentSections I M)
  (J : ∀ n, vectorH1CountableSpan g U n →ₗ[ℝ]
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (hJ : ∀ n v, HasCompactSupport (J n v : ∀ x, TangentSpace I x))
  (hH : ∀ n (v : vectorH1CountableSpan g U n),
    smoothToTensorH1Compl g 1 0 (vectorCoreToTensorH1 g (J n) (hJ n) v) = v.val)

include hH

/-- Every native finite realization is an actual finite combination of its original generators. -/
theorem realization_sum (n : ℕ) (v : vectorH1CountableSpan g U n) :
    ∃ a : Fin n → ℝ, J n v = ∑ i : Fin n, a i • (U i).val := by
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp v.property
  refine ⟨a, ?_⟩
  have he : (⟨J n v, hJ n v⟩ : compactlySupportedSmoothTangentSections I M) =
      ∑ i : Fin n, a i • U i := by
    apply compactH1_injective g
    have hv : compactVectorToH1 g
        (⟨J n v, hJ n v⟩ : compactlySupportedSmoothTangentSections I M) = v.val := hH n v
    simpa only [map_sum, map_smul] using hv.trans ha.symm
  simpa only [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val he

/-- The raw realization is coherent under the literal inclusion of finite prefix spaces. -/
theorem realization_coherent {m n : ℕ} (hmn : m ≤ n)
    (v : vectorH1CountableSpan g U m) :
    J n (Submodule.inclusion (vectorH1CountableSpan_mono g U hmn) v) = J m v := by
  let w := Submodule.inclusion (vectorH1CountableSpan_mono g U hmn) v
  have he : (⟨J n w, hJ n w⟩ : compactlySupportedSmoothTangentSections I M) =
      ⟨J m v, hJ m v⟩ := by
    apply compactH1_injective g
    exact (hH n w).trans (hH m v).symm
  exact congrArg Subtype.val he

/-- A literal finite union of original generator supports controls every raw coefficient value. -/
theorem realization_support (n : ℕ) :
    IsCompact (generatorSupport U n) ∧
    ∀ v, tsupport (J n v : ∀ x, TangentSpace I x) ⊆ generatorSupport U n := by
  have hK : IsCompact (generatorSupport U n) :=
    isCompact_iUnion fun i : Fin n => (U i).property
  refine ⟨hK, ?_⟩
  intro v
  obtain ⟨a, ha⟩ := realization_sum g U J hJ hH n v
  apply closure_minimal _ hK.isClosed
  intro x hx
  by_contra hnot
  have hz (i : Fin n) : (U i).val x = 0 := by
    by_contra hi
    exact hnot (mem_iUnion.mpr ⟨i, subset_tsupport _ hi⟩)
  have he : J n v x = 0 := by
    change evalLinear x (J n v) = 0
    rw [ha, map_sum]
    simp only [map_smul, evalLinear, LinearMap.coe_mk, AddHom.coe_mk, hz, smul_zero,
      Finset.sum_const_zero]
  exact hx he

/-- Finite combinations and coherence give a path-independent support union,
including prefix zero. -/
theorem realizationSupport : RealizationSupport g U J := by
  refine ⟨realization_sum g U J hJ hH,
    fun _ _ hmn v => realization_coherent g U J hJ hH hmn v,
    realization_support g U J hJ hH, ?_, ?_, ?_⟩
  · intro n β β' t
    exact ⟨(realization_support g U J hJ hH n).2 _,
      (realization_support g U J hJ hH n).2 _⟩
  · simp only [generatorSupport, iUnion_of_empty]
  · intro β t
    obtain ⟨a, ha⟩ := realization_sum g U J hJ hH 0
      (vectorH1TimeCoefficient g U 0 β t)
    simpa only [rawTest, Finset.univ_eq_empty, Finset.sum_empty] using ha
end Realization

section Time
variable (g : SmoothRiemannianMetric I M)
  (U : ℕ → compactlySupportedSmoothTangentSections I M)
  (J : ∀ n, vectorH1CountableSpan g U n →ₗ[ℝ]
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (hJ : ∀ n v, HasCompactSupport (J n v : ∀ x, TangentSpace I x))

/-- Finite-dimensional point evaluation differentiates the actual raw projected
field within the slab. -/
theorem rawTest_regular (a b : ℝ) (β β' : ℝ → TensorH1Compl g 1 0)
    (hβ : ContinuousOn β (Icc a b)) (hβ' : ContinuousOn β' (Icc a b))
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt β (β' t) (Icc a b) t) :
    RawTimeRegularity g U J a b β β' := by
  intro n x
  let L := ((evalLinear x).comp (J n)).toContinuousLinearMap
  have hr := vectorH1TimeProjection_regular g U a b β β' hβ hβ' hd n
  exact ⟨L.continuous.comp_continuousOn hr.2.1,
    L.continuous.comp_continuousOn hr.2.2.2.1,
    fun t ht => L.hasFDerivAt.comp_hasDerivWithinAt t (hr.2.2.2.2 t ht).2⟩

/-- A zero completed target has exactly zero raw projected field. -/
theorem rawTest_at_zero (n : ℕ) (β : ℝ → TensorH1Compl g 1 0) {t : ℝ}
    (ht : β t = 0) : rawTest g U J n β t = 0 := by
  simp only [rawTest, vectorH1TimeCoefficient, ht, map_zero]

/-- Raw projected tests preserve every zero set and zero neighborhood. -/
theorem rawZeroPreservation : RawZeroPreservation g U J := by
  intro β
  exact ⟨fun _ hs n _ ht => rawTest_at_zero g U J n β (hs ht),
    fun _ ht n => ht.mono fun _ hs => rawTest_at_zero g U J n β hs⟩

/-- The exact native292 approximation laws and new raw derivatives hold for the same family. -/
theorem timeApproximation (hF : VectorH1ProjectionFamily g U J hJ) :
    TimeApproximation g U J hJ := by
  refine ⟨?_, ?_, ?_⟩
  · intro K hK
    exact ⟨tendstoUniformlyOn_vectorH1Projection g U hF.1 hK,
      tendstoUniformlyOn_vectorH1Projection_toL2 g U hF.1 hK,
      tendstoUniformlyOn_vectorH1Projection_energy g U hF.1 hK,
      fun _ _ => vectorH1Energy_nonneg g _,
      fun _ hε => eventually_vectorH1Projection_errors_lt g U hF.1 hK hε⟩
  · intro β
    exact ⟨fun _ hs n => vectorH1TimeProjection_eqOn_zero g U J hJ β hs n,
      fun _ ht n => vectorH1TimeProjection_eventually_zero g U J hJ β ht n⟩
  · intro a b hab β β' hβ hβ' hd
    refine ⟨vectorH1TimeProjection_regular g U a b β β' hβ hβ' hd,
      vectorH1TimeProjection_realization g U J hJ hF β,
      vectorH1TimeProjection_realization g U J hJ hF β',
      fun _ hε => eventually_vectorH1TimeProjection_errors_lt g U hF.1 a b β β' hβ hβ' hε,
      vectorH1TimeProjection_error_laws g U hF.1 hab.le β hβ,
      vectorH1TimeProjection_error_laws g U hF.1 hab.le β' hβ',
      rawTest_regular g U J a b β β' hβ hβ' hd, ?_⟩
    intro n
    constructor
    · intro ha
      have h := vectorH1TimeProjection_at_zero g U J hJ β n ha
      exact ⟨h.1, h.2.1, h.2.2, rawTest_at_zero g U J n β ha⟩
    · intro hb
      have h := vectorH1TimeProjection_at_zero g U J hJ β n hb
      exact ⟨h.1, h.2.1, h.2.2, rawTest_at_zero g U J n β hb⟩

/-- Every actual finite solution satisfies the physical identity against the
native projected tests. -/
theorem generalProjectedTests : GeneralProjectedTests g U J hJ := by
  intro D S hS c T hT hreg n γ hγ β β' hβ hβ' hd
  have hr := vectorH1TimeProjection_regular g U 0 T β β' hβ hβ' hd n
  exact hγ.variable_test_identity hS hT hreg
    (vectorH1TimeCoefficient g U n β) (vectorH1TimeCoefficient g U n β')
    hr.2.1 hr.2.2.2.1 (fun t ht => (hr.2.2.2.2 t ht).2)

/-- The actual canonical finite evolution and the same projected tests satisfy
the full physical law. -/
theorem canonicalProjectedTests (hJi : ∀ n, Function.Injective (J n)) :
    CanonicalProjectedTests g U J hJ hJi := by
  intro D S hS c T B hT hreg hscalar n u
  refine ⟨vectorGalerkinPath_isSolution S (J n) (hJ n) hS (hJi n) hT hreg hscalar u,
    vectorGalerkinPath_initial S (J n) (hJ n) hS (hJi n) hT hreg hscalar u,
    fun t => vectorGalerkinEvolution_apply S (J n) (hJ n) hS (hJi n) hT hreg hscalar t u, ?_⟩
  exact generalProjectedTests g U J hJ S hS hT hreg n _
    (vectorGalerkinPath_isSolution S (J n) (hJ n) hS (hJi n) hT hreg hscalar u)
end Time

/-- Fixed reference geometry constructs one native family with literal generator support,
raw temporal derivatives and physical identities for its actual finite evolutions. -/
theorem exists_family (g : SmoothRiemannianMetric I M) : Family g := by
  obtain ⟨U, J, hJ, hF, _⟩ := exists_vectorH1TimeTest_family g
  exact ⟨U, J, hJ, hF, timeApproximation g U J hJ hF,
    realizationSupport g U J hJ hF.2.2.2.1, rawZeroPreservation g U J,
    generalProjectedTests g U J hJ, canonicalProjectedTests g U J hJ hF.2.2.1⟩

end DifferentialGeometry.PDE.RicciFlow.ProjectedVectorTests
