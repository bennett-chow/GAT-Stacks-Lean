/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.VectorGalerkinFixedTest
import RicciFlow.Analysis.Sobolev.VectorH1TimeTestApproximation
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.Sequences

/-!
# Countable compactness of native finite Galerkin pairings

Physical bounds on each fixed test give one subsequence for all countably many
scalar pairings, uniformly on the closed time slab. No field-valued limit is asserted.
-/
noncomputable section
open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.PDE.RicciFlow

private theorem countable_continuous_subsequence {X : Type*} [MetricSpace X] [CompactSpace X]
    (f : ℕ → ℕ → C(X, ℝ)) (B L : ℕ → ℝ)
    (hb : ∀ n j x, |f n j x| ≤ B j)
    (hh : ∀ n j x y, |f n j x - f n j y| ≤ L j * Real.sqrt (dist x y)) :
    ∃ (σ : ℕ → ℕ) (l : ℕ → C(X, ℝ)), StrictMono σ ∧
      (∀ j, TendstoUniformly (fun n x => f (σ n) j x) (l j) atTop) ∧
      (∀ j x, |l j x| ≤ B j) ∧
      ∀ j x y, |l j x - l j y| ≤ L j * Real.sqrt (dist x y) := by
  let : T2Space (UniformOnFun X ℝ {K | IsCompact K}) :=
    UniformOnFun.t2Space_of_covering (eq_univ_iff_forall.mpr fun x =>
      mem_sUnion_of_mem (mem_singleton x) isCompact_singleton)
  have hc (j : ℕ) : IsCompact (closure (Set.range (fun n => f n j))) := by
    have he : Equicontinuous (fun n x => f n j x) := by
      apply Metric.equicontinuous_of_continuity_modulus (fun r => L j * Real.sqrt r)
      · have hc : Continuous (fun r : ℝ => L j * Real.sqrt r) :=
          continuous_const.mul Real.continuous_sqrt
        simpa only [Real.sqrt_zero, mul_zero] using hc.tendsto (0 : ℝ)
      · intro x y n
        simpa only [Real.dist_eq] using hh n j x y
    apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (F := fun q : C(X, ℝ) => (q : X → ℝ)) (𝔖 := {K | IsCompact K})
      (fun _ h => h) ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
    · intro K _
      have he' := he.comp (fun q : Set.range (fun n => f n j) => q.property.choose)
      convert he'.equicontinuousOn K using 1
      funext q x
      exact (congrArg (fun v : C(X, ℝ) => v x) q.property.choose_spec).symm
    · intro K _ x _
      refine ⟨Icc (-B j) (B j), isCompact_Icc, ?_⟩
      rintro q ⟨n, rfl⟩
      exact abs_le.mp (hb n j x)
  let Q := fun j => closure (Set.range (fun n => f n j))
  let : ∀ j, CompactSpace (Q j) := fun j => isCompact_iff_compactSpace.mp (hc j)
  let q : ℕ → ∀ j, Q j := fun n j => ⟨f n j, subset_closure ⟨n, rfl⟩⟩
  obtain ⟨a, σ, hσ, ha⟩ := CompactSpace.tendsto_subseq q
  let l : ℕ → C(X, ℝ) := fun j => (a j).val
  have ht (j : ℕ) : Tendsto (fun n => f (σ n) j) atTop (𝓝 (l j)) :=
    (continuous_subtype_val.tendsto (a j)).comp ((continuous_apply j).tendsto a |>.comp ha)
  have hu (j : ℕ) : TendstoUniformly (fun n x => f (σ n) j x) (l j) atTop :=
    ContinuousMap.tendsto_iff_tendstoUniformly.mp (ht j)
  refine ⟨σ, l, hσ, hu, ?_, ?_⟩
  · intro j x
    exact le_of_tendsto ((hu j).tendsto_at x).abs (Eventually.of_forall fun n => hb (σ n) j x)
  · intro j x y
    exact le_of_tendsto (((hu j).tendsto_at x).sub ((hu j).tendsto_at y)).abs
      (Eventually.of_forall fun n => hh (σ n) j x y)

open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

-- Literal physical integrands; no new metric, gradient, energy or pairing is assumed.
/-- The actual pointwise metric pairing of smooth tangent fields. -/
def vectorFieldMassDensity (g : SmoothRiemannianMetric I M)
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) : ℝ :=
  g.inner x (X x) (Y x)
/-- The actual pointwise covariant-gradient pairing in the physical Hom metric. -/
def vectorFieldDirichletDensity (g : SmoothRiemannianMetric I M)
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) : ℝ :=
  (MetricFiberData.hom (tangentMetricData g x).metric
    (tangentMetricData g x).metric).inner
    ((LeviCivita g).toFun X x).toLinearMap ((LeviCivita g).toFun Y x).toLinearMap

/-- The actual metric-volume mass pairing of two smooth tangent fields. -/
def vectorFieldMassPairing (g : SmoothRiemannianMetric I M)
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) : ℝ :=
  ∫ x, vectorFieldMassDensity g X Y x ∂riemannianVolumeMeasure I M g

/-- The physical Ricci-minus-Dirichlet pairing in the reversed finite equation. -/
def vectorFieldMassDerivative (g : SmoothRiemannianMetric I M)
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) : ℝ :=
  (∫ x, ricciTensor g x (X x) (Y x) ∂riemannianVolumeMeasure I M g) -
    ∫ x, vectorFieldDirichletDensity g X Y x ∂riemannianVolumeMeasure I M g

private def scalarTestCore (W : compactlySupportedSmoothTangentSections I M) :
    ℝ →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  LinearMap.toSpanSingleton ℝ _ W.val

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem scalarTestCore_support (W : compactlySupportedSmoothTangentSections I M)
    (a : ℝ) : HasCompactSupport (scalarTestCore W a : ∀ x, TangentSpace I x) :=
  compactlySupportedSmoothTangentSections_support (a • W)

private theorem fixed_field_bounds {S : SolutionOn (I := I) (M := M) D}
    (hS : IsSolutionOn S) {c T : ℝ}
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (W : compactlySupportedSmoothTangentSections I M) :
    ∃ A C : ℝ, (0 ≤ A ∧ 0 ≤ C) ∧ ∀ t ∈ Icc (0 : ℝ) T,
      Integrable (vectorFieldMassDensity (S.family.metric (c - t)) W.val W.val)
        (riemannianVolumeMeasure I M (S.family.metric (c - t))) ∧
      Integrable (vectorFieldDirichletDensity (S.family.metric (c - t)) W.val W.val)
        (riemannianVolumeMeasure I M (S.family.metric (c - t))) ∧
      vectorFieldMassPairing (S.family.metric (c - t)) W.val W.val ≤ A ∧
      (∫ x, vectorFieldDirichletDensity (S.family.metric (c - t)) W.val W.val x
        ∂riemannianVolumeMeasure I M (S.family.metric (c - t))) ≤ C := by
  let J := scalarTestCore W
  let hJ := scalarTestCore_support W
  have h1 : J 1 = W.val := by simp [J, scalarTestCore]
  have hm : ContinuousOn (fun t => vectorGalerkinMass (S.family.metric (c - t)) J hJ 1 1)
      (Icc (0 : ℝ) T) :=
    (((vectorGalerkinMass_continuousOn hS.smoothMetric (K := D.regular) Subset.rfl J hJ).comp
      (continuous_const.sub continuous_id).continuousOn hreg).clm_apply
        continuousOn_const).clm_apply continuousOn_const
  have hh : ContinuousOn (fun t => vectorDirichletForm (S.family.metric (c - t)) J hJ 1 1)
      (Icc (0 : ℝ) T) :=
    (((vectorDirichletForm_continuousOn hS.smoothMetric (K := D.regular) Subset.rfl J hJ).comp
      (continuous_const.sub continuous_id).continuousOn hreg).clm_apply
        continuousOn_const).clm_apply continuousOn_const
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hm
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  refine ⟨max A 0, max C 0, ⟨le_max_right _ _, le_max_right _ _⟩, ?_⟩
  intro t ht
  have hi := integrable_vectorCore_mass (S.family.metric (c - t)) J hJ 1 1
  have hj := integrable_vectorCore_covariant (S.family.metric (c - t)) J hJ 1 1
  refine ⟨?_, ?_, ?_, ?_⟩
  · change Integrable (fun x => (S.family.metric (c - t)).inner x (W.val x) (W.val x)) _
    simpa only [h1] using hi
  · change Integrable (fun x => (MetricFiberData.hom
      (tangentMetricData (S.family.metric (c - t)) x).metric
      (tangentMetricData (S.family.metric (c - t)) x).metric).inner
      ((LeviCivita (S.family.metric (c - t))).toFun W.val x).toLinearMap
      ((LeviCivita (S.family.metric (c - t))).toFun W.val x).toLinearMap) _
    simpa only [h1] using hj
  · have h := (le_abs_self _).trans ((hA t ht).trans (le_max_left A 0))
    simpa only [Real.norm_eq_abs, vectorGalerkinMass_apply, h1,
      vectorFieldMassPairing, vectorFieldMassDensity] using h
  · have h := (le_abs_self _).trans ((hC t ht).trans (le_max_left C 0))
    simpa only [Real.norm_eq_abs, vectorDirichletForm_apply, h1,
      vectorFieldDirichletDensity] using h

omit [I.Boundaryless] in
private theorem physical_pair_continuousOn {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn S)
    {c T : ℝ} (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x))
    (W : compactlySupportedSmoothTangentSections I M)
    {γ : ℝ → V} (hγ : ContinuousOn γ (Icc (0 : ℝ) T)) :
    ContinuousOn (fun t => vectorFieldMassPairing (S.family.metric (c - t)) (J (γ t)) W.val)
      (Icc (0 : ℝ) T) := by
  let Q := J.coprod (scalarTestCore W)
  have hQ : ∀ v, HasCompactSupport (Q v : ∀ x, TangentSpace I x) := fun v =>
    compactlySupportedSmoothTangentSections_support
      ((⟨J v.1, hJ v.1⟩ : compactlySupportedSmoothTangentSections I M) + v.2 • W)
  have h : ContinuousOn (fun t => vectorGalerkinMass (S.family.metric (c - t)) Q hQ
      (γ t, (0 : ℝ)) ((0 : V), (1 : ℝ))) (Icc (0 : ℝ) T) :=
    (((vectorGalerkinMass_continuousOn hS.smoothMetric
    (K := D.regular) Subset.rfl Q hQ).comp
    (continuous_const.sub continuous_id).continuousOn hreg).clm_apply
      (hγ.prodMk (continuousOn_const (c := (0 : ℝ))))).clm_apply
        (continuousOn_const (c := ((0 : V), (1 : ℝ))))
  simpa only [vectorGalerkinMass_apply, Q, LinearMap.coprod_apply, scalarTestCore,
    LinearMap.toSpanSingleton_apply, zero_smul, add_zero, map_zero, one_smul, zero_add,
    vectorFieldMassPairing, vectorFieldMassDensity] using h

/-- A nested sequence of actual finite solutions has one subsequence for every fixed
compact test. Test constants are constructed before the paths and their energy bounds. -/
theorem exists_vectorGalerkin_pairing_compactness :
  ∀ (S : SolutionOn (I := I) (M := M) D), IsSolutionOn S →
  ∀ (c T K : ℝ), 0 < T → 0 ≤ K →
    (∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular) →
    (∀ t ∈ Icc (0 : ℝ) T, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric (c - t)) x v v| ≤
        K * (S.family.metric (c - t)).inner x v v) →
  ∀ (V : ℕ → Type*) [∀ n, NormedAddCommGroup (V n)]
    [∀ n, InnerProductSpace ℝ (V n)] [∀ n, FiniteDimensional ℝ (V n)]
    (J : ∀ n, V n →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ n v, HasCompactSupport (J n v : ∀ x, TangentSpace I x))
    (W : ℕ → compactlySupportedSmoothTangentSections I M),
    Monotone (fun n => LinearMap.range (J n)) →
    (∀ j, ∃ z : V (j + 1), J (j + 1) z = (W j).val) →
    let g := fun t => S.family.metric (c - t)
    ∃ A C : ℕ → ℝ,
      (∀ j, 0 ≤ A j ∧ 0 ≤ C j) ∧
      (∀ j t, t ∈ Icc (0 : ℝ) T →
        Integrable (vectorFieldMassDensity (g t) (W j).val (W j).val)
          (riemannianVolumeMeasure I M (g t)) ∧
        Integrable (vectorFieldDirichletDensity (g t) (W j).val (W j).val)
          (riemannianVolumeMeasure I M (g t)) ∧
        vectorFieldMassPairing (g t) (W j).val (W j).val ≤ A j ∧
        (∫ x, vectorFieldDirichletDensity (g t) (W j).val (W j).val x
          ∂riemannianVolumeMeasure I M (g t)) ≤ C j) ∧
      ∀ (γ : ∀ n, ℝ → V n),
        (∀ n, IsReversedVectorGalerkinOn S (J n) (hJ n) c T (γ n)) →
      ∀ M0 E1 : ℝ, 0 ≤ M0 → 0 ≤ E1 →
        (∀ n t, t ∈ Icc (0 : ℝ) T →
          vectorGalerkinMass (g t) (J n) (hJ n) (γ n t) (γ n t) ≤ M0) →
        (∀ n, IntervalIntegrable (fun t =>
          vectorDirichletForm (g t) (J n) (hJ n) (γ n t) (γ n t)) volume 0 T) →
        (∀ n, (∫ t in (0 : ℝ)..T,
          vectorDirichletForm (g t) (J n) (hJ n) (γ n t) (γ n t)) ≤ E1) →
        let m := fun n j t => vectorFieldMassPairing (g t) (J n (γ n t)) (W j).val
        let d := fun n j t => vectorFieldMassDerivative (g t) (J n (γ n t)) (W j).val
        let L := fun j => 2 * K ^ 2 * A j * T * M0 + 2 * C j * E1
        (∀ n j, ContinuousOn (m n j) (Icc (0 : ℝ) T)) ∧
        (∀ j n, j < n →
          ContinuousOn (d n j) (Icc (0 : ℝ) T) ∧
          (∀ t ∈ Ico (0 : ℝ) T, HasDerivWithinAt (m n j) (d n j t) (Ici (0 : ℝ)) t) ∧
          IntervalIntegrable (fun t => |d n j t| ^ 2) volume 0 T ∧
          (∫ t in (0 : ℝ)..T, |d n j t| ^ 2) ≤ L j ∧
          (∀ t ∈ Icc (0 : ℝ) T, |m n j t| ≤ Real.sqrt (A j) * Real.sqrt M0) ∧
          ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
            IntervalIntegrable (d n j) volume s t ∧
            (m n j t - m n j s = ∫ τ in s..t, d n j τ) ∧
            |m n j t - m n j s| ≤ Real.sqrt (L j) * Real.sqrt |t - s|) ∧
        ∃ (σ : ℕ → ℕ) (ℓ : ℕ → C(Icc (0 : ℝ) T, ℝ)),
          StrictMono σ ∧
          (∀ j, TendstoUniformly
            (fun k (t : Icc (0 : ℝ) T) => m (σ k) j t.val) (ℓ j) atTop) ∧
          (∀ j t, |ℓ j t| ≤ Real.sqrt (A j) * Real.sqrt M0) ∧
          ∀ j (s t : Icc (0 : ℝ) T),
            |ℓ j t - ℓ j s| ≤ Real.sqrt (L j) * Real.sqrt |t.val - s.val| := by
  intro S hS c T K hT hK hreg hRic V _ _ _ J hJ W hnest hW
  dsimp only
  choose A C hAC htest using fun j => fixed_field_bounds hS hreg (W j)
  refine ⟨A, C, hAC, htest, ?_⟩
  intro γ hγ M0 E1 hM0 hE1 hmass henergy henergy_bound
  let g := fun t => S.family.metric (c - t)
  let m := fun n j t => vectorFieldMassPairing (g t) (J n (γ n t)) (W j).val
  let d := fun n j t => vectorFieldMassDerivative (g t) (J n (γ n t)) (W j).val
  let L := fun j => 2 * K ^ 2 * A j * T * M0 + 2 * C j * E1
  have hmc (n j : ℕ) : ContinuousOn (m n j) (Icc (0 : ℝ) T) :=
    physical_pair_continuousOn hS hreg (J n) (hJ n) (W j) (hγ n).1
  have htail (j n : ℕ) (hjn : j < n) :
      ContinuousOn (d n j) (Icc (0 : ℝ) T) ∧
      (∀ t ∈ Ico (0 : ℝ) T, HasDerivWithinAt (m n j) (d n j t) (Ici (0 : ℝ)) t) ∧
      IntervalIntegrable (fun t => |d n j t| ^ 2) volume 0 T ∧
      (∫ t in (0 : ℝ)..T, |d n j t| ^ 2) ≤ L j ∧
      (∀ t ∈ Icc (0 : ℝ) T, |m n j t| ≤ Real.sqrt (A j) * Real.sqrt M0) ∧
      ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
        IntervalIntegrable (d n j) volume s t ∧
        (m n j t - m n j s = ∫ τ in s..t, d n j τ) ∧
        |m n j t - m n j s| ≤ Real.sqrt (L j) * Real.sqrt |t - s| := by
    obtain ⟨z, hz⟩ : ∃ z : V n, J n z = (W j).val :=
      hnest (Nat.succ_le_of_lt hjn) (hW j)
    have htm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
        vectorGalerkinMass (g t) (J n) (hJ n) z z ≤ A j := by
      simpa only [vectorGalerkinMass_apply, hz, vectorFieldMassPairing,
        vectorFieldMassDensity] using (htest j t ht).2.2.1
    have hth (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
        vectorDirichletForm (g t) (J n) (hJ n) z z ≤ C j := by
      simpa only [vectorDirichletForm_apply, hz, vectorFieldDirichletDensity]
        using (htest j t ht).2.2.2
    obtain ⟨_, _, hd, hder, _, _, hsq, hb, hm, hftc⟩ :=
      (hγ n).fixed_test_time_bounds hS hT hreg z hK (hAC j).1 (hAC j).2
        hM0 hE1 hRic (hmass n) (henergy n) (henergy_bound n) htm hth
    simpa only [m, d, L, g, vectorGalerkinMass_apply, vectorGalerkinDualDerivative_apply,
      vectorDirichletForm_apply, hz, vectorFieldMassPairing, vectorFieldMassDensity,
      vectorFieldMassDerivative, vectorFieldDirichletDensity] using
      And.intro hd (And.intro hder (And.intro hsq (And.intro hb (And.intro hm hftc))))
  refine ⟨hmc, htail, ?_⟩
  let f (n j : ℕ) : C(Icc (0 : ℝ) T, ℝ) :=
    if j < n then ⟨fun t => m n j t.val, (hmc n j).domRestrict⟩ else 0
  have hb (n j : ℕ) (t : Icc (0 : ℝ) T) : |f n j t| ≤ Real.sqrt (A j) * Real.sqrt M0 := by
    by_cases hjn : j < n
    · simp only [f, ite_eq_left hjn]
      exact (htail j n hjn).2.2.2.2.1 t.val t.property
    · simp only [f, ite_eq_right hjn, ContinuousMap.zero_apply, abs_zero]
      positivity
  have hh (n j : ℕ) (s t : Icc (0 : ℝ) T) :
      |f n j s - f n j t| ≤ Real.sqrt (L j) * Real.sqrt (dist s t) := by
    by_cases hjn : j < n
    · simp only [f, ite_eq_left hjn]
      change |m n j s.val - m n j t.val| ≤ _
      simpa only [Subtype.dist_eq, Real.dist_eq] using
        ((htail j n hjn).2.2.2.2.2 t.val t.property s.val s.property).2.2
    · simp only [f, ite_eq_right hjn, ContinuousMap.zero_apply, sub_self, abs_zero]
      positivity
  obtain ⟨σ, l, hσ, hu, hlb, hlh⟩ := countable_continuous_subsequence f
    (fun j => Real.sqrt (A j) * Real.sqrt M0) (fun j => Real.sqrt (L j)) hb hh
  refine ⟨σ, l, hσ, ?_, hlb, ?_⟩
  · intro j
    have he : (fun k (t : Icc (0 : ℝ) T) => f (σ k) j t) =ᶠ[atTop]
        (fun k (t : Icc (0 : ℝ) T) => m (σ k) j t.val) := by
      filter_upwards [hσ.tendsto_atTop.eventually (eventually_gt_atTop j)] with k hk
      funext t
      simp only [f, ite_eq_left hk]
      rfl
    exact (tendstoUniformly_congr he).mp (hu j)
  · intro j s t
    simpa only [Subtype.dist_eq, Real.dist_eq] using hlh j t s

private theorem vectorH1_family_field_ranges (g : SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M)
    (J : ∀ n, vectorH1CountableSpan g U n →ₗ[ℝ]
      Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ n v, HasCompactSupport (J n v : ∀ x, TangentSpace I x))
    (hF : VectorH1ProjectionFamily g U J hJ) :
    Monotone (fun n => LinearMap.range (J n)) ∧
    ∀ j n, j < n → ∃ z : vectorH1CountableSpan g U n, J n z = (U j).val := by
  have hinj : Function.Injective (compactVectorToH1 g) :=
    smoothToTensorH1Compl_vectorCoreToTensorH1_injective g
      (compactlySupportedSmoothTangentSections I M).subtype
      compactlySupportedSmoothTangentSections_support Subtype.val_injective
  have hH (n : ℕ) (v : vectorH1CountableSpan g U n) :
      compactVectorToH1 g ⟨J n v, hJ n v⟩ = v.val := hF.2.2.2.1 n v
  constructor
  · intro k n hkn W hW
    obtain ⟨v, rfl⟩ := hW
    let w := Submodule.inclusion (vectorH1CountableSpan_mono g U hkn) v
    refine ⟨w, ?_⟩
    exact congrArg Subtype.val (hinj ((hH n w).trans (hH k v).symm))
  · intro j n hjn
    let z : vectorH1CountableSpan g U n :=
      ⟨compactVectorToH1 g (U j), Submodule.subset_span ⟨⟨j, hjn⟩, rfl⟩⟩
    exact ⟨z, congrArg Subtype.val (hinj (hH n z))⟩

private theorem canonical_physical_bounds {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x))
    (hJi : Function.Injective J) {c T B : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hscalar : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      -B ≤ metricScalarAt (S.family.metric (c - t)) x)
    (u : TensorL2 1 0 (S.family.metric c)) {R : ℝ} (hR : 0 ≤ R) (hu : ‖u‖ ≤ R) :
    let γ := vectorGalerkinPath S J hJ hS hJi hT hreg hscalar u
    let E0 := Real.exp (max B 0 * T)
    let E1 := (1 + max B 0 * T * E0) / 2
    (∀ t ∈ Icc (0 : ℝ) T,
      vectorGalerkinMass (S.family.metric (c - t)) J hJ (γ t) (γ t) ≤ E0 * R ^ 2) ∧
    IntervalIntegrable (fun t =>
      vectorDirichletForm (S.family.metric (c - t)) J hJ (γ t) (γ t)) volume 0 T ∧
    (∫ t in (0 : ℝ)..T,
      vectorDirichletForm (S.family.metric (c - t)) J hJ (γ t) (γ t)) ≤ E1 * R ^ 2 := by
  let γ := vectorGalerkinPath S J hJ hS hJi hT hreg hscalar u
  let E0 := Real.exp (max B 0 * T)
  let E1 := (1 + max B 0 * T * E0) / 2
  have hE0 : 0 ≤ E0 := (Real.exp_pos _).le
  have hB : 0 ≤ max B 0 := le_max_right _ _
  have hE1 : 0 ≤ E1 := by dsimp only [E1]; positivity
  have hnsq : ‖u‖ ^ 2 ≤ R ^ 2 := (sq_le_sq₀ (norm_nonneg _) hR).mpr hu
  have hn := (exists_reversed_vectorGalerkin_from_completed_initial_norm
    S hS J hJ hJi hT hreg hscalar u).choose_spec.2.2.2
  refine ⟨?_, hn.2.1, ?_⟩
  · intro t ht
    have he : Real.exp (B * t) ≤ E0 := Real.exp_le_exp.mpr
      ((mul_le_mul_of_nonneg_right (le_max_left B 0) ht.1).trans
        (mul_le_mul_of_nonneg_left ht.2 hB))
    have he' : ‖u‖ ^ 2 * Real.exp (B * t) ≤ E0 * ‖u‖ ^ 2 := by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left he (sq_nonneg ‖u‖)
    exact (hn.1 t ht).trans (he'.trans (mul_le_mul_of_nonneg_left hnsq hE0))
  · have hb := hn.2.2 T ⟨hT.le, le_rfl⟩
    change 2 * (∫ t in (0 : ℝ)..T,
      vectorDirichletForm (S.family.metric (c - t)) J hJ (γ t) (γ t)) ≤
        ‖u‖ ^ 2 * (1 + max B 0 * T * E0) at hb
    have hb' : (∫ t in (0 : ℝ)..T,
        vectorDirichletForm (S.family.metric (c - t)) J hJ (γ t) (γ t)) ≤ E1 * ‖u‖ ^ 2 := by
      dsimp only [E1]
      nlinarith
    exact hb'.trans (mul_le_mul_of_nonneg_left hnsq hE1)

private theorem canonical_h1_initial_pairing
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T B : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hscalar : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      -B ≤ metricScalarAt (S.family.metric (c - t)) x)
    (U : ℕ → compactlySupportedSmoothTangentSections I M)
    (J : ∀ n, vectorH1CountableSpan (S.family.metric c) U n →ₗ[ℝ]
      Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ n v, HasCompactSupport (J n v : ∀ x, TangentSpace I x))
    (hF : VectorH1ProjectionFamily (S.family.metric c) U J hJ)
    (hJi : ∀ n, Function.Injective (J n)) (n j : ℕ)
    (z : vectorH1CountableSpan (S.family.metric c) U n) (hz : J n z = (U j).val)
    (u : TensorL2 1 0 (S.family.metric c)) :
    vectorFieldMassPairing (S.family.metric (c - 0))
      (J n (vectorGalerkinPath S (J n) (hJ n) hS (hJi n) hT hreg hscalar u 0)) (U j).val =
      ⟪u, compactVectorToL2 (S.family.metric c) (U j)⟫_ℝ := by
  let g0 := S.family.metric c
  have hH : compactVectorToH1 g0 ⟨J n z, hJ n z⟩ = z.val := hF.2.2.2.1 n z
  have he : vectorCoreToL2 g0 (J n) (hJ n) z = compactVectorToL2 g0 (U j) := by
    calc
      _ = TensorH1ComplToTensorL2 g0 1 0 z.val := (hF.2.2.2.2.1 n z).symm
      _ = TensorH1ComplToTensorL2 g0 1 0
          (compactVectorToH1 g0 ⟨J n z, hJ n z⟩) := congrArg _ hH.symm
      _ = compactVectorToL2 g0 ⟨J n z, hJ n z⟩ :=
        TensorH1ComplToTensorL2_compactVectorToH1 g0 _
      _ = compactVectorToL2 g0 (U j) := congrArg _ (Subtype.ext hz)
  have hn := vectorL2ProjectionCoeff_normal g0 (J n) (hJ n) (hJi n) u z
  simpa only [sub_zero, vectorGalerkinPath_initial, vectorFieldMassPairing,
    vectorFieldMassDensity, vectorGalerkinMass_apply, hz, he] using hn

private def canonicalPairingProperties
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T B : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hscalar : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      -B ≤ metricScalarAt (S.family.metric (c - t)) x)
    (U : ℕ → compactlySupportedSmoothTangentSections I M)
    (J : ∀ n, vectorH1CountableSpan (S.family.metric c) U n →ₗ[ℝ]
      Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ n v, HasCompactSupport (J n v : ∀ x, TangentSpace I x))
    (hJi : ∀ n, Function.Injective (J n)) (K : ℝ) : Prop :=
  let g0 := S.family.metric c
  let g := fun t => S.family.metric (c - t)
  let E0 := Real.exp (max B 0 * T)
  let E1 := (1 + max B 0 * T * E0) / 2
      ∃ A C : ℕ → ℝ,
        (∀ j, 0 ≤ A j ∧ 0 ≤ C j) ∧
        (∀ j t, t ∈ Icc (0 : ℝ) T →
          vectorFieldMassPairing (g t) (U j).val (U j).val ≤ A j ∧
          (∫ x, vectorFieldDirichletDensity (g t) (U j).val (U j).val x
            ∂riemannianVolumeMeasure I M (g t)) ≤ C j) ∧
        ∀ (R : ℝ), 0 ≤ R →
        ∀ u : ℕ → TensorL2 1 0 g0, (∀ n, ‖u n‖ ≤ R) →
          let γ := fun n => vectorGalerkinPath S (J n) (hJ n) hS (hJi n) hT hreg hscalar (u n)
          let m := fun n j t => vectorFieldMassPairing (g t) (J n (γ n t)) (U j).val
          let L := fun j => 2 * K ^ 2 * A j * T * E0 + 2 * C j * E1
          (∀ n, IsReversedVectorGalerkinOn S (J n) (hJ n) c T (γ n) ∧
            γ n 0 = vectorL2ProjectionCoeff g0 (J n) (hJ n) (hJi n) (u n)) ∧
          (∀ n t, t ∈ Icc (0 : ℝ) T →
            vectorGalerkinMass (g t) (J n) (hJ n) (γ n t) (γ n t) ≤ E0 * R ^ 2) ∧
          (∀ n, IntervalIntegrable (fun t =>
            vectorDirichletForm (g t) (J n) (hJ n) (γ n t) (γ n t)) volume 0 T ∧
            (∫ t in (0 : ℝ)..T,
              vectorDirichletForm (g t) (J n) (hJ n) (γ n t) (γ n t)) ≤ E1 * R ^ 2) ∧
          (∀ j n, j < n → m n j 0 = ⟪u n, compactVectorToL2 g0 (U j)⟫_ℝ) ∧
          ∃ (σ : ℕ → ℕ) (ℓ : ℕ → C(Icc (0 : ℝ) T, ℝ)),
            StrictMono σ ∧
            (∀ j, TendstoUniformly
              (fun k (t : Icc (0 : ℝ) T) => m (σ k) j t.val) (ℓ j) atTop) ∧
            (∀ j t, |ℓ j t| ≤ Real.sqrt (A j) * Real.sqrt E0 * R) ∧
            ∀ j (s t : Icc (0 : ℝ) T),
              |ℓ j t - ℓ j s| ≤ Real.sqrt (L j) * R * Real.sqrt |t.val - s.val|

private theorem canonicalPairingProperties_of_family
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T B : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hscalar : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      -B ≤ metricScalarAt (S.family.metric (c - t)) x)
    (U : ℕ → compactlySupportedSmoothTangentSections I M)
    (J : ∀ n, vectorH1CountableSpan (S.family.metric c) U n →ₗ[ℝ]
      Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ n v, HasCompactSupport (J n v : ∀ x, TangentSpace I x))
    (hJi : ∀ n, Function.Injective (J n)) {K : ℝ}
    (hK : 0 ≤ K)
    (hRic : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric (c - t)) x v v| ≤
        K * (S.family.metric (c - t)).inner x v v)
    (hF : VectorH1ProjectionFamily (S.family.metric c) U J hJ)
    (hnest : Monotone (fun n => LinearMap.range (J n)))
    (hgens : ∀ j n, j < n → ∃ z : vectorH1CountableSpan (S.family.metric c) U n,
      J n z = (U j).val) :
    canonicalPairingProperties S hS hT hreg hscalar U J hJ hJi K := by
  unfold canonicalPairingProperties
  let g0 := S.family.metric c
  let g := fun t => S.family.metric (c - t)
  let E0 := Real.exp (max B 0 * T)
  let E1 := (1 + max B 0 * T * E0) / 2
  have hE0 : 0 ≤ E0 := (Real.exp_pos _).le
  have hB : 0 ≤ max B 0 := le_max_right _ _
  have hE1 : 0 ≤ E1 := by dsimp only [E1]; positivity
  obtain ⟨A, C, hAC, htest, hfamily⟩ := exists_vectorGalerkin_pairing_compactness
    S hS c T K hT hK hreg hRic (fun n => vectorH1CountableSpan g0 U n) J hJ U
    hnest (fun j => hgens j (j + 1) (Nat.lt_succ_self j))
  refine ⟨A, C, hAC,
    (fun j t ht => ⟨(htest j t ht).2.2.1, (htest j t ht).2.2.2⟩), ?_⟩
  intro R hR u hu
  let γ := fun n => vectorGalerkinPath S (J n) (hJ n) hS (hJi n) hT hreg hscalar (u n)
  let m := fun n j t => vectorFieldMassPairing (g t) (J n (γ n t)) (U j).val
  let L := fun j => 2 * K ^ 2 * A j * T * E0 + 2 * C j * E1
  have hsol (n : ℕ) : IsReversedVectorGalerkinOn S (J n) (hJ n) c T (γ n) :=
    vectorGalerkinPath_isSolution S (J n) (hJ n) hS (hJi n) hT hreg hscalar (u n)
  have hphysical (n : ℕ) := canonical_physical_bounds
    S hS (J n) (hJ n) (hJi n) hT hreg hscalar (u n) hR (hu n)
  have hmass (n : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      vectorGalerkinMass (g t) (J n) (hJ n) (γ n t) (γ n t) ≤ E0 * R ^ 2 :=
    (hphysical n).1 t ht
  have henergy (n : ℕ) :
      IntervalIntegrable (fun t => vectorDirichletForm (g t) (J n) (hJ n)
        (γ n t) (γ n t)) volume 0 T ∧
      (∫ t in (0 : ℝ)..T, vectorDirichletForm (g t) (J n) (hJ n)
        (γ n t) (γ n t)) ≤ E1 * R ^ 2 := (hphysical n).2
  have hinit (j n : ℕ) (hjn : j < n) :
      m n j 0 = ⟪u n, compactVectorToL2 g0 (U j)⟫_ℝ := by
    obtain ⟨z, hz⟩ := hgens j n hjn
    exact canonical_h1_initial_pairing S hS hT hreg hscalar U J hJ hF hJi n j z hz (u n)
  obtain ⟨_, _, σ, l, hσ, hconv, hbound, hholder⟩ := hfamily γ hsol (E0 * R ^ 2)
    (E1 * R ^ 2) (mul_nonneg hE0 (sq_nonneg R)) (mul_nonneg hE1 (sq_nonneg R))
    hmass (fun n => (henergy n).1) (fun n => (henergy n).2)
  refine ⟨(fun n => ⟨hsol n, vectorGalerkinPath_initial
    S (J n) (hJ n) hS (hJi n) hT hreg hscalar (u n)⟩), hmass, henergy, hinit,
    σ, l, hσ, hconv, ?_, ?_⟩
  · intro j t
    simpa only [Real.sqrt_mul hE0, Real.sqrt_sq hR, mul_assoc] using hbound j t
  · intro j s t
    have hLj : 0 ≤ L j := by
      dsimp only [L]
      exact add_nonneg (mul_nonneg (mul_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg K)) (hAC j).1) hT.le) hE0)
        (mul_nonneg (mul_nonneg (by norm_num) (hAC j).2) hE1)
    have hscale : 2 * K ^ 2 * A j * T * (E0 * R ^ 2) + 2 * C j * (E1 * R ^ 2) =
        L j * R ^ 2 := by dsimp only [L]; ring
    have hh := hholder j s t
    dsimp only at hh
    rw [hscale, Real.sqrt_mul hLj, Real.sqrt_sq hR] at hh
    exact hh

/-- Geometry supplies the actual H¹ trials before the completed initial data.
Their canonical finite evolutions have a common subsequence of all fixed-test pairings. -/
theorem exists_canonical_vectorGalerkin_pairing_compactness :
  ∀ (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (c T B K : ℝ) (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hscalar : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      -B ≤ metricScalarAt (S.family.metric (c - t)) x),
    0 ≤ K →
    (∀ t ∈ Icc (0 : ℝ) T, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric (c - t)) x v v| ≤
        K * (S.family.metric (c - t)).inner x v v) →
    let g0 := S.family.metric c
    let g := fun t => S.family.metric (c - t)
    let E0 := Real.exp (max B 0 * T)
    let E1 := (1 + max B 0 * T * E0) / 2
    ∃ (U : ℕ → compactlySupportedSmoothTangentSections I M)
      (J : ∀ n, vectorH1CountableSpan g0 U n →ₗ[ℝ]
        Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
      (hJ : ∀ n v, HasCompactSupport (J n v : ∀ x, TangentSpace I x))
      (hJi : ∀ n, Function.Injective (J n)),
      VectorH1ProjectionFamily g0 U J hJ ∧ VectorH1CompactUniform g0 U ∧
      (∀ j n, j < n → ∃ z : vectorH1CountableSpan g0 U n, J n z = (U j).val) ∧
      ∃ A C : ℕ → ℝ,
        (∀ j, 0 ≤ A j ∧ 0 ≤ C j) ∧
        (∀ j t, t ∈ Icc (0 : ℝ) T →
          vectorFieldMassPairing (g t) (U j).val (U j).val ≤ A j ∧
          (∫ x, vectorFieldDirichletDensity (g t) (U j).val (U j).val x
            ∂riemannianVolumeMeasure I M (g t)) ≤ C j) ∧
        ∀ (R : ℝ), 0 ≤ R →
        ∀ u : ℕ → TensorL2 1 0 g0, (∀ n, ‖u n‖ ≤ R) →
          let γ := fun n => vectorGalerkinPath S (J n) (hJ n) hS (hJi n) hT hreg hscalar (u n)
          let m := fun n j t => vectorFieldMassPairing (g t) (J n (γ n t)) (U j).val
          let L := fun j => 2 * K ^ 2 * A j * T * E0 + 2 * C j * E1
          (∀ n, IsReversedVectorGalerkinOn S (J n) (hJ n) c T (γ n) ∧
            γ n 0 = vectorL2ProjectionCoeff g0 (J n) (hJ n) (hJi n) (u n)) ∧
          (∀ n t, t ∈ Icc (0 : ℝ) T →
            vectorGalerkinMass (g t) (J n) (hJ n) (γ n t) (γ n t) ≤ E0 * R ^ 2) ∧
          (∀ n, IntervalIntegrable (fun t =>
            vectorDirichletForm (g t) (J n) (hJ n) (γ n t) (γ n t)) volume 0 T ∧
            (∫ t in (0 : ℝ)..T,
              vectorDirichletForm (g t) (J n) (hJ n) (γ n t) (γ n t)) ≤ E1 * R ^ 2) ∧
          (∀ j n, j < n → m n j 0 = ⟪u n, compactVectorToL2 g0 (U j)⟫_ℝ) ∧
          ∃ (σ : ℕ → ℕ) (ℓ : ℕ → C(Icc (0 : ℝ) T, ℝ)),
            StrictMono σ ∧
            (∀ j, TendstoUniformly
              (fun k (t : Icc (0 : ℝ) T) => m (σ k) j t.val) (ℓ j) atTop) ∧
            (∀ j t, |ℓ j t| ≤ Real.sqrt (A j) * Real.sqrt E0 * R) ∧
            ∀ j (s t : Icc (0 : ℝ) T),
              |ℓ j t - ℓ j s| ≤ Real.sqrt (L j) * R * Real.sqrt |t.val - s.val| := by
  intro S hS c T B K hT hreg hscalar hK hRic
  obtain ⟨U, J, hJ, hF, hCompact, _⟩ := exists_vectorH1TimeTest_family (S.family.metric c)
  obtain ⟨hnest, hgens⟩ := vectorH1_family_field_ranges (S.family.metric c) U J hJ hF
  exact ⟨U, J, hJ, hF.2.2.1, hF, hCompact, hgens,
    canonicalPairingProperties_of_family S hS hT hreg hscalar U J hJ hF.2.2.1
      hK hRic hF hnest hgens⟩

end DifferentialGeometry.PDE.RicciFlow
