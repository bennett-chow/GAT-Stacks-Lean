/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.VectorGalerkinTimeCoefficients
import RicciFlow.Geometry.Flow.RicciFlow.VectorGalerkinPairingCompactness
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.Algebra

/-!
# Fixed-prefix projected time-test pairing limits

One physical scalar subsequence controls every finite projected time test.
The integrated Ricci-minus-Dirichlet limit follows from the actual finite balance.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.PDE.RicciFlow.ProjectedPairingLimits
open DifferentialGeometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.PDE.RicciFlow ProjectedVectorTests
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Zero extension of a continuous slab function, used only on that slab. -/
def slabValue (T : ℝ) (f : C(Icc (0 : ℝ) T, ℝ)) (t : ℝ) : ℝ :=
  if ht : t ∈ Icc (0 : ℝ) T then f ⟨t, ht⟩ else 0

/-- The actual finite coefficient combination of the selected scalar limits. -/
def limitTest (g0 : SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M)
    (L : ∀ n, vectorH1CountableSpan g0 U n →L[ℝ] (Fin n → ℝ))
    (T : ℝ) (ell : ℕ → C(Icc (0 : ℝ) T, ℝ))
    (k : ℕ) (beta : ℝ → TensorH1Compl g0 1 0) (t : ℝ) : ℝ :=
  ∑ i : Fin k, L k (vectorH1TimeCoefficient g0 U k beta t) i * slabValue T (ell i) t

/-- All four physical spatial domains of a compact vector test pair. -/
def physicalDomains (g : SmoothRiemannianMetric I M)
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) : Prop :=
  Integrable (vectorFieldMassDensity g X Y) (riemannianVolumeMeasure I M g) ∧
  Integrable (vectorFieldDirichletDensity g X Y) (riemannianVolumeMeasure I M g) ∧
  Integrable (fun x => ricciTensor g x (X x) (Y x)) (riemannianVolumeMeasure I M g) ∧
  Integrable (fun x => metricScalarAt g x * vectorFieldMassDensity g X Y x)
    (riemannianVolumeMeasure I M g)

/-- Uniform fixed-prefix time-test limits and their combined integrated flux law. -/
def FixedPrefixLimitLaws {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (c T : ℝ)
    (g0 : SmoothRiemannianMetric I M)
    (U : ℕ → compactlySupportedSmoothTangentSections I M)
    (J : ∀ n, vectorH1CountableSpan g0 U n →ₗ[ℝ]
      Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (L : ∀ n, vectorH1CountableSpan g0 U n →L[ℝ] (Fin n → ℝ))
    (gamma : ∀ n, ℝ → vectorH1CountableSpan g0 U n)
    (sigma : ℕ → ℕ) (ell : ℕ → C(Icc (0 : ℝ) T, ℝ))
    (k : ℕ) (beta betaPrime : ℝ → TensorH1Compl g0 1 0) : Prop :=
  let g := fun t => S.family.metric (c - t)
  let W := rawTest g0 U J k beta
  let Wp := rawTest g0 U J k betaPrime
  let m := fun n t => vectorFieldMassPairing (g t) (J n (gamma n t)) (W t)
  let p := fun n t => vectorFieldMassPairing (g t) (J n (gamma n t)) (Wp t)
  let d := fun n t => vectorFieldMassDerivative (g t) (J n (gamma n t)) (W t)
  let lm := limitTest g0 U L T ell k beta
  let lp := limitTest g0 U L T ell k betaPrime
  (∀ n t, t ∈ Icc (0 : ℝ) T →
    physicalDomains (g t) (J n (gamma n t)) (W t) ∧
    physicalDomains (g t) (J n (gamma n t)) (Wp t)) ∧
  (∀ n, ContinuousOn (m n) (Icc (0 : ℝ) T) ∧
    ContinuousOn (p n) (Icc (0 : ℝ) T) ∧ ContinuousOn (d n) (Icc (0 : ℝ) T)) ∧
  ContinuousOn lm (Icc (0 : ℝ) T) ∧ ContinuousOn lp (Icc (0 : ℝ) T) ∧
  TendstoUniformlyOn (fun n => m (sigma n)) lm atTop (Icc (0 : ℝ) T) ∧
  TendstoUniformlyOn (fun n => p (sigma n)) lp atTop (Icc (0 : ℝ) T) ∧
  (∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
    IntervalIntegrable lm volume s t ∧ IntervalIntegrable lp volume s t ∧
    (∀ n, IntervalIntegrable (m n) volume s t ∧
      IntervalIntegrable (p n) volume s t ∧ IntervalIntegrable (d n) volume s t) ∧
    (∀ n, k ≤ n → m n t - m n s = ∫ tau in s..t, p n tau + d n tau) ∧
    Tendsto (fun n => ∫ tau in s..t, m (sigma n) tau) atTop
      (𝓝 (∫ tau in s..t, lm tau)) ∧
    Tendsto (fun n => ∫ tau in s..t, p (sigma n) tau) atTop
      (𝓝 (∫ tau in s..t, lp tau)) ∧
    Tendsto (fun n => ∫ tau in s..t, d (sigma n) tau) atTop
      (𝓝 (lm t - lm s - ∫ tau in s..t, lp tau))) ∧
  (beta 0 = 0 → beta T = 0 →
    lm 0 = 0 ∧ lm T = 0 ∧
    (∀ n, m n 0 = 0 ∧ m n T = 0) ∧
    Tendsto (fun n => ∫ tau in (0 : ℝ)..T, d (sigma n) tau) atTop
      (𝓝 (-(∫ tau in (0 : ℝ)..T, lp tau))))

/-- One native family and coefficient lift produce a common scalar subsequence for
every fixed-prefix time test under the stated physical evolution and energy bounds. -/
def Family (g0 : SmoothRiemannianMetric I M) : Prop :=
  ∃ U : ℕ → compactlySupportedSmoothTangentSections I M,
    ∃ (J : ∀ n, vectorH1CountableSpan g0 U n →ₗ[ℝ]
        Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
      (hJ : ∀ n v, HasCompactSupport (J n v : ∀ x, TangentSpace I x))
      (_hF : VectorH1ProjectionFamily g0 U J hJ)
      (L : ∀ n, vectorH1CountableSpan g0 U n →L[ℝ] (Fin n → ℝ)),
      (∀ n (v : vectorH1CountableSpan g0 U n),
        J n v = ∑ i : Fin n, L n v i • (U i).val) ∧
      (∀ m n (hmn : m ≤ n) (v : vectorH1CountableSpan g0 U m),
        J n (Submodule.inclusion (vectorH1CountableSpan_mono g0 U hmn) v) =
          ∑ i : Fin m, L m v i • (U i).val) ∧
      ∀ {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D), IsSolutionOn S →
      ∀ (c T K : ℝ), 0 < T → 0 ≤ K →
        (∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular) →
        (∀ t ∈ Icc (0 : ℝ) T, ∀ (x : M) (v : TangentSpace I x),
          |ricciTensor (S.family.metric (c - t)) x v v| ≤
            K * (S.family.metric (c - t)).inner x v v) →
      let g := fun t => S.family.metric (c - t)
      ∃ A C : ℕ → ℝ,
        (∀ j, 0 ≤ A j ∧ 0 ≤ C j) ∧
        (∀ j t, t ∈ Icc (0 : ℝ) T →
          physicalDomains (g t) (U j).val (U j).val ∧
          vectorFieldMassPairing (g t) (U j).val (U j).val ≤ A j ∧
          (∫ x, vectorFieldDirichletDensity (g t) (U j).val (U j).val x
            ∂riemannianVolumeMeasure I M (g t)) ≤ C j) ∧
        ∀ gamma : ∀ n, ℝ → vectorH1CountableSpan g0 U n,
          (∀ n, IsReversedVectorGalerkinOn S (J n) (hJ n) c T (gamma n)) →
        ∀ M0 E1 : ℝ, 0 ≤ M0 → 0 ≤ E1 →
          (∀ n t, t ∈ Icc (0 : ℝ) T →
            vectorGalerkinMass (g t) (J n) (hJ n) (gamma n t) (gamma n t) ≤ M0) →
          (∀ n, IntervalIntegrable (fun t =>
            vectorDirichletForm (g t) (J n) (hJ n) (gamma n t) (gamma n t)) volume 0 T) →
          (∀ n, (∫ t in (0 : ℝ)..T,
            vectorDirichletForm (g t) (J n) (hJ n) (gamma n t) (gamma n t)) ≤ E1) →
          ∃ (sigma : ℕ → ℕ) (ell : ℕ → C(Icc (0 : ℝ) T, ℝ)),
            StrictMono sigma ∧
            (∀ j, TendstoUniformly
              (fun n (t : Icc (0 : ℝ) T) =>
                vectorFieldMassPairing (g t) (J (sigma n) (gamma (sigma n) t)) (U j).val)
              (ell j) atTop) ∧
            (∀ j t, |ell j t| ≤ Real.sqrt (A j) * Real.sqrt M0) ∧
            (∀ j (s t : Icc (0 : ℝ) T),
              |ell j t - ell j s| ≤
                Real.sqrt (2 * K ^ 2 * A j * T * M0 + 2 * C j * E1) *
                  Real.sqrt |t.val - s.val|) ∧
            ∀ (k : ℕ) (beta betaPrime : ℝ → TensorH1Compl g0 1 0),
              ContinuousOn beta (Icc (0 : ℝ) T) →
              ContinuousOn betaPrime (Icc (0 : ℝ) T) →
              (∀ t ∈ Icc (0 : ℝ) T,
                HasDerivWithinAt beta (betaPrime t) (Icc (0 : ℝ) T) t) →
              FixedPrefixLimitLaws S c T g0 U J L gamma sigma ell k beta betaPrime

open DifferentialGeometry.Geometry.Metric
variable {D : RealTimeInterval}

private theorem compact_vector_pair_domains
    (g : SmoothRiemannianMetric I M)
    (U W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hU : HasCompactSupport (U : ∀ x, TangentSpace I x)) :
    Integrable (fun x => g.inner x (U x) (W x)) (riemannianVolumeMeasure I M g) ∧
    Integrable (fun x => (MetricFiberData.hom (tangentMetricData g x).metric
      (tangentMetricData g x).metric).inner ((LeviCivita g).toFun U x).toLinearMap
        ((LeviCivita g).toFun W x).toLinearMap) (riemannianVolumeMeasure I M g) ∧
    Integrable (fun x => ricciTensor g x (U x) (W x)) (riemannianVolumeMeasure I M g) ∧
    Integrable (fun x => metricScalarAt g x * g.inner x (U x) (W x))
      (riemannianVolumeMeasure I M g) := by
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hg := metricFamilySmoothOn_stationary g (RealTimeInterval.univ 0)
  have he : Continuous (fun x => (MetricFiberData.hom (tangentMetricData g x).metric
      (tangentMetricData g x).metric).inner ((LeviCivita g).toFun U x).toLinearMap
        ((LeviCivita g).toFun W x).toLinearMap) := by
    rw [← continuousOn_univ]
    exact (hg.covariantEnergyPair_jointContMDiffOn U W).continuousOn.comp
      (f := fun x : M => (x, (0 : ℝ)))
      (continuous_id.prodMk continuous_const).continuousOn
      (fun x _ => ⟨mem_univ x, by simp [RealTimeInterval.univ]⟩)
  have hr : Continuous (fun x => ricciTensor g x (U x) (W x)) := by
    rw [← continuousOn_univ]
    exact (hg.ricciPair_continuousOn U W).comp
      (f := fun x : M => ((0 : ℝ), x))
      (continuous_const.prodMk continuous_id).continuousOn
      (fun x _ => ⟨by simp [RealTimeInterval.univ], mem_univ x⟩)
  have hR : Continuous (fun x => metricScalarAt g x) := by
    rw [← continuousOn_univ]
    exact hg.metricScalar_continuousOn.comp
      (f := fun x : M => ((0 : ℝ), x))
      (continuous_const.prodMk continuous_id).continuousOn
      (fun x _ => ⟨by simp [RealTimeInterval.univ], mem_univ x⟩)
  have hc : ∀ x ∉ tsupport (U : ∀ y, TangentSpace I y),
      (LeviCivita g).toFun U x = 0 := by
    intro x hx
    have h := (LeviCivita g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (U.contMDiff.mdifferentiable (by simp) x) (mdifferentiableAt_zeroSection ..)
      univ_mem (notMem_tsupport_iff_eventuallyEq.mp hx)
    change (LeviCivita g) U x = (LeviCivita g) 0 x at h
    simpa using h
  refine ⟨(contMDiff_metric_inner g U W).continuous.integrable_of_hasCompactSupport ?_,
    he.integrable_of_hasCompactSupport ?_, hr.integrable_of_hasCompactSupport ?_,
    (hR.mul (contMDiff_metric_inner g U W).continuous).integrable_of_hasCompactSupport ?_⟩
  · exact HasCompactSupport.intro hU fun x hx => by
      have hz : U x = (0 : TangentSpace I x) := image_eq_zero_of_notMem_tsupport hx
      rw [hz, (g.inner x).map_zero₂]
  · exact HasCompactSupport.intro hU fun x hx => by
      rw [hc x hx]
      simp [MetricFiberData.inner]
  · exact HasCompactSupport.intro hU fun x hx => by
      have hz : U x = (0 : TangentSpace I x) := image_eq_zero_of_notMem_tsupport hx
      rw [hz, (ricciTensor g x).map_zero₂]
  · exact HasCompactSupport.intro hU fun x hx => by
      have hz : U x = (0 : TangentSpace I x) := image_eq_zero_of_notMem_tsupport hx
      change metricScalarAt g x * g.inner x (U x) (W x) = 0
      rw [hz, (g.inner x).map_zero₂, mul_zero]

/-- Compact support supplies all physical pair domains, for any smooth second field. -/
theorem physicalDomains_of_compact (g : SmoothRiemannianMetric I M)
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hX : HasCompactSupport (X : ∀ x, TangentSpace I x)) : physicalDomains g X Y :=
  compact_vector_pair_domains g X Y hX

private def massLinear (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hX : HasCompactSupport (X : ∀ x, TangentSpace I x)) :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ →ₗ[ℝ] ℝ where
  toFun := vectorFieldMassPairing g X
  map_add' Y Z := by
    simp only [vectorFieldMassPairing, vectorFieldMassDensity, ContMDiffSection.coe_add,
      Pi.add_apply, map_add]
    exact integral_add (physicalDomains_of_compact g X Y hX).1
      (physicalDomains_of_compact g X Z hX).1
  map_smul' a Y := by
    simp only [vectorFieldMassPairing, vectorFieldMassDensity, ContMDiffSection.coe_smul,
      Pi.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply]
    exact integral_const_mul _ _

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private def vectorRicciForm (g : SmoothRiemannianMetric I M)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x)) :
    V →L[ℝ] V →L[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ
    (fun u z => ∫ x, ricciTensor g x (J u x) (J z x) ∂riemannianVolumeMeasure I M g)
    (fun u v z => by
      simp only [J.map_add, ContMDiffSection.coe_add, Pi.add_apply,
        (ricciTensor g _).map_add₂]
      exact integral_add (compact_vector_pair_domains g (J u) (J z) (hJ u)).2.2.1
        (compact_vector_pair_domains g (J v) (J z) (hJ v)).2.2.1)
    (fun a u z => by
      simp only [J.map_smul, ContMDiffSection.coe_smul, Pi.smul_apply,
        (ricciTensor g _).map_smul₂, smul_eq_mul]
      exact integral_const_mul _ _)
    (fun u v z => by
      simp only [J.map_add, ContMDiffSection.coe_add, Pi.add_apply, map_add]
      exact integral_add (compact_vector_pair_domains g (J u) (J v) (hJ u)).2.2.1
        (compact_vector_pair_domains g (J u) (J z) (hJ u)).2.2.1)
    (fun a u z => by
      simp only [J.map_smul, ContMDiffSection.coe_smul, Pi.smul_apply, map_smul,
        smul_eq_mul]
      exact integral_const_mul _ _)).toContinuousBilinearMap

private theorem vectorRicciForm_continuousOn
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x)) :
    ContinuousOn (fun t => vectorRicciForm (S.family.metric t) J hJ) D.regular := by
  rw [continuousOn_clm_apply]
  intro u
  rw [continuousOn_clm_apply]
  intro z
  change ContinuousOn (fun t => ∫ x, ricciTensor (S.family.metric t) x (J u x) (J z x)
    ∂riemannianVolumeMeasure I M (S.family.metric t)) D.regular
  apply continuousOn_integral_riemannianVolumeMeasure_of_compact_support S.family.metric
  · intro α i j
    exact ((chartGramMatrix_joint_contMDiffOn S.family.metric D.regular
      (fun p hp => (hS.smoothMetric.metricCLMSmoothAt
        (D.regular_isOpen.mem_nhds hp.1)).contMDiffWithinAt) α i j).continuousOn)
  · exact hS.smoothMetric.ricciPair_continuousOn (J u) (J z)
  · exact hJ u
  · intro t _ x hx
    have hz : J u x = (0 : TangentSpace I x) := image_eq_zero_of_notMem_tsupport hx
    rw [hz, (ricciTensor _ x).map_zero₂]

private theorem finitePair_continuousOn
    {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn S)
    {c T : ℝ} (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x))
    {a b : ℝ → V} (ha : ContinuousOn a (Icc (0 : ℝ) T))
    (hb : ContinuousOn b (Icc (0 : ℝ) T)) :
    ContinuousOn (fun t => vectorFieldMassPairing (S.family.metric (c - t))
      (J (a t)) (J (b t))) (Icc (0 : ℝ) T) ∧
    ContinuousOn (fun t => vectorFieldMassDerivative (S.family.metric (c - t))
      (J (a t)) (J (b t))) (Icc (0 : ℝ) T) := by
  have hm := (((vectorGalerkinMass_continuousOn hS.smoothMetric
    (K := D.regular) Subset.rfl J hJ).comp
      (continuous_const.sub continuous_id).continuousOn hreg).clm_apply ha).clm_apply hb
  have he := (((vectorDirichletForm_continuousOn hS.smoothMetric
    (K := D.regular) Subset.rfl J hJ).comp
      (continuous_const.sub continuous_id).continuousOn hreg).clm_apply ha).clm_apply hb
  have hr := (((vectorRicciForm_continuousOn S hS J hJ).comp
    (continuous_const.sub continuous_id).continuousOn hreg).clm_apply ha).clm_apply hb
  exact ⟨hm, hr.sub he⟩

private theorem crossPair_continuousOn
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn S)
    {c T : ℝ} (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (J : V →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hJ : ∀ v, HasCompactSupport (J v : ∀ x, TangentSpace I x))
    (K : W →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hK : ∀ v, HasCompactSupport (K v : ∀ x, TangentSpace I x))
    {a : ℝ → V} {b : ℝ → W} (ha : ContinuousOn a (Icc (0 : ℝ) T))
    (hb : ContinuousOn b (Icc (0 : ℝ) T)) :
    ContinuousOn (fun t => vectorFieldMassPairing (S.family.metric (c - t))
      (J (a t)) (K (b t))) (Icc (0 : ℝ) T) ∧
    ContinuousOn (fun t => vectorFieldMassDerivative (S.family.metric (c - t))
      (J (a t)) (K (b t))) (Icc (0 : ℝ) T) := by
  let Q := J.coprod K
  have hQ : ∀ v, HasCompactSupport (Q v : ∀ x, TangentSpace I x) := by
    intro v
    change HasCompactSupport (fun x => J v.1 x + K v.2 x)
    exact (hJ v.1).add (hK v.2)
  have h := finitePair_continuousOn hS hreg Q hQ
    (ha.prodMk (continuousOn_const (c := (0 : W))))
    ((continuousOn_const (c := (0 : V))).prodMk hb)
  simpa only [Q, LinearMap.coprod_apply, map_zero, add_zero, zero_add] using h

private theorem slabValue_continuousOn (T : ℝ) (f : C(Icc (0 : ℝ) T, ℝ)) :
    ContinuousOn (slabValue T f) (Icc (0 : ℝ) T) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have he : (Icc (0 : ℝ) T).domRestrict (slabValue T f) = f := by
    funext t
    exact dite_eq_left t.property
  rw [he]
  exact f.continuous

private theorem finiteCombination_uniform {T : ℝ} {k : ℕ}
    (a : ℝ → Fin k → ℝ) (ha : ContinuousOn a (Icc (0 : ℝ) T))
    (f : ℕ → ℕ → ℝ → ℝ) (hf : ∀ n j, ContinuousOn (f n j) (Icc (0 : ℝ) T))
    (ell : ℕ → C(Icc (0 : ℝ) T, ℝ))
    (hlim : ∀ j, TendstoUniformly (fun n (t : Icc (0 : ℝ) T) => f n j t) (ell j) atTop) :
    TendstoUniformlyOn (fun n t => ∑ i : Fin k, a t i * f n i t)
      (fun t => ∑ i : Fin k, a t i * slabValue T (ell i) t) atTop (Icc (0 : ℝ) T) := by
  classical
  let A (i : Fin k) : C(Icc (0 : ℝ) T, ℝ) :=
    ⟨fun t => a t i, continuousOn_iff_continuous_domRestrict.mp
      ((continuous_apply i).comp_continuousOn ha)⟩
  let F (i : Fin k) (n : ℕ) : C(Icc (0 : ℝ) T, ℝ) :=
    ⟨fun t => f n i t, continuousOn_iff_continuous_domRestrict.mp (hf n i)⟩
  have hs : Tendsto (fun n => ∑ i : Fin k, A i * F i n) atTop
      (𝓝 (∑ i : Fin k, A i * ell i)) :=
    tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul
      (ContinuousMap.tendsto_iff_tendstoUniformly.mpr (hlim i))
  have hu := ContinuousMap.tendsto_iff_tendstoUniformly.mp hs
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  convert hu using 1
  · funext n t
    simp only [ContinuousMap.sum_apply, ContinuousMap.mul_apply, A, F]
    rfl
  · funext t
    simp only [Function.comp_apply, slabValue, dite_eq_left t.property,
      ContinuousMap.sum_apply, ContinuousMap.mul_apply, A]
    rfl

section Prefix
variable (g0 : SmoothRiemannianMetric I M)
  (U : ℕ → compactlySupportedSmoothTangentSections I M)
  (J : ∀ n, vectorH1CountableSpan g0 U n →ₗ[ℝ]
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (hJ : ∀ n v, HasCompactSupport (J n v : ∀ x, TangentSpace I x))
  (hH : ∀ n (v : vectorH1CountableSpan g0 U n),
    smoothToTensorH1Compl g0 1 0 (vectorCoreToTensorH1 g0 (J n) (hJ n) v) = v.val)

include hH in
private theorem higherTrial_identity
    {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn S)
    {c T : ℝ} (hT : 0 < T) (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    {n k : ℕ} (hkn : k ≤ n) {γ : ℝ → vectorH1CountableSpan g0 U n}
    (hγ : IsReversedVectorGalerkinOn S (J n) (hJ n) c T γ)
    (β β' : ℝ → TensorH1Compl g0 1 0)
    (hβ : ContinuousOn β (Icc (0 : ℝ) T))
    (hβ' : ContinuousOn β' (Icc (0 : ℝ) T))
    (hd : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt β (β' t) (Icc (0 : ℝ) T) t)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    vectorFieldMassPairing (S.family.metric (c - t)) (J n (γ t)) (rawTest g0 U J k β t) -
      vectorFieldMassPairing (S.family.metric (c - s)) (J n (γ s)) (rawTest g0 U J k β s) =
        ∫ τ in s..t,
          vectorFieldMassPairing (S.family.metric (c - τ)) (J n (γ τ))
            (rawTest g0 U J k β' τ) +
          vectorFieldMassDerivative (S.family.metric (c - τ)) (J n (γ τ))
            (rawTest g0 U J k β τ) := by
  let inc := (Submodule.inclusion (vectorH1CountableSpan_mono g0 U hkn)).toContinuousLinearMap
  have hq := vectorH1TimeProjection_regular g0 U 0 T β β' hβ hβ' hd k
  have h := hγ.variable_test_identity hS hT hreg
    (fun t => inc (vectorH1TimeCoefficient g0 U k β t))
    (fun t => inc (vectorH1TimeCoefficient g0 U k β' t))
    (inc.continuous.comp_continuousOn hq.2.1)
    (inc.continuous.comp_continuousOn hq.2.2.2.1)
    (fun t ht => inc.hasFDerivAt.comp_hasDerivWithinAt t ((hq.2.2.2.2 t ht).2))
  have he := (h.2.2.2.2.2.2.1 s hs t ht).2.2.2
  have hc (v : vectorH1CountableSpan g0 U k) : J n (inc v) = J k v :=
    realization_coherent g0 U J hJ hH hkn v
  simp only [vectorGalerkinMass_apply, vectorDirichletForm_apply, hc] at he
  simp only [rawTest, vectorFieldMassPairing, vectorFieldMassDensity,
    vectorFieldMassDerivative, vectorFieldDirichletDensity]
  rw [he]
  apply intervalIntegral.integral_congr
  intro τ _
  ring

include hH in
/-- A common subsequence of actual fixed-generator pairings controls every fixed
projected C¹ test, including its combined integrated physical flux. -/
theorem fixedPrefixLimits
    (L : ∀ n, vectorH1CountableSpan g0 U n →L[ℝ] (Fin n → ℝ))
    (hL : ∀ n (v : vectorH1CountableSpan g0 U n),
      J n v = ∑ i : Fin n, L n v i • (U i).val)
    {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn S)
    {c T : ℝ} (hT : 0 < T) (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (γ : ∀ n, ℝ → vectorH1CountableSpan g0 U n)
    (hγ : ∀ n, IsReversedVectorGalerkinOn S (J n) (hJ n) c T (γ n))
    (σ : ℕ → ℕ) (hσ : StrictMono σ) (ell : ℕ → C(Icc (0 : ℝ) T, ℝ))
    (hlim : ∀ j, TendstoUniformly (fun n (t : Icc (0 : ℝ) T) =>
      vectorFieldMassPairing (S.family.metric (c - t)) (J (σ n) (γ (σ n) t)) (U j).val)
      (ell j) atTop)
    (k : ℕ) (β β' : ℝ → TensorH1Compl g0 1 0)
    (hβ : ContinuousOn β (Icc (0 : ℝ) T))
    (hβ' : ContinuousOn β' (Icc (0 : ℝ) T))
    (hd : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt β (β' t) (Icc (0 : ℝ) T) t) :
    FixedPrefixLimitLaws S c T g0 U J L γ σ ell k β β' := by
  classical
  let g := fun t => S.family.metric (c - t)
  let m := fun n t => vectorFieldMassPairing (g t) (J n (γ n t)) (rawTest g0 U J k β t)
  let p := fun n t => vectorFieldMassPairing (g t) (J n (γ n t)) (rawTest g0 U J k β' t)
  let d := fun n t => vectorFieldMassDerivative (g t) (J n (γ n t)) (rawTest g0 U J k β t)
  let lm := limitTest g0 U L T ell k β
  let lp := limitTest g0 U L T ell k β'
  have hq := vectorH1TimeProjection_regular g0 U 0 T β β' hβ hβ' hd k
  have hc := timeCoefficients_regular g0 U L 0 T β β' hβ hβ' hd k
  have hm (n : ℕ) : ContinuousOn (m n) (Icc (0 : ℝ) T) ∧
      ContinuousOn (d n) (Icc (0 : ℝ) T) :=
    crossPair_continuousOn hS hreg (J n) (hJ n) (J k) (hJ k) (hγ n).1 hq.2.1
  have hp (n : ℕ) : ContinuousOn (p n) (Icc (0 : ℝ) T) :=
    (crossPair_continuousOn hS hreg (J n) (hJ n) (J k) (hJ k)
      (hγ n).1 hq.2.2.2.1).1
  have hfixed (n j : ℕ) : ContinuousOn (fun t =>
      vectorFieldMassPairing (g t) (J (σ n) (γ (σ n) t)) (U j).val)
      (Icc (0 : ℝ) T) := by
    let K := LinearMap.toSpanSingleton ℝ _ (U j).val
    have hK (a : ℝ) : HasCompactSupport (K a : ∀ x, TangentSpace I x) := by
      change HasCompactSupport ((a • U j).val : ∀ x, TangentSpace I x)
      exact compactlySupportedSmoothTangentSections_support _
    have h := (crossPair_continuousOn hS hreg (J (σ n)) (hJ (σ n)) K hK
      (hγ (σ n)).1 (continuousOn_const (c := (1 : ℝ)))).1
    simpa only [K, LinearMap.toSpanSingleton_apply, one_smul] using h
  have hexp (b : ℝ → TensorH1Compl g0 1 0) (n : ℕ) (t : ℝ) :
      vectorFieldMassPairing (g t) (J n (γ n t)) (rawTest g0 U J k b t) =
        ∑ i : Fin k, L k (vectorH1TimeCoefficient g0 U k b t) i *
          vectorFieldMassPairing (g t) (J n (γ n t)) (U i).val := by
    change massLinear (g t) (J n (γ n t)) (hJ n _) (J k _) = _
    rw [hL k (vectorH1TimeCoefficient g0 U k b t)]
    simp only [map_sum, map_smul, smul_eq_mul]
    rfl
  have hmlim : TendstoUniformlyOn (fun n => m (σ n)) lm atTop (Icc (0 : ℝ) T) := by
    have h := finiteCombination_uniform (fun t => L k (vectorH1TimeCoefficient g0 U k β t))
      hc.1 _ hfixed ell hlim
    exact h.congr (Eventually.of_forall fun n t _ => (hexp β (σ n) t).symm)
  have hplim : TendstoUniformlyOn (fun n => p (σ n)) lp atTop (Icc (0 : ℝ) T) := by
    have h := finiteCombination_uniform (fun t => L k (vectorH1TimeCoefficient g0 U k β' t))
      hc.2.1 _ hfixed ell hlim
    exact h.congr (Eventually.of_forall fun n t _ => (hexp β' (σ n) t).symm)
  have hlm : ContinuousOn lm (Icc (0 : ℝ) T) :=
    hmlim.continuousOn (Eventually.of_forall fun n => (hm (σ n)).1).frequently
  have hlp : ContinuousOn lp (Icc (0 : ℝ) T) :=
    hplim.continuousOn (Eventually.of_forall fun n => hp (σ n)).frequently
  have hi (f : ℝ → ℝ) (hf : ContinuousOn f (Icc (0 : ℝ) T))
      (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      IntervalIntegrable f volume s t :=
    (hf.mono (uIcc_subset_Icc hs ht)).intervalIntegrable
  have hinterval (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T)
      (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      IntervalIntegrable lm volume s t ∧ IntervalIntegrable lp volume s t ∧
      (∀ n, IntervalIntegrable (m n) volume s t ∧
        IntervalIntegrable (p n) volume s t ∧ IntervalIntegrable (d n) volume s t) ∧
      (∀ n, k ≤ n → m n t - m n s = ∫ τ in s..t, p n τ + d n τ) ∧
      Tendsto (fun n => ∫ τ in s..t, m (σ n) τ) atTop (𝓝 (∫ τ in s..t, lm τ)) ∧
      Tendsto (fun n => ∫ τ in s..t, p (σ n) τ) atTop (𝓝 (∫ τ in s..t, lp τ)) ∧
      Tendsto (fun n => ∫ τ in s..t, d (σ n) τ) atTop
        (𝓝 (lm t - lm s - ∫ τ in s..t, lp τ)) := by
    have hmI := fun n => hi _ (hm n).1 s hs t ht
    have hpI := fun n => hi _ (hp n) s hs t ht
    have hdI := fun n => hi _ (hm n).2 s hs t ht
    have he (n : ℕ) (hn : k ≤ n) : m n t - m n s = ∫ τ in s..t, p n τ + d n τ :=
      higherTrial_identity g0 U J hJ hH hS hT hreg hn (hγ n) β β' hβ hβ' hd s hs t ht
    have hmInt := TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn (μ := volume)
      (Eventually.of_forall fun n => ((hm (σ n)).1.mono (uIcc_subset_Icc hs ht)))
      (hmlim.mono (uIcc_subset_Icc hs ht))
    have hpInt := TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn (μ := volume)
      (Eventually.of_forall fun n => ((hp (σ n)).mono (uIcc_subset_Icc hs ht)))
      (hplim.mono (uIcc_subset_Icc hs ht))
    refine ⟨hi _ hlm s hs t ht, hi _ hlp s hs t ht,
      fun n => ⟨hmI n, hpI n, hdI n⟩, he, hmInt, hpInt, ?_⟩
    have htail : ∀ᶠ n in atTop, k ≤ σ n :=
      hσ.tendsto_atTop.eventually (eventually_ge_atTop k)
    have heq : (fun n => m (σ n) t - m (σ n) s - ∫ τ in s..t, p (σ n) τ) =ᶠ[atTop]
        (fun n => ∫ τ in s..t, d (σ n) τ) := by
      filter_upwards [htail] with n hn
      have h := he (σ n) hn
      rw [intervalIntegral.integral_add (hpI (σ n)) (hdI (σ n))] at h
      linarith
    exact (((hmlim.tendsto_at ht).sub (hmlim.tendsto_at hs)).sub hpInt).congr' heq
  refine ⟨?_, fun n => ⟨(hm n).1, hp n, (hm n).2⟩, hlm, hlp, hmlim, hplim,
    hinterval, ?_⟩
  · intro n t _
    exact ⟨physicalDomains_of_compact (g t) _ _ (hJ n _),
      physicalDomains_of_compact (g t) _ _ (hJ n _)⟩
  · intro h0 hT0
    have hz (t : ℝ) (ht : β t = 0) : lm t = 0 ∧ ∀ n, m n t = 0 := by
      have hqz : vectorH1TimeCoefficient g0 U k β t = 0 := by
        change vectorH1ProjectionCoeff g0 U k (β t) = 0
        rw [ht]
        exact (vectorH1ProjectionCoeff g0 U k).map_zero
      constructor
      · change (∑ i : Fin k, L k (vectorH1TimeCoefficient g0 U k β t) i *
          slabValue T (ell i) t) = 0
        rw [hqz, (L k).map_zero]
        simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
      · intro n
        change massLinear (g t) (J n (γ n t)) (hJ n _) (J k _) = 0
        rw [hqz, (J k).map_zero]
        exact (massLinear (g t) (J n (γ n t)) (hJ n _)).map_zero
    have hzero := hz 0 h0
    have hterm := hz T hT0
    refine ⟨hzero.1, hterm.1, fun n => ⟨hzero.2 n, hterm.2 n⟩, ?_⟩
    have h := (hinterval 0 ⟨le_rfl, hT.le⟩ T ⟨hT.le, le_rfl⟩).2.2.2.2.2.2
    simpa only [hzero.1, hterm.1, sub_self, zero_sub] using h

end Prefix
/-- Geometry chooses one native family and one redundant coefficient lift before
all flow data; the actual physical energy bounds then give one subsequence for all
fixed-prefix C¹ tests and their combined integrated Ricci-minus-Dirichlet limits. -/
theorem exists_family (g0 : SmoothRiemannianMetric I M) : Family g0 := by
  classical
  obtain ⟨U, J, hJ, hF, _⟩ := ProjectedVectorTests.exists_family g0
  have hH := hF.2.2.2.1
  obtain ⟨L, hL, hcoh, _⟩ := exists_timeCoefficientFamily g0 U J hJ hH
  refine ⟨U, J, hJ, hF, L, hL, hcoh, ?_⟩
  intro D S hS c T K hT hK hreg hRic
  dsimp only
  have hn : Monotone (fun n => LinearMap.range (J n)) := by
    intro m n hmn X hX
    obtain ⟨v, hv⟩ := hX
    refine ⟨Submodule.inclusion (vectorH1CountableSpan_mono g0 U hmn) v, ?_⟩
    exact (realization_coherent g0 U J hJ hH hmn v).trans hv
  have hU (j : ℕ) : ∃ v : vectorH1CountableSpan g0 U (j + 1), J (j + 1) v = (U j).val := by
    let v : vectorH1CountableSpan g0 U (j + 1) :=
      ⟨compactVectorToH1 g0 (U j), Submodule.subset_span ⟨⟨j, Nat.lt_succ_self j⟩, rfl⟩⟩
    refine ⟨v, ?_⟩
    have hinj := smoothToTensorH1Compl_vectorCoreToTensorH1_injective g0
      (compactlySupportedSmoothTangentSections I M).subtype
      compactlySupportedSmoothTangentSections_support Subtype.val_injective
    have he : compactVectorToH1 g0
        (⟨J (j + 1) v, hJ (j + 1) v⟩ : compactlySupportedSmoothTangentSections I M) =
        compactVectorToH1 g0 (U j) := hH (j + 1) v
    exact congrArg Subtype.val (hinj he)
  obtain ⟨A, C, hAC, hbounds, hproducer⟩ := exists_vectorGalerkin_pairing_compactness
    S hS c T K hT hK hreg hRic (fun n => vectorH1CountableSpan g0 U n) J hJ U hn hU
  refine ⟨A, C, hAC, ?_, ?_⟩
  · intro j t ht
    have h := hbounds j t ht
    exact ⟨physicalDomains_of_compact _ _ _ (U j).property, h.2.2.1, h.2.2.2⟩
  · intro γ hγ M0 E1 hM0 hE1 hmass henergy henergyBound
    obtain ⟨_, _, σ, ell, hσ, hlim, hsize, hmod⟩ :=
      hproducer γ hγ M0 E1 hM0 hE1 hmass henergy henergyBound
    refine ⟨σ, ell, hσ, hlim, hsize, hmod, ?_⟩
    intro k β β' hβ hβ' hd
    exact fixedPrefixLimits g0 U J hJ hH L hL hS hT hreg γ hγ σ hσ ell hlim
      k β β' hβ hβ' hd

end DifferentialGeometry.PDE.RicciFlow.ProjectedPairingLimits
