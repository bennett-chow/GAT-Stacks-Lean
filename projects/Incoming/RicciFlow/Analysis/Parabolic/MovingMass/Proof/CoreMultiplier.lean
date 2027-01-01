/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.MovingMass.Helpers.CoefficientConnection
import DifferentialGeometry.Geometry.Metric.MetricFiberData.Topology
import DifferentialGeometry.Bundle.HomNorm
import DifferentialGeometry.Geometry.Metric.QuadraticBounds.Compact

/-! Compact bounds for the true physical cotangent coefficient and its connection. -/
noncomputable section
open Bundle CovariantDerivative Filter Manifold MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Connection
open scoped ContDiff Manifold Topology
namespace Pro.MovingMass
open Pro.MovingHodge Yuan.MovingSourceTrace
universe uE uH uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type uM} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace
private local instance modelComplete : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [T2Space M] [SigmaCompactSpace M] in
/-- The musical inverse is an equivalence on the actual topological continuous dual. -/
def covectorSharpEquiv (h : SmoothRiemannianMetric I M) (x : M) :
    (TangentSpace I x →L[ℝ] ℝ) ≃ₗ[ℝ] TangentSpace I x :=
  LinearMap.toContinuousLinearMap.symm.trans (metricFlatMap h x).symm

omit [T2Space M] [SigmaCompactSpace M] in
/-- The physical cometric as an actual bilinear form on the original continuous cotangent fiber. -/
def physicalCovectorBilin (h : SmoothRiemannianMetric I M) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace I x →L[ℝ] ℝ) :=
  (LinearMap.toContinuousLinearMap.symm.toLinearMap.comp (h.inner x).toLinearMap).compl₁₂
    (covectorSharpEquiv h x).toLinearMap
    (covectorSharpEquiv h x).toLinearMap

omit [T2Space M] [SigmaCompactSpace M] in
/-- The auxiliary bilinear representation is exactly the original physical pairing. -/
theorem physicalCovectorBilin_apply (h : SmoothRiemannianMetric I M) (x : M)
    (α β : TangentSpace I x →L[ℝ] ℝ) :
    physicalCovectorBilin h x α β = covPair h x α β := by
  rw [covPair_eq_sharp]
  rfl

omit [T2Space M] [SigmaCompactSpace M] in
/-- Positive physical metric data, retaining the same cotangent vector space and topology. -/
def physicalCovectorMetricData (h : SmoothRiemannianMetric I M) (x : M) :
    MetricFiberData (TangentSpace I x →L[ℝ] ℝ) :=
  MetricFiberData.ofBilinForm (physicalCovectorBilin h x)
    ⟨by intro α β; exact h.symm x _ _⟩
    (by
      intro α hα
      apply h.pos
      exact fun hz => hα
        ((covectorSharpEquiv h x).injective (hz.trans (map_zero _).symm)))

omit [T2Space M] [SigmaCompactSpace M] in
/-- No replacement fiber inner product is hidden in the construction. -/
theorem physicalCovectorMetricData_inner (h : SmoothRiemannianMetric I M) (x : M)
    (α β : TangentSpace I x →L[ℝ] ℝ) :
    (physicalCovectorMetricData h x).inner α β = covPair h x α β :=
  physicalCovectorBilin_apply h x α β

omit [SigmaCompactSpace M] in
/-- Smoothness of the physical cometric is derived on the unchanged cotangent bundle. -/
theorem physicalCovectorMetricData_smooth (h : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' ((E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] ℝ) x
        (physicalCovectorMetricData h x).innerCLM) := by
  apply Realization.contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := E →L[ℝ] ℝ) (V₁ := fun x => TangentSpace I x →L[ℝ] ℝ)
    (F₂ := (E →L[ℝ] ℝ) →L[ℝ] ℝ)
    (V₂ := fun x => (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ)
  intro α
  apply Realization.contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := E →L[ℝ] ℝ) (V₁ := fun x => TangentSpace I x →L[ℝ] ℝ)
    (F₂ := ℝ) (V₂ := fun _ => ℝ)
  intro β
  have hα := smooth_sharp_field h α α.contMDiff
  have hβ := smooth_sharp_field h β β.contMDiff
  have hp := ContMDiff.clm_bundle_apply (F₁ := E) (F₂ := E →L[ℝ] ℝ)
    (E₂ := fun x : M => TangentSpace I x →L[ℝ] ℝ) (b := id) h.contMDiff hα
  exact ContMDiff.clm_bundle_apply (F₁ := E) (F₂ := ℝ) (E₂ := fun _ : M => ℝ)
    (b := id) hp hβ

omit [SigmaCompactSpace M] in
/-- The physical cotangent metric is continuous and preserves the original topology. -/
def physicalCovectorContinuousMetric (h : SmoothRiemannianMetric I M) :
    Bundle.ContinuousRiemannianMetric (E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] ℝ) where
  inner x := (physicalCovectorMetricData h x).innerCLM
  symm x := (physicalCovectorMetricData h x).inner_comm
  pos x _ hα := (physicalCovectorMetricData h x).inner_pos_of_ne_zero hα
  isVonNBounded x := (physicalCovectorMetricData h x).isVonNBounded_inner_self_lt 1
  continuous := (physicalCovectorMetricData_smooth h).continuous

omit [SigmaCompactSpace M] in
/-- A compact family of actual cotangent homomorphisms has a physical norm bound. -/
theorem compact_physical_covector_bound (h : SmoothRiemannianMetric I M)
    {Z : Type*} [TopologicalSpace Z] {b : Z → M} {K : Set Z} (hK : IsCompact K)
    (B : (z : Z) → (TangentSpace I (b z) →L[ℝ] ℝ) →L[ℝ]
      (TangentSpace I (b z) →L[ℝ] ℝ))
    (hB : ContinuousOn (fun z => TotalSpace.mk'
      ((E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ))
      (E := fun x : M => (TangentSpace I x →L[ℝ] ℝ) →L[ℝ]
        (TangentSpace I x →L[ℝ] ℝ)) (b z) (B z)) K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ∀ α,
      covNorm h (b z) (B z α) ≤ C * covNorm h (b z) α := by
  let : (x : M) → NormedAddCommGroup (TangentSpace I x →L[ℝ] ℝ) :=
    fun x => (physicalCovectorMetricData h x).toNormedAddCommGroupOfTopology
  let : (x : M) → InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) :=
    fun x => (physicalCovectorMetricData h x).toInnerProductSpaceOfTopology
  let : IsContinuousRiemannianBundle (E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] ℝ) :=
    ⟨⟨fun x => (physicalCovectorMetricData h x).innerCLM,
      (physicalCovectorMetricData_smooth h).continuous, fun _ _ _ => rfl⟩⟩
  have hn (x : M) (α : TangentSpace I x →L[ℝ] ℝ) : ‖α‖ = covNorm h x α := by
    change Real.sqrt ((physicalCovectorMetricData h x).inner α α) = _
    rw [physicalCovectorMetricData_inner]
    rfl
  obtain ⟨C, hC, hb⟩ := hK.exists_hom_bundle_opNorm_bound hB
  refine ⟨C, hC, ?_⟩
  intro z hz α
  rw [← hn, ← hn]
  exact (B z).le_of_opNorm_le (hb z hz) α

/-- The continuous-linear directional derivative from the actual Hom connection. -/
def coefficientNablaCLM (ref h g : SmoothRiemannianMetric I M) (x : M) :
    TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] ℝ) →L[ℝ]
      (TangentSpace I x →L[ℝ] ℝ) :=
  HomConnection.homBundleCovariantDerivative I M
    (E →L[ℝ] ℝ) (fun y => TangentSpace I y →L[ℝ] ℝ)
    (E →L[ℝ] ℝ) (fun y => TangentSpace I y →L[ℝ] ℝ)
    (cotangentCov (LeviCivita ref)) (cotangentCov (LeviCivita ref))
    (covCoefficientCLM h g) x

/-- The actual Hom connection differentiates the smooth coefficient smoothly. -/
theorem coefficientNabla_smooth [BoundarylessManifold I M] (ref h g : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ))) ∞
      (fun x => TotalSpace.mk' (E →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ)) x
        (coefficientNablaCLM ref h g x)) := by
  let cov := HomConnection.homBundleCovariantDerivative I M
    (E →L[ℝ] ℝ) (fun y => TangentSpace I y →L[ℝ] ℝ)
    (E →L[ℝ] ℝ) (fun y => TangentSpace I y →L[ℝ] ℝ)
    (cotangentCov (LeviCivita ref)) (cotangentCov (LeviCivita ref))
  have hh : ContMDiff I (I.prod 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ)))
      (∞ + 1) (fun x => TotalSpace.mk' ((E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ)) x
        (covCoefficientCLM h g x)) := by
    simpa using covCoefficientCLM_smooth h g
  have hd := (inferInstance : ContMDiffCovariantDerivative cov ∞).contMDiff.contMDiff
    hh.contMDiffOn
  rwa [contMDiffOn_univ] at hd

/-- Compactness of the physical unit tangent bundle bounds the actual coefficient derivative. -/
theorem compact_coefficientNabla_unit_bound [BoundarylessManifold I M]
    (ref h g : SmoothRiemannianMetric I M) (K : Set M) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ v : TangentSpace I x,
      ref.inner x v v = 1 → ∀ α,
        covNorm ref x (coefficientNabla ref h g x v α) ≤ C * covNorm ref x α := by
  have hb : Continuous (fun p : TangentBundle I M => p.proj) :=
    FiberBundle.continuous_proj E (TangentSpace I)
  have hd := (coefficientNabla_smooth ref h g).continuous.comp hb
  have heval : Continuous (fun p : TangentBundle I M =>
      TotalSpace.mk' ((E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ))
        (E := fun x : M => (TangentSpace I x →L[ℝ] ℝ) →L[ℝ]
          (TangentSpace I x →L[ℝ] ℝ)) p.proj
        (coefficientNablaCLM ref h g p.proj p.2)) :=
    hd.clm_bundle_apply (F₁ := E) (F₂ := (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ))
      (E₁ := TangentSpace I)
      (E₂ := fun x : M => (TangentSpace I x →L[ℝ] ℝ) →L[ℝ]
        (TangentSpace I x →L[ℝ] ℝ)) continuous_id
  have he := heval.comp
    (continuous_subtype_val : Continuous (fun p : MetricUnitTangent ref => p.val))
  obtain ⟨C, hC, hc⟩ := compact_physical_covector_bound ref (metricUnitOn_compact ref hK)
    (fun p : MetricUnitTangent ref => coefficientNablaCLM ref h g
      (MetricUnitTangent.base p) (MetricUnitTangent.vec p)) he.continuousOn
  refine ⟨C, hC, ?_⟩
  intro x hx v hv α
  exact hc (⟨(⟨x, v⟩ : TangentBundle I M), hv⟩ : MetricUnitTangent ref) hx α

omit [T2Space M] [SigmaCompactSpace M] in
/-- Squaring the true physical norm gives the corresponding quadratic bound. -/
theorem covPair_le_of_covNorm_le (ref : SmoothRiemannianMetric I M) (x : M)
    (α β : TangentSpace I x →L[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : covNorm ref x α ≤ C * covNorm ref x β) :
    covPair ref x α α ≤ C ^ 2 * covPair ref x β β := by
  have hs := (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hC (Real.sqrt_nonneg _))).mpr h
  simpa only [covNorm, mul_pow, Real.sq_sqrt (covPair_nonneg ref x α),
    Real.sq_sqrt (covPair_nonneg ref x β)] using hs

/-- Fixed smooth physical coefficients have a first-order bound on every compact subset. -/
theorem fixed_compact_first_order_bound [BoundarylessManifold I M]
    (ref h g : SmoothRiemannianMetric I M) (K : Set M) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : CovectorField I M, CovSmooth u → ∀ x ∈ K,
      covectorGradient ref (covAction h g u) (covAction h g u) x ≤
        C ^ 2 * (covPair ref x (u x) (u x) + covectorGradient ref u u x) := by
  obtain ⟨C0, hC0, hB⟩ := compact_physical_covector_bound ref hK (covCoefficientCLM h g)
    (covCoefficientCLM_smooth h g).continuous.continuousOn
  obtain ⟨C1, hC1, hDB⟩ := compact_coefficientNabla_unit_bound ref h g K hK
  let A := 2 * (Module.finrank ℝ E : ℝ) * C1 ^ 2 + 2 * C0 ^ 2
  have hA : 0 ≤ A := by positivity
  refine ⟨Real.sqrt A, Real.sqrt_nonneg _, ?_⟩
  intro u hu x hx
  rw [Real.sq_sqrt hA]
  have h0 : ∀ β, covPair ref x (covCoefficient h g x β) (covCoefficient h g x β) ≤
      C0 ^ 2 * covPair ref x β β := fun β =>
    covPair_le_of_covNorm_le ref x _ β hC0 (hB x hx β)
  have h1 : ∀ (i : Fin (Module.finrank ℝ E)) β,
      covPair ref x (coefficientNabla ref h g x (smoothOrthoFrame ref x i x) β)
        (coefficientNabla ref h g x (smoothOrthoFrame ref x i x) β) ≤
      C1 ^ 2 * covPair ref x β β := by
    intro i β
    let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    apply covPair_le_of_covNorm_le ref x _ β hC1
    apply hDB x hx _ _ β
    simpa using smoothOrthoFrame_orthonormal_at_center ref x i i
  have he := covectorGradient_product_bound ref h g u hu x C0 C1 h0 h1
  have hm := covPair_nonneg ref x (u x)
  have hg : 0 ≤ covectorGradient ref u u x := by
    exact Finset.sum_nonneg fun i _ => covPair_nonneg ref x _
  dsimp [A]
  nlinarith [mul_nonneg (sq_nonneg C0) hm,
    mul_nonneg (mul_nonneg (Nat.cast_nonneg (Module.finrank ℝ E)) (sq_nonneg C1)) hg]
end Pro.MovingMass
