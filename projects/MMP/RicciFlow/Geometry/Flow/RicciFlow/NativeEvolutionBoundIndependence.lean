/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeEvolutionUniqueness
import RicciFlow.Analysis.Sobolev.OpenFamilyForms
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.OpenRestriction

/-! # Native evolution independence from comparison bounds -/
noncomputable section
open DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

private lemma scalar_forms_independent
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {K : Set ℝ} {C₁ C₂ : ℝ}
    (hb₁ : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C₁)
    (hb₂ : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C₂) (t : K) :
    scalarMetricFamilyMass q g hb₁ t = scalarMetricFamilyMass q g hb₂ t ∧
    scalarMetricFamilyEnergy q g hb₁ t = scalarMetricFamilyEnergy q g hb₂ t ∧
    scalarL2MetricFamilyMass q g hb₁ t = scalarL2MetricFamilyMass q g hb₂ t := by
  have he := scalarH1MetricEquiv_independent q (g t) (hb₁ t t.property) (hb₂ t t.property)
  refine ⟨?_, ?_, ?_⟩
  · simp only [scalarMetricFamilyMass, he]
  · simp only [scalarMetricFamilyEnergy, he]
  · apply ContinuousLinearMap.ext
    intro f
    apply ContinuousLinearMap.ext
    intro k
    exact (scalarL2MetricFamilyMass_pair q g hb₁ t f k).2.trans
      (scalarL2MetricFamilyMass_pair q g hb₂ t f k).2.symm

theorem native_metric_family_forms_independent
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {K : Set ℝ} {C₁ C₂ B₁ B₂ KR₁ KR₂ : ℝ}
    (hb₁ : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C₁)
    (hb₂ : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C₂)
    (hA₁ : ∀ t ∈ K, VectorConnectionBound q (g t) B₁)
    (hA₂ : ∀ t ∈ K, VectorConnectionBound q (g t) B₂)
    (hR₁ : ∀ t ∈ K, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (g t) x v v| ≤ KR₁ * (g t).inner x v v)
    (hR₂ : ∀ t ∈ K, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (g t) x v v| ≤ KR₂ * (g t).inner x v v) :
    ∀ t : K,
      vectorMetricFamilyMass q g hb₁ hA₁ t = vectorMetricFamilyMass q g hb₂ hA₂ t ∧
      vectorMetricFamilyEnergy q g hb₁ hA₁ t = vectorMetricFamilyEnergy q g hb₂ hA₂ t ∧
      vectorMetricFamilyRicci q g hb₁ hA₁ hR₁ t = vectorMetricFamilyRicci q g hb₂ hA₂ hR₂ t ∧
      vectorMetricFamilyFlux q g hb₁ hA₁ hR₁ t = vectorMetricFamilyFlux q g hb₂ hA₂ hR₂ t ∧
      scalarMetricFamilyMass q g hb₁ t = scalarMetricFamilyMass q g hb₂ t ∧
      scalarMetricFamilyEnergy q g hb₁ t = scalarMetricFamilyEnergy q g hb₂ t ∧
      vectorL2FamilyMass q g hb₁ t = vectorL2FamilyMass q g hb₂ t ∧
      scalarL2MetricFamilyMass q g hb₁ t = scalarL2MetricFamilyMass q g hb₂ t
 := by
  intro t
  have hv := vectorH1MetricEquiv_independent q (g t) (hb₁ t t.property) (hb₂ t t.property)
    (hA₁ t t.property) (hA₂ t t.property)
  have hL := vectorL2MetricEquiv_independent q (g t) (hb₁ t t.property) (hb₂ t t.property)
  have hRic := vectorL2RicciForm_unique (g t) (hR₂ t t.property)
    (vectorL2RicciForm (g t) (hR₁ t t.property))
    (fun X Y => (vectorL2RicciForm_core (g t) (hR₁ t t.property) X Y).2)
  have hm : vectorMetricFamilyMass q g hb₁ hA₁ t =
      vectorMetricFamilyMass q g hb₂ hA₂ t := by simp only [vectorMetricFamilyMass, hv]
  have he : vectorMetricFamilyEnergy q g hb₁ hA₁ t =
      vectorMetricFamilyEnergy q g hb₂ hA₂ t := by simp only [vectorMetricFamilyEnergy, hv]
  have hr : vectorMetricFamilyRicci q g hb₁ hA₁ hR₁ t =
      vectorMetricFamilyRicci q g hb₂ hA₂ hR₂ t := by
    simp only [vectorMetricFamilyRicci, hv, hRic]
  obtain ⟨hs, hsE, hsL⟩ := scalar_forms_independent q g hb₁ hb₂ t
  refine ⟨hm, he, hr, ?_, hs, hsE, ?_, hsL⟩
  · exact congrArg₂ (· - ·) hr he
  · simp only [vectorL2FamilyMass, hL]


theorem native_vector_evolution_bound_independent
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C B KR KS : ℝ} (hT : 0 < T) (hKR : 0 ≤ KR) (hKS : 0 ≤ KS)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
    (hA : ∀ t ∈ Icc (0 : ℝ) T,
      VectorConnectionBound (S.family.metric c) (S.family.metric (c - t)) B)
    (hR : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric (c - t)) x v v| ≤
        KR * (S.family.metric (c - t)).inner x v v)
    (hSc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      |metricScalarAt (S.family.metric (c - t)) x| ≤ KS)
    {C₂ : ℝ}
    (hb₂ : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C₂)
    {B₂ KR₂ : ℝ}
    (hA₂ : ∀ t ∈ Icc (0 : ℝ) T,
      VectorConnectionBound (S.family.metric c) (S.family.metric (c - t)) B₂)
    (hR₂ : ∀ t ∈ Icc (0 : ℝ) T, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric (c - t)) x v v| ≤
        KR₂ * (S.family.metric (c - t)).inner x v v) :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
    let ν := timeMeasure T
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    let m := vectorMetricFamilyMass q g hb hA
    let f := vectorMetricFamilyFlux q g hb hA hR
    let j := TensorH1ComplToTensorL2 q 1 0
    let J := vectorL2FamilyMass q g hb
    let m₂ := vectorMetricFamilyMass q g hb₂ hA₂
    let f₂ := vectorMetricFamilyFlux q g hb₂ hA₂ hR₂
    let J₂ := vectorL2FamilyMass q g hb₂
    ∀ (P₁ P₂ : TensorL2 1 0 q →L[ℝ] C(Icc (0 : ℝ) T, TensorL2 1 0 q))
      (Q₁ Q₂ : TensorL2 1 0 q →L[ℝ] timeL2 (TensorH1Compl q 1 0) T),
      (∀ u : TensorL2 1 0 q,
        ∃ p : timeH1 (TensorH1Compl q 1 0 →L[ℝ] ℝ) T,
          p.toFun =ᵐ[ν] (fun t => m (pt t) (Q₁ u t)) ∧
          p.deriv =ᵐ[ν] (fun t => f (pt t) (Q₁ u t)) ∧
          p.initial = (innerSL ℝ u).comp j ∧
          (fun t => (P₁ u) (pt t)) =ᵐ[ν] (fun t => j (Q₁ u t)) ∧
          (∀ t z, J t ((P₁ u) t) (j z) = p.toFun t z)) →
      (∀ u : TensorL2 1 0 q,
        ∃ p : timeH1 (TensorH1Compl q 1 0 →L[ℝ] ℝ) T,
          p.toFun =ᵐ[ν] (fun t => m₂ (pt t) (Q₂ u t)) ∧
          p.deriv =ᵐ[ν] (fun t => f₂ (pt t) (Q₂ u t)) ∧
          p.initial = (innerSL ℝ u).comp j ∧
          (fun t => (P₂ u) (pt t)) =ᵐ[ν] (fun t => j (Q₂ u t)) ∧
          (∀ t z, J₂ t ((P₂ u) t) (j z) = p.toFun t z)) →
      P₁ = P₂ ∧ Q₁ = Q₂
 := by
  intro q g ν pt m f j J m₂ f₂ J₂ P₁ P₂ Q₁ Q₂ h₁ h₂
  have hf := native_metric_family_forms_independent q g hb hb₂ hA hA₂ hR hR₂
  have hm (t) : m t = m₂ t := (hf t).1
  have hd (t) : f t = f₂ t := (hf t).2.2.2.1
  have hJ (t) : J t = J₂ t := (hf t).2.2.2.2.2.2.1
  apply native_vector_evolution_operators_unique S hS hT hKR hKS hreg hb hA hR hSc
    P₁ P₂ Q₁ Q₂ h₁
  intro u
  obtain ⟨p, hpm, hpd, hpi, hpa, hpt⟩ := h₂ u
  refine ⟨p, ?_, ?_, hpi, hpa, ?_⟩
  · change p.toFun =ᵐ[ν] (fun t => m (pt t) (Q₂ u t))
    simpa only [hm] using hpm
  · change p.deriv =ᵐ[ν] (fun t => f (pt t) (Q₂ u t))
    simpa only [hd] using hpd
  · intro t z
    change J t ((P₂ u) t) (j z) = p.toFun t z
    rw [hJ]
    exact hpt t z


theorem native_scalar_evolution_bound_independent
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C KS : ℝ} (hT : 0 < T) (hKS : 0 ≤ KS)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
    (hSc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      |metricScalarAt (S.family.metric (c - t)) x| ≤ KS)
    {C₂ : ℝ}
    (hb₂ : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C₂) :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
    let ν := timeMeasure T
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    let m := scalarMetricFamilyMass q g hb
    let e := scalarMetricFamilyEnergy q g hb
    let j := scalarH1ToL2 q
    let J := scalarL2MetricFamilyMass q g hb
    let m₂ := scalarMetricFamilyMass q g hb₂
    let e₂ := scalarMetricFamilyEnergy q g hb₂
    let J₂ := scalarL2MetricFamilyMass q g hb₂
    ∀ (P₁ P₂ : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
        C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I M q)))
      (Q₁ Q₂ : Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
        timeL2 (TensorH1Compl q 0 0) T),
      (∀ u : Lp ℝ 2 (riemannianVolumeMeasure I M q),
        ∃ p : timeH1 (TensorH1Compl q 0 0 →L[ℝ] ℝ) T,
          p.toFun =ᵐ[ν] (fun t => m (pt t) (Q₁ u t)) ∧
          p.deriv =ᵐ[ν] (fun t => -e (pt t) (Q₁ u t)) ∧
          p.initial = (innerSL ℝ u).comp j ∧
          (fun t => (P₁ u) (pt t)) =ᵐ[ν] (fun t => j (Q₁ u t)) ∧
          (∀ t z, J t ((P₁ u) t) (j z) = p.toFun t z)) →
      (∀ u : Lp ℝ 2 (riemannianVolumeMeasure I M q),
        ∃ p : timeH1 (TensorH1Compl q 0 0 →L[ℝ] ℝ) T,
          p.toFun =ᵐ[ν] (fun t => m₂ (pt t) (Q₂ u t)) ∧
          p.deriv =ᵐ[ν] (fun t => -e₂ (pt t) (Q₂ u t)) ∧
          p.initial = (innerSL ℝ u).comp j ∧
          (fun t => (P₂ u) (pt t)) =ᵐ[ν] (fun t => j (Q₂ u t)) ∧
          (∀ t z, J₂ t ((P₂ u) t) (j z) = p.toFun t z)) →
      P₁ = P₂ ∧ Q₁ = Q₂
 := by
  intro q g ν pt m e j J m₂ e₂ J₂ P₁ P₂ Q₁ Q₂ h₁ h₂
  have hf := scalar_forms_independent q g hb hb₂
  have hm (t) : m t = m₂ t := (hf t).1
  have hd (t) : e t = e₂ t := (hf t).2.1
  have hJ (t) : J t = J₂ t := (hf t).2.2
  apply native_scalar_evolution_operators_unique S hS hT hKS hreg hb hSc P₁ P₂ Q₁ Q₂ h₁
  intro u
  obtain ⟨p, hpm, hpd, hpi, hpa, hpt⟩ := h₂ u
  refine ⟨p, ?_, ?_, hpi, hpa, ?_⟩
  · change p.toFun =ᵐ[ν] (fun t => m (pt t) (Q₂ u t))
    simpa only [hm] using hpm
  · change p.deriv =ᵐ[ν] (fun t => -e (pt t) (Q₂ u t))
    simpa only [hd] using hpd
  · intro t z
    change J t ((P₂ u) t) (j z) = p.toFun t z
    rw [hJ]
    exact hpt t z

end DifferentialGeometry.PDE.RicciFlow
