/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.VectorH1Evolution
import RicciFlow.Geometry.Flow.RicciFlow.ReversedScalarEvolution

/-! # Uniqueness of native continuous and H1 evolution operators -/
noncomputable section
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem native_vector_evolution_operators_unique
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
      |metricScalarAt (S.family.metric (c - t)) x| ≤ KS) :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
    let ν := timeMeasure T
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    let m := vectorMetricFamilyMass q g hb hA
    let f := vectorMetricFamilyFlux q g hb hA hR
    let j := TensorH1ComplToTensorL2 q 1 0
    let J := vectorL2FamilyMass q g hb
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
          p.toFun =ᵐ[ν] (fun t => m (pt t) (Q₂ u t)) ∧
          p.deriv =ᵐ[ν] (fun t => f (pt t) (Q₂ u t)) ∧
          p.initial = (innerSL ℝ u).comp j ∧
          (fun t => (P₂ u) (pt t)) =ᵐ[ν] (fun t => j (Q₂ u t)) ∧
          (∀ t z, J t ((P₂ u) t) (j z) = p.toFun t z)) →
      P₁ = P₂ ∧ Q₁ = Q₂ := by
  intro q g ν pt m f j J P₁ P₂ Q₁ Q₂ h₁ h₂
  have hp (u : TensorL2 1 0 q) : P₁ u = P₂ u := by
    obtain ⟨p₁, hm₁, hd₁, hi₁, _ha₁, ht₁⟩ := h₁ u
    obtain ⟨p₂, hm₂, hd₂, hi₂, _ha₂, ht₂⟩ := h₂ u
    have he := native_vector_mass_trace_unique S hS hT hKR hKS hreg hb hA hR hSc
      (Q₁ u) (Q₂ u) p₁ p₂ hm₁ hm₂ hd₁ hd₂ (hi₁.trans hi₂.symm)
      (P₁ u) (P₂ u) (P₁ u).continuous (P₂ u).continuous ht₁ ht₂
    exact DFunLike.ext' he
  refine ⟨ContinuousLinearMap.ext hp, ContinuousLinearMap.ext fun u => ?_⟩
  obtain ⟨_p₁, _hm₁, _hd₁, _hi₁, ha₁, _ht₁⟩ := h₁ u
  obtain ⟨_p₂, _hm₂, _hd₂, _hi₂, ha₂, _ht₂⟩ := h₂ u
  apply Lp.ext
  filter_upwards [ha₁, ha₂] with t h₁t h₂t
  apply vectorH1ToTensorL2_injective q
  exact h₁t.symm.trans ((congrArg (fun f => f (pt t)) (hp u)).trans h₂t)


theorem native_scalar_evolution_operators_unique
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C KS : ℝ} (hT : 0 < T) (hKS : 0 ≤ KS)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
    (hSc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      |metricScalarAt (S.family.metric (c - t)) x| ≤ KS) :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
    let ν := timeMeasure T
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    let m := scalarMetricFamilyMass q g hb
    let e := scalarMetricFamilyEnergy q g hb
    let j := scalarH1ToL2 q
    let J := scalarL2MetricFamilyMass q g hb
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
          p.toFun =ᵐ[ν] (fun t => m (pt t) (Q₂ u t)) ∧
          p.deriv =ᵐ[ν] (fun t => -e (pt t) (Q₂ u t)) ∧
          p.initial = (innerSL ℝ u).comp j ∧
          (fun t => (P₂ u) (pt t)) =ᵐ[ν] (fun t => j (Q₂ u t)) ∧
          (∀ t z, J t ((P₂ u) t) (j z) = p.toFun t z)) →
      P₁ = P₂ ∧ Q₁ = Q₂ := by
  intro q g ν pt m e j J P₁ P₂ Q₁ Q₂ h₁ h₂
  have hp (u : Lp ℝ 2 (riemannianVolumeMeasure I M q)) : P₁ u = P₂ u := by
    obtain ⟨p₁, hm₁, hd₁, hi₁, _ha₁, ht₁⟩ := h₁ u
    obtain ⟨p₂, hm₂, hd₂, hi₂, _ha₂, ht₂⟩ := h₂ u
    have he := native_reversed_scalar_mass_trace_unique S hS hT hKS hreg hb hSc
      (Q₁ u) (Q₂ u) p₁ p₂ hm₁ hm₂ hd₁ hd₂ (hi₁.trans hi₂.symm)
      (P₁ u) (P₂ u) (P₁ u).continuous (P₂ u).continuous ht₁ ht₂
    exact DFunLike.ext' he
  refine ⟨ContinuousLinearMap.ext hp, ContinuousLinearMap.ext fun u => ?_⟩
  obtain ⟨_p₁, _hm₁, _hd₁, _hi₁, ha₁, _ht₁⟩ := h₁ u
  obtain ⟨_p₂, _hm₂, _hd₂, _hi₂, ha₂, _ht₂⟩ := h₂ u
  apply Lp.ext
  filter_upwards [ha₁, ha₂] with t h₁t h₂t
  apply scalarH1ToL2_injective q
  exact h₁t.symm.trans ((congrArg (fun f => f (pt t)) (hp u)).trans h₂t)

end DifferentialGeometry.PDE.RicciFlow
