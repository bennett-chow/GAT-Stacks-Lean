/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.Truncation.Gradient
import RicciFlow.Analysis.Sobolev.CompactEnergy
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Exact layer energy and disjoint-band accounting -/
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Analysis.Sobolev
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The clipped energy is integrable and equals the actual original energy on
its open level layer. Neither threshold face is added to this energy. -/
theorem integral_energy_levelTruncation (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target (f ∘ (extChartAt I α).symm))
    (hc : HasCompactSupport f) {a b : ℝ} (hab : a ≤ b) :
    Integrable (normGradSqFun g (fun y => levelTruncation a b (f y)))
      (riemannianVolumeMeasure I M g) ∧
    (∫ x, normGradSqFun g (fun y => levelTruncation a b (f y)) x
      ∂riemannianVolumeMeasure I M g) =
      ∫ x in {x | a < f x ∧ f x < b}, normGradSqFun g f x
        ∂riemannianVolumeMeasure I M g := by
  have hi : Integrable (normGradSqFun g f) (riemannianVolumeMeasure I M g) :=
    integrable_gradient_energy_of_chart_locallyLipschitz g hf hc
  have hm : MeasurableSet {x | a < f x ∧ f x < b} :=
    ((continuous_of_chart_locallyLipschitz hf).isOpen_preimage _ isOpen_Ioo).measurableSet
  have he := ae_energy_levelTruncation g hf hab
  exact ⟨(hi.indicator hm).congr he.symm, (integral_congr_ae he).trans (integral_indicator hm)⟩

/-- A finite family of disjoint level bands uses no more than the original
Dirichlet energy. This is the finite-block estimate for dyadic truncation. -/
theorem sum_integral_energy_levelTruncation_le (g : SmoothRiemannianMetric I M)
    {f : M → ℝ}
    (hf : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target (f ∘ (extChartAt I α).symm))
    (hc : HasCompactSupport f) {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (hab : ∀ i ∈ s, a i ≤ b i)
    (hd : (↑s : Set ι).PairwiseDisjoint (fun i => Set.Ioo (a i) (b i))) :
    (∑ i ∈ s, ∫ x, normGradSqFun g (fun y => levelTruncation (a i) (b i) (f y)) x
      ∂riemannianVolumeMeasure I M g) ≤
      ∫ x, normGradSqFun g f x ∂riemannianVolumeMeasure I M g := by
  have hi : Integrable (normGradSqFun g f) (riemannianVolumeMeasure I M g) :=
    integrable_gradient_energy_of_chart_locallyLipschitz g hf hc
  have hm (i : ι) : MeasurableSet {x | a i < f x ∧ f x < b i} :=
    ((continuous_of_chart_locallyLipschitz hf).isOpen_preimage _ isOpen_Ioo).measurableSet
  have hd' : (↑s : Set ι).PairwiseDisjoint (fun i => {x | a i < f x ∧ f x < b i}) := by
    intro i hi j hj hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    exact Set.disjoint_left.mp (hd hi hj hij) hxi hxj
  calc
    _ = ∑ i ∈ s, ∫ x in {x | a i < f x ∧ f x < b i}, normGradSqFun g f x
        ∂riemannianVolumeMeasure I M g := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (integral_energy_levelTruncation g hf hc (hab i hi)).2
    _ = ∫ x in ⋃ i ∈ s, {x | a i < f x ∧ f x < b i}, normGradSqFun g f x
        ∂riemannianVolumeMeasure I M g :=
      (integral_biUnion_finset s (fun i _ => hm i) hd' (fun _ _ => hi.integrableOn)).symm
    _ ≤ _ := setIntegral_le_integral hi (Eventually.of_forall (normGradSqFun_nonneg g f))

end RicciFlow.Analysis.Sobolev
