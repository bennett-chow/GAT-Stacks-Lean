/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.LocalCoefficientDirichlet
import DifferentialGeometry.Analysis.Elliptic.MetricExtension
import DifferentialGeometry.Analysis.Integration.Lp.Compact

/-! Actual Poisson Dirichlet solutions for the metric's own chart coefficients. -/
noncomputable section
open MeasureTheory Set Filter Manifold
open scoped ENNReal ContDiff Manifold Topology
namespace DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DeGiorgi
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless]
local notation "V" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- On each relatively compact chart domain, the actual weighted inverse metric
admits a smooth scalar-forcing solution with the prescribed canonical H01 trace.
The forcing sign gives div(rho g inverse grad v)=delta rho. -/
theorem exists_chart_poisson_dirichlet
    (hd : 2 ≤ Module.finrank ℝ E) (g : SmoothRiemannianMetric I M) (a : M)
    {Ω : Set V} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩT : closure Ω ⊆ chartTargetEuclid (I := I) a) (δ : ℝ)
    {u₀ : V → ℝ} (hu₀ : MemW1p 2 u₀ Ω) :
    ∃ v : V → ℝ, MemW1p 2 v Ω ∧ MemH01 (fun x => v x - u₀ x) Ω ∧
      ContDiffOn ℝ ∞ v Ω ∧
      HasWeakDiv (fun y => δ * densityOnEuclid g a y)
        (fun y => matMulE (fun i j => weightedInvGramOnEuclid g a i j y)
          (smoothGradField v y)) Ω ∧
      ∀ y ∈ Ω, (∑ i : Fin (Module.finrank ℝ E), fderiv ℝ
        (fun z => (matMulE (fun j k => weightedInvGramOnEuclid g a j k z)
          (smoothGradField v z)) i) y (EuclideanSpace.single i 1)) =
            δ * densityOnEuclid g a y := by
  let f : V → ℝ := fun y => -(δ * densityOnEuclid g a y)
  have hfc : ContinuousOn f (closure Ω) :=
    (continuousOn_const.mul ((densityOnEuclid_contDiffOn g a).continuousOn.mono hΩT)).neg
  have hf : MemLp f 2 (volume.restrict Ω) :=
    (hfc.memLp_restrict_compact hΩc 2).mono_measure (Measure.restrict_mono subset_closure le_rfl)
  have hfs : ContDiffOn ℝ ∞ f Ω :=
    (contDiffOn_const.mul ((densityOnEuclid_contDiffOn g a).mono
      (subset_closure.trans hΩT))).neg
  obtain ⟨v, hv, ht, hs, hdiv, hclassical⟩ :=
    exists_local_coefficient_dirichlet hd hΩ hΩc (chartTargetEuclid_isOpen a)
      hΩT (fun y i j => weightedInvGramOnEuclid g a i j y)
      (fun i j => weightedInvGramOnEuclid_contDiffOn g a i j)
      (fun y hy => weightedInvGramOnEuclid_posDef g a hy) hu₀ hf hfs
  exact ⟨v, hv, ht, hs, by simpa only [f, neg_neg] using hdiv,
    by simpa only [f, neg_neg] using hclassical⟩
end DifferentialGeometry.Analysis.Laplacian.MetricExtension
