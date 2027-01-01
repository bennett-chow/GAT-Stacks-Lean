/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalHeatPotentialClassical
import RicciFlow.Analysis.Manifold.ChartJetEvaluation
import RicciFlow.Analysis.Calculus.ClosedIntervalDerivative

/-!
# Genuine pointwise Duhamel derivatives of actual heat potentials

Continuous linear evaluation of the actual finite chart observations transports
the established classical potential theorem to scalar values on the original
manifold. The one-sided closed-slab endpoint derivatives are retained exactly.
-/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold MeasureTheory Filter ChartedSpace
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open RicciFlow.Analysis.Integration RicciFlow.Geometry.Operator RicciFlow.Analysis.Calculus
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
attribute [local instance] MeasureTheory.Measure.Subtype.measureSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- The actual scalar potential has the genuine pointwise Duhamel derivative
within the original closed time slab, with its actual finite spatial regularity. -/
theorem NormalParametrixAtlas.heatPotential_pointwise_duhamel
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ : Set ℝ} (hJ₀ : IsOpen J₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    {J : Set ℝ} (hJ : IsOpen J) (hJJ₀ : J ⊆ J₀)
    (d : NormalParametrixAtlas b g Q J₀ J) (N m : ℕ) (hN : 1 ≤ N) {a z : ℝ}
    (haz : a < z) (hKJ : Icc a z ⊆ J) (f : ℝ → M → ℝ)
    (hf : ∀ r ∈ Icc a z, ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ) (f r))
    (hc : Continuous (fun r : Icc a z => finiteChartJetObservation d.cores (m + 2)
      (f r.val) (hf r.val r.property))) :
    (∀ t ∈ Icc a z, ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ)
        (d.heatPotential b g Q N a t f)) ∧
      ∀ t ∈ Icc a z, ∀ x : M,
        HasDerivWithinAt (fun r => d.heatPotential b g Q N a r f x)
          (f t x + laplacianSubPotential (g t) (Q t) (d.heatPotential b g Q N a t f) x +
            d.residualPotential b g Q N a t f x) (Icc a z) t := by
  obtain ⟨hV, _, hR, _, _, hd⟩ :=
    d.heatPotential_C1_duhamel b g hJ₀ hg Q hQ hJ hJJ₀ N m hN haz hKJ f hf hc
  refine ⟨hV, ?_⟩
  intro t ht x
  exact hasDerivWithinAt_of_finiteChartJetFamily d.cores d.cover m (Icc a z)
    (fun r => d.heatPotential b g Q N a r f) (fun r hr => (hV r hr).of_le (by simp))
    _ (hR t ht) ht (hd t ht) x

end HeatParametrix
