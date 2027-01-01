/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelUniformDiagonal
import RicciFlow.Analysis.Heat.Evolving.NormalPotentialKernelCore

/-!
# Full classical conclusions for the actual corrected parametrix kernel

The actual P_N plus correction density retains its original coefficients,
reference measure and truncation. All full kernel fields and both uniform
spatial approximate identities hold for that same density.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped ContDiff Topology Manifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Parabolic RicciFlow.Analysis.Heat.Evolving
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M] [NeZero (Module.finrank ℝ E)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The genuine corrected parametrix density has the full potential-kernel
contract and both spatial approximate identities uniformly over all endpoint
times and remaining poles. No kernel law is assumed for this density. -/
theorem NormalParametrixAtlas.kernelFunction_full_potential_with_uniform_diagonal
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (q₀ : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g Q J₀ J) {N : ℕ}
    (hN : (2 : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    {a z : ℝ} (haz : a < z) (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀) :
    IsEvolvingPotentialKernel g Q a z (d.kernelFunction b q₀ g Q N a z) ∧
    ∀ φ : M → ℝ, Continuous φ → ∀ ε > 0, ∃ δ > 0,
      ∀ s t, a ≤ s → s < t → t ≤ z → t - s < δ →
        (∀ x, dist (∫ y, d.kernelFunction b q₀ g Q N a z x t y s * φ y ∂sliceVolume g s)
          (φ x) < ε) ∧
        (∀ y, dist (∫ x, d.kernelFunction b q₀ g Q N a z x t y s * φ x ∂sliceVolume g t)
          (φ y) < ε) := by
  have hgl : MetricFamilyLocallySmoothOn g a z := by
    intro p hp
    exact ⟨J₀ ×ˢ univ, (hJ₀.prod isOpen_univ).mem_nhds
      ⟨hJJ₀ (hKJ hp.1), hp.2⟩, fun q => (g q.1).inner q.2, hg, fun _ _ _ => rfl⟩
  have hql : PotentialLocallySmoothOn (I := I) Q a z := by
    intro p hp
    exact ⟨J₀ ×ˢ univ, (hJ₀.prod isOpen_univ).mem_nhds
      ⟨hJJ₀ (hKJ hp.1), hp.2⟩, Function.uncurry Q, hQ, fun _ _ _ => rfl⟩
  have hc := d.kernelFunction_potential_core b q₀ g hJ₀ hJ hg Q hQ hN hKJ hJJ₀
  have hf := hc.isEvolvingPotentialKernel haz hgl hql
  exact ⟨hf, fun φ hφ => hf.uniform_diagonal haz hgl hql φ hφ⟩

end HeatParametrix
