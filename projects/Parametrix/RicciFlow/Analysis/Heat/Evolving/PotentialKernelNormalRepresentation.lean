/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalPotentialKernelCore
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelDensityCongr
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelCoreCongr

/-! # Exact representation of every classical core by a supplied normal construction -/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open ChartedSpace MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
namespace RicciFlow.Analysis.Heat.Evolving
open HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g

/-- Equality of the original coefficients on the closed slab identifies every
classical core evolution with the actual supplied normal construction, including
the identity on the time diagonal. No off-slab density equality is required. -/
theorem IsClassicalPotentialKernelCore.eq_normal_solution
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
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    {g₀ : ℝ → SmoothRiemannianMetric I M} {Q₀ : ℝ → M → ℝ} {K : KernelFunction M}
    (hK : IsClassicalPotentialKernelCore g₀ Q₀ a z K)
    (heG : ∀ t ∈ Icc a z, g t = g₀ t) (heQ : ∀ t ∈ Icc a z, Q t = Q₀ t)
    {s t : ℝ} (hs : s ∈ Icc a z) (ht : t ∈ Icc s z)
    (φ : M → ℝ) (hφ : Continuous φ) :
    kernelEvolution g₀ K s φ t = d.continuousDataSolution b q₀ g Q N a z s t φ := by
  let K₀ := d.kernelFunction b q₀ g Q N a z
  have hK₀ : IsClassicalPotentialKernelCore g₀ Q₀ a z K₀ :=
    (d.kernelFunction_potential_core b q₀ g hJ₀ hJ hg Q hQ hN hKJ hJJ₀).congr_coefficients
      (fun r hr => (heG r hr).symm) (fun r hr => (heQ r hr).symm)
  rw [← kernelEvolution_congr_density g₀ (hK.unique hK₀) hs.1 ht.1 ht.2 φ,
    ← kernelEvolution_congr_metric (heG s hs) K₀ φ]
  funext x
  exact d.kernelEvolution_eq_solution b q₀ g hJ₀ hJ hg Q hQ
    (lt_trans (by norm_num) hN) hKJ hJJ₀ hs ht φ hφ x

end RicciFlow.Analysis.Heat.Evolving
