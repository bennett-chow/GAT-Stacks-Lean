/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelEntropyEvolution
import RicciFlow.Analysis.Heat.Evolving.KernelHarnackMonotonicity
import RicciFlow.Analysis.Entropy.SlicePerelmanWeighted

/-!
# The original same-kernel weighted Perelman identities

Mass conservation, the signed entropy derivative, the mixed Laplacian term and
monotonicity are proved for the actual same kernel, canonical potential and
actual evolving volume. No terminal entropy limit or Harnack sign is an input.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Entropy
open scoped ContDiff Topology Manifold
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The original exact weighted v identity retains the mixed Laplacian term
and never divides by the signed conserved test mass. -/
theorem harnackPairing_eq_entropy_deriv {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b T s₀ τ : ℝ} (hreg : Ioo a b ⊆ D.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hT : T ≤ b) (hs : s₀ ∈ Ico a T) (hτ : τ ∈ Ioo 0 (T - s₀))
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (p : M) :
    harnackPairing S K p T s₀ φ τ =
      τ * deriv (entropyPairing S.base.metric K p T s₀ φ) τ +
      entropyPairing S.base.metric K p T s₀ φ τ -
      (Module.finrank ℝ E : ℝ) / 2 * kernelEvolution S.base.metric K s₀ φ T p -
      2 * τ * laplacianPairing S.base.metric K p T s₀ φ τ := by
  have hτa : τ ∈ Ioc 0 (T - a) := ⟨hτ.1, by linarith [hτ.2, hs.1]⟩
  have hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ (terminalDensity K p T τ) :=
    (terminalDensity_contMDiffOn hK.smooth hT p).comp_contMDiff
      (contMDiff_const.prodMk contMDiff_id) (fun y => ⟨hτa, mem_univ y⟩)
  have hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ (kernelEvolution S.base.metric K s₀ φ (T - τ)) :=
    (hK.smoothInitial s₀ ⟨hs.1, hs.2.trans_le hT⟩ φ hφ).comp_contMDiff
      (contMDiff_const.prodMk contMDiff_id)
      (fun y => ⟨⟨by linarith [hτ.2], by linarith [hτ.1]⟩, mem_univ y⟩)
  have he := integral_slicePerelmanV_mul (S.base.metric (T - τ)) hu
    (terminalDensity_pos hK hT hτa p) hh hτ.1
  have hm := terminalDensity_heat_mass hK hT hs ⟨hτ.1, hτ.2.le⟩ hφ.continuous p
  rw [(entropyPairing_hasDerivAt S hS hreg hg hK hT hs hτ hφ p).deriv]
  unfold harnackPairing
  rw [terminalV_eq_slicePerelmanV]
  erw [he]
  erw [hm]
  dsimp only [entropyPairing, laplacianPairing, terminalPotential, sliceLaplacian, sliceVolume,
    SolutionOn.scalar, SolutionFamily.scalar]
  field_simp [hτ.1.ne']
  ring

/-- Every field of the exact original weighted-identity contract follows from
the original full kernel and local Ricci geometry; no analytic output is added
as a hypothesis. -/
theorem closed_weighted_identities {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} (hreg : Ioo a b ⊆ D.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K) :
    ClosedWeightedIdentities S K a b := by
  intro T hT p s₀ hs φ hφ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro τ hτ
    exact terminalDensity_heat_mass hK hT.2 hs hτ hφ.continuous p
  · intro τ hτ
    exact entropyPairing_hasDerivAt S hS hreg hg hK hT.2 hs hτ hφ p
  · intro τ hτ
    exact harnackPairing_eq_entropy_deriv S hS hreg hg hK hT.2 hs hτ hφ p
  · intro hφpos
    exact harnackPairing_antitoneOn S hS hreg hg hK hT.2 hs hφ hφpos p

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
