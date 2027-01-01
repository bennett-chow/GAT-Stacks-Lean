/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.FiniteParametrixComparison
import RicciFlow.Analysis.Heat.Evolving.FixedPoleDuhamel

/-!
# Signed Duhamel comparison for an arbitrary integrable real power

The actual signed residual may have any real exponent greater than minus
one. The exact caller-supplied coefficient is retained at both endpoints.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory
open scoped ContDiff Topology Manifold
open DifferentialGeometry
open RicciFlow.Analysis.Integration.Integral
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual signed Duhamel comparison for every real residual exponent
strictly greater than minus one. Both endpoint limits, genuine spatial
and time integrability, the negative sign and the exact coefficient follow. -/
theorem signedDuhamel_of_realPowerBound
    {g : ℝ → SmoothRiemannianMetric I M} {K P : KernelFunction M}
    {a b A h₀ α : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b) (hK : IsEvolvingHeatKernel g a b K)
    (hP : KernelSmoothOn (I := I) P a b) (hδ : SignedApproximateIdentity g P a b)
    (hα : -1 < α)
    (hR : ∀ s t : ℝ, a ≤ s → s < t → t ≤ b → t - s ≤ h₀ → ∀ x y : M,
      |forwardResidual g P b x t y s| ≤ A * (t - s) ^ α) :
    ∀ s t : ℝ, a ≤ s → s < t → t ≤ b → t - s ≤ h₀ → ∀ x y : M,
      (∀ r ∈ Ioo s t, Integrable
        (fun z => K x t z r * forwardResidual g P b z r y s) (sliceVolume g r)) ∧
      IntegrableOn (fun r => ∫ z, K x t z r * forwardResidual g P b z r y s
        ∂sliceVolume g r) (Ioo s t) ∧
      K x t y s - P x t y s =
        -(∫ r in Ioo s t, ∫ z, K x t z r * forwardResidual g P b z r y s ∂sliceVolume g r) ∧
      |K x t y s - P x t y s| ≤ A / (α + 1) * (t - s) ^ (α + 1) := by
  intro s t has hst htb hcap x y
  exact fixedPole_signedDuhamel_of_realPowerBound (u := fun r z => P z r y s) hg hK
    (hP.contMDiffOn_fixed_earlier_pole has y)
    (hδ.fixedPole ⟨has, hst.trans_le htb⟩ y) has hα
    (fun r hsr hrb hcap z => hR s r has hsr hrb hcap z y) t hst htb hcap x

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
