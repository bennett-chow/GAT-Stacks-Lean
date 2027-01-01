/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.FixedPolePairingLimits

/-!
# Both endpoint limits in signed parametrix comparison

The earlier endpoint uses the signed approximate identity and its absolute
mass bound. The later endpoint uses the original heat kernel's mass and weak
earlier law. Joint continuity of the moving tests is derived from the exact
original kernel smoothness contract in the general normed model.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory
open scoped ContDiff Topology Manifold
open DifferentialGeometry
open RicciFlow.Analysis.Integration.Measure
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The signed parametrix pairing tends to the original kernel at its earlier
endpoint. Only smoothness of that kernel is needed for this endpoint. -/
theorem signed_parametrix_pairing_tendsto_initial
    {g : ℝ → SmoothRiemannianMetric I M} {K P : KernelFunction M} {a b s t : ℝ}
    (hK : KernelSmoothOn (I := I) K a b) (hP : SignedApproximateIdentity g P a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (x y : M) :
    Tendsto (fun r => ∫ z, K x t z r * P z r y s ∂sliceVolume g r)
      (𝓝[Ioo s t] s) (𝓝 (K x t y s)) := by
  exact fixedPole_pairing_tendsto_initial hK
    (hP.fixedPole ⟨has, hst.trans_le htb⟩ y) has hst htb x

/-- The pairing tends to the signed parametrix at its later endpoint. Its
smoothness is used, but no sign or approximate-identity assumption on it is
needed for this endpoint. -/
theorem kernel_parametrix_pairing_tendsto_terminal
    {g : ℝ → SmoothRiemannianMetric I M} {K P : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hP : KernelSmoothOn (I := I) P a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (x y : M) :
    Tendsto (fun r => ∫ z, K x t z r * P z r y s ∂sliceVolume g r)
      (𝓝[Ioo s t] t) (𝓝 (P x t y s)) := by
  exact fixedPole_pairing_tendsto_terminal (u := fun r z => P z r y s) hK
    (hP.contMDiffOn_fixed_earlier_pole has y).continuousOn has hst htb x

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
