/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.TerminalDensityConsumer
import RicciFlow.Analysis.Entropy.PotentialRegularity
import RicciFlow.Analysis.Entropy.SlicePerelmanRegularity
import RicciFlow.Geometry.Metric.Family.EndpointRegularity

/-!
# The same kernel's actual potential and Perelman density through endpoints

These statements need no Ricci equation and no sign conclusion for Perelman v.
The actual canonical density and potential are smooth at every positive time
age, including the original earliest time face, in arbitrary normed models.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Entropy RicciFlow.Geometry.Metric.Family
open scoped ContDiff Topology Manifold
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The original flow-based Perelman v is exactly the actual canonical slice
density of the same kernel. This identity needs no Ricci equation. -/
theorem terminalV_eq_slicePerelmanV {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (K : KernelFunction M) (p : M) (T τ : ℝ) :
    terminalV S K p T τ =
      slicePerelmanV (S.base.metric (T - τ)) (terminalDensity K p T τ) τ :=
  (slicePerelmanV_eq_perelmanV (reverseFamily (flowG S) T)
    (terminalDensity K p T) τ rfl).symm

variable [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The canonical normalized potential is jointly smooth on the exact original
positive-age interval, including its oldest time face. -/
theorem terminalPotential_contMDiffOn
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hT : T ≤ b) (p : M) (n : ℕ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (terminalPotential n K p T)) (Ioc 0 (T - a) ×ˢ univ) :=
  contMDiffOn_perelmanPotential_of_time_parameter
    (terminalDensity_contMDiffOn hK.smooth hT p)
    (fun _ hτ y => terminalDensity_pos hK hT hτ p y) contDiffOn_id (fun _ hτ => hτ.1) n

variable [I.Boundaryless]

/-- The actual Perelman density of the same kernel is jointly smooth in the
original forward variables, through the original initial time face. -/
theorem terminalV_forward_contMDiffOn {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) {a b T : ℝ}
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hT : T ≤ b) (p : M) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => terminalV S K p T (T - q.1) q.2) (Ico a T ×ˢ univ) := by
  have hg' : LocallySmoothOn S.base.metric (Icc a b) := hg
  have hgm := hg'.contMDiffOn.mono
    (show Ico a T ×ˢ (univ : Set M) ⊆ Icc a b ×ˢ univ from
      fun q hq => ⟨⟨hq.1.1, hq.1.2.le.trans hT⟩, hq.2⟩)
  have hh := contMDiffOn_slicePerelmanV (u := fun t y => K p T y t) hgm
    (hK.smooth.contMDiffOn_fixed_pole hT p)
    (fun t ht y => hK.positive t T ht.1 ht.2 hT p y) (fun _ ht => ht.2)
  apply hh.congr
  intro q _
  rw [terminalV_eq_slicePerelmanV]
  change slicePerelmanV (S.base.metric (T - (T - q.1)))
    (fun y => K p T y (T - (T - q.1))) (T - q.1) q.2 = _
  simp only [sub_sub_cancel]

/-- Time reversal retains the exact positive-age slab and its closed oldest
face for the actual Perelman density of the same kernel. -/
theorem terminalV_contMDiffOn {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) {a b T : ℝ}
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hT : T ≤ b) (p : M) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (terminalV S K p T)) (Ioc 0 (T - a) ×ˢ univ) := by
  have hm : MapsTo (fun q : ℝ × M => (T - q.1, q.2))
      (Ioc 0 (T - a) ×ˢ univ) (Ico a T ×ˢ univ) :=
    fun q hq => ⟨⟨by linarith [hq.1.2], by linarith [hq.1.1]⟩, hq.2⟩
  have hh := (terminalV_forward_contMDiffOn S hg hK hT p).comp
    ((contMDiffOn_const.sub contMDiffOn_fst).prodMk contMDiffOn_snd) hm
  simpa only [Function.comp_def, Function.uncurry, sub_sub_cancel] using! hh

/-- Multiplication by any continuous test gives a genuinely integrable actual
Perelman pairing at every original positive age, including the oldest face. -/
theorem terminalV_mul_integrable {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) {a b T τ : ℝ}
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hT : T ≤ b) (p : M) (hτ : τ ∈ Ioc 0 (T - a))
    {φ : M → ℝ} (hφ : Continuous φ) :
    Integrable (fun y => terminalV S K p T τ y * φ y) (sliceVolume S.base.metric (T - τ)) := by
  let : IsFiniteMeasure (sliceVolume S.base.metric (T - τ)) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (S.base.metric (T - τ))
  have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (terminalV S K p T τ) :=
    (terminalV_contMDiffOn S hg hK hT p).comp_contMDiff
      (contMDiff_const.prodMk contMDiff_id) (fun y => ⟨hτ, mem_univ y⟩)
  exact (hs.continuous.mul hφ).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
