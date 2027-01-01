/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.NashContinuity
import RicciFlow.Bamler.Entropy.Signs
import RicciFlow.Analysis.Calculus.DiniAtZero

/-! # Uniform small-time entropy on one fixed closed Ricci flow

Joint positive-gap continuity and scale monotonicity upgrade the checked
pointwise limit by Dini's theorem. The metric family is fixed; no constants
uniform over an uncontrolled sequence of flows are asserted. The arbitrary
metric-family version of the entropy-limit blueprint remains a separate task.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving
open scoped Topology Manifold ContDiff

namespace RicciFlow.Bamler.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- Uniform small-time Nash entropy on a compact set of poles and a closed
later-time window of one fixed actual Ricci flow, including its final slice. -/
theorem tendstoUniformlyOn_pointedNashEntropy_zero_of_ricciFlow
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b c : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hac : a < c) (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    {A : Set M} (hA : IsCompact A) :
    TendstoUniformlyOn
      (fun τ (p : ℝ × M) => pointedNashEntropy S.family.metric K (p.1 - τ) p.1 p.2)
      (fun _ => 0) (𝓝[Ioc (0 : ℝ) (c - a)] 0) (Icc c b ×ˢ A) := by
  have hτp (p : ℝ × M) (hp : p ∈ Icc c b ×ˢ A) :
      Ioc (0 : ℝ) (c - a) ⊆ Ioc (0 : ℝ) (p.1 - a) :=
    Ioc_subset_Ioc_right (sub_le_sub_right hp.1.1 a)
  apply RicciFlow.Analysis.tendstoUniformlyOn_zero_of_antitoneOn_nonpos
    (isCompact_Icc.prod hA) (sub_pos.mpr hac)
  · intro τ hτ
    exact (pointedNashEntropy_continuousOn_pole_time hK hg hτ.1 hτ.2).mono
      (Set.prod_mono Subset.rfl (subset_univ A))
  · intro p hp
    exact (pointedNashEntropy_antitoneOn_scale S hS hK hg hp.1.2
      (fun r hr => hflow ⟨hr.1, hr.2.trans_le hp.1.2⟩)
      (fun r hr => hcarrier ⟨hr.1, hr.2.trans hp.1.2⟩)
      (Nat.pos_of_ne_zero (NeZero.ne _)) p.2).mono (hτp p hp)
  · intro τ hτ p hp
    exact pointedNashEntropy_nonpos S hS hK hg hp.1.2
      (fun r hr => hflow ⟨hr.1, hr.2.trans_le hp.1.2⟩)
      (fun r hr => hcarrier ⟨hr.1, hr.2.trans hp.1.2⟩) (hτp p hp hτ) p.2
  · intro p hp
    exact (tendsto_pointedNashEntropy_zero hK hg ⟨hac.trans_le hp.1.1, hp.1.2⟩ p.2).mono_left
      (nhdsWithin_mono 0 (hτp p hp))

end RicciFlow.Bamler.Entropy
