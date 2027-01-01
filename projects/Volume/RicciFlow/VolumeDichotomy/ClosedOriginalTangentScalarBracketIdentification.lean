/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketDistinguished
import RicciFlow.VolumeDichotomy.ClosedOriginalAllPoleAtlasMass

/-! # The distinguished terminal Nash normalization on the actual original rows

The existing full-mass atlas producer supplies the required atlas. Its closed
regularity inputs remain explicit, with no substitute regular pole at time zero.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry Bamler Bamler.MetricFlowPair Bamler.SmoothFlow
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- The actual source unit Nash limit is the unit-age mean of the given
tangent's distinguished potential minus n/2. The full-mass original atlas and
all compact moment limits are constructed using the displayed closed regularity
inputs; global L2 integrability and its numerical bound are conclusions. -/
theorem unitNashAnchor_limit_eq_distinguished_mean
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (hpole : Q.HasSingletonSlice 0)
    (hH : Q.flow.IsHConcentrated (bamlerHn 4))
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    {W : ℝ} (hW : Tendsto P.unitNashAnchor atTop (𝓝 W)) :
    let τ : Q.times := ⟨-1, full.ge (by norm_num)⟩
    let μ := (Q.conjugate.probability τ : Measure (Q.flow.Slice τ))
    let F := distinguishedUnitPotential (Module.finrank ℝ E) full
    MemLp F 2 μ ∧ W = (∫ y, F y ∂μ) - (Module.finrank ℝ E : ℝ) / 2 ∧
      (∫ y, F y ^ 2 ∂μ) ≤ 2 * (Module.finrank ℝ E : ℝ) +
        (|L| + (Module.finrank ℝ E : ℝ) / 2) ^ 2 := by
  obtain ⟨σ,hσ,ι,_,K,_,_,_,mass⟩ :=
    P.exists_original_atlas_of_full_mass_for_every_later_pole hdim full hpole hH h17 hthree
  let j := {i : ι // (-1 : ℝ) ∈ interior (K i).lim.times}
  exact P.unitNashAnchor_limit_eq_distinguished_mean_on_original_atlas full (hdim.symm ▸ hH)
    hW σ hσ (fun i : j => K i.val) (fun i => i.property) (mass ⟨-1, by norm_num⟩).1

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
