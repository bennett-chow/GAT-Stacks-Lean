/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.ChartJetParameter

/-! # Continuous spatial derivatives with an independent time parameter -/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
namespace ChartedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- Actual spatial coordinate derivatives through order `m` are jointly
continuous with time. This condition contains no mixed time-space derivatives. -/
def HasContinuousSpatialJets (I : ModelWithCorners ℝ E H) (m : ℕ)
    (J : Set ℝ) (u : ℝ → M → ℝ) : Prop :=
  ∀ p : M, ∀ k ≤ m, ContinuousOn
    (fun z : ℝ × E => iteratedFDeriv ℝ k
      (fun y => u z.1 ((extChartAt I p).symm y)) z.2)
    (J ×ˢ (extChartAt I p).target)

/-- Restriction in time preserves exactly the same actual spatial jets. -/
theorem HasContinuousSpatialJets.mono {m : ℕ} {J J' : Set ℝ} {u : ℝ → M → ℝ}
    (h : HasContinuousSpatialJets I m J u) (hsub : J' ⊆ J) :
    HasContinuousSpatialJets I m J' u :=
  fun p k hk => (h p k hk).mono (Set.prod_mono hsub Subset.rfl)

variable [I.Boundaryless] [IsManifold I ∞ M]

/-- Original coordinate derivative continuity gives continuous finite
observations on every actual compact chart core. -/
theorem HasContinuousSpatialJets.continuousOn_finiteChartJetFamily
    {m : ℕ} {J : Set ℝ} {u : ℝ → M → ℝ}
    (h : HasContinuousSpatialJets I m J u)
    {ι : Type*} (K : ι → CompactPreferredChartCore I M)
    (hu : ∀ t ∈ J, ContMDiff I 𝓘(ℝ, ℝ) m (u t)) :
    ContinuousOn (finiteChartJetFamily K m J u hu) J := by
  apply ChartedSpace.continuousOn_finiteChartJetFamily K m J u hu
  intro i k hk
  exact (h (K i).center k hk).comp
    (continuousOn_fst.prodMk (continuous_subtype_val.comp_continuousOn continuousOn_snd))
    (fun p hp => ⟨hp.1, (K i).subset_target p.2.property⟩)

end ChartedSpace
