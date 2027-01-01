/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeakToStrong
import RicciFlow.Bamler.Structure.StrongSplitting
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic

/-! # Weak-to-strong existence for the canonical Ricci flow solution

The actual Ricci flow equation supplies the super-Ricci inequality in
the general construction. This is the existence conclusion of Bamler III,
arXiv:2009.03243v2, `Prop_weak_splitting_map_to_splitting_map`.
The uniform-in-time approximation clause remains a separate obstruction.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

/-- An actual weak splitting map for a compact Ricci flow produces
a strong splitting map at every positive radius and target tolerance,
with the same universal tolerance as the super-Ricci construction. -/
theorem exists_strongSplittingMap_of_weak_ricciFlow
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T ε δ r : ℝ} {k : ℕ}
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hε : 0 < ε) (hδ : 0 < δ) (hr : 0 < r)
    (hsmall : δ ≤ weakToStrongSplittingThreshold ε)
    {p : M} {y : Fin k → ℝ → M → ℝ}
    (hy : IsWeakSplittingMap S.base.metric K T δ r p y) :
    ∃ v : Fin k → ℝ → M → ℝ, IsStrongSplittingMap S.base.metric K T ε r p v := by
  apply exists_strongSplittingMap_of_weak hK hg ha hTb hε hδ hr hsmall _ hy
  intro q hq x V
  have hh := metricDerivAt S hS ⟨q, hflow ⟨ha.trans_lt hq.1, hq.2.trans_le hTb⟩⟩ x V V
  change HasDerivAt _ (-2 * metricRicciAt (S.base.metric q) x (vec2 V V)) q at hh
  simpa only [SolutionOn.family_metric,
    DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor] using hh.deriv.ge

/-- The existence conversion at the signed-dimensional point predicate,
for use in quantitative strata and the static k-1 convention. -/
theorem IsWeaklySplit.isStronglySplit_ricciFlow
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T ε δ r : ℝ} {k : ℤ} {p : M}
    (hy : IsWeaklySplit S.base.metric K T δ r p k)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hε : 0 < ε) (hδ : 0 < δ) (hr : 0 < r)
    (hsmall : δ ≤ weakToStrongSplittingThreshold ε) :
    IsStronglySplit S.base.metric K T ε r p k := by
  obtain ⟨y, hy⟩ := hy
  exact exists_strongSplittingMap_of_weak_ricciFlow hS hK hg hflow ha hTb hε hδ hr hsmall hy

end RicciFlow.Bamler.Structure
