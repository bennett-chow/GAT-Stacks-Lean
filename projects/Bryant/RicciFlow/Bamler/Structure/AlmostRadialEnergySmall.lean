/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostRadialEnergyQuantitative
import RicciFlow.Bamler.Structure.AlmostRadialEnergyParameters

/-! # The third almost-radial inequality at exponent zero

Bamler III `eq_almost_radial_3`, from actual selfsimilar/static/splitting
geometry, at every positive radius. Positive dimension is explicit because
the current quantitative potential-mean producer uses Nash stability.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual third radial error is integrable and at most epsilon r⁴,
with a positive threshold depending only on dimension, entropy and tolerance. -/
theorem IsStrongSplittingMap.almostRadial_energy_defect_small
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r Y : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r p y)
    (hss : IsAlmostSelfsimilar S K T δ r p) (hst : IsAlmostStatic S K T δ r p)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b) (hflow : Ioo a T ⊆ J.regular)
    (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hsmall : δ ≤ almostRadialEnergyThreshold (Module.finrank ℝ E) Y ε)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p) :
    let F := fun t => ∫ x,
      |normGradSqFun (S.base.metric t) (almostRadialPotential S.base.metric K T r p y t) x -
        4 * almostRadialPotential S.base.metric K T r p y t x|
      ∂conjugateKernelMeasure S.base.metric K T p t
    IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F t) ≤ ε * r ^ 4 := by
  let N := Module.finrank ℝ E
  let γ := almostRadialEnergyAuxTolerance N ε
  have hγ := almostRadialEnergyAuxTolerance_spec N hε.1
  have hspec := almostRadialEnergyThreshold_spec N Y hε.1
  have hq := hy.almostRadial_energy_defect_quantitative_bound hss hst hS hK hg ha hTb hflow
    hε hγ.1 hγ.2.1 (hsmall.trans hspec.2.2.1) (hsmall.trans hspec.2.1)
    (hsmall.trans hspec.2.2.2.1) hanchor
  refine ⟨hq.1, hq.2.trans ?_⟩
  change (almostRadialEnergyError N Y ε δ +
    (4 * Real.sqrt (Real.pi / ε) + 2) * (N : ℝ) * γ) * r ^ 4 ≤ ε * r ^ 4
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hss.radius_pos.le 4)
  have he := hspec.2.2.2.2 δ ⟨hss.epsilon_pos, hsmall⟩
  linarith only [he, hγ.2.2]

end RicciFlow.Bamler.Structure
