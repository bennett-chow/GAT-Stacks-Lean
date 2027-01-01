/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.TwoPoleAlmostStatic
import RicciFlow.Geometry.Flow.RicciFlow.HeatKernel
import RicciFlow.Analysis.Heat.Evolving.CompactKernel

/-! # The two-pole almost-static theorem for the constructed heat kernel -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Unit-radius `Prop_almost_static` for the actual canonical kernel of a
compact Ricci flow on a closed regular-time slab. The kernel and metric
regularity are constructed from the flow. -/
theorem compactHeatKernel_two_pole_almost_static_unit
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b : ℝ} (hab : a < b) (hJ : Icc a b ⊆ J.regular) :
    let hg := hS.smoothMetric.locallySmoothOn_of_subset_regular hJ
    let K := compactHeatKernel S.base.metric hab hg
    let hK := isEvolvingHeatKernel_compactHeatKernel S.base.metric hab hg
    ∀ (T U δ ε Y D β w : ℝ) (p q : M)
      (h : IsAlmostSelfsimilar S K T δ 1 p) (hsecond : IsAlmostSelfsimilar S K U δ 1 q)
      (ha : a ≤ splittingStart T δ 1) (hTb : T ≤ b) (hUb : U ≤ b)
      (hβ : 0 < β) (hε : ε ∈ Ioo (0 : ℝ) 1)
      (hsep : β ≤ U - T) (hgap : U - T ≤ β⁻¹)
      (hsmall : δ ≤ twoPoleAlmostStaticThreshold (Module.finrank ℝ E) Y D β ε),
      -Y ≤ pointedNashEntropy S.base.metric K (T - 1) T p →
      ∀ (hw : w ∈ Icc (T - β⁻¹) T),
      let horder : T ≤ U := sub_nonneg.mp (hβ.le.trans hsep)
      let hδβ := (hsmall.trans
        (twoPoleAlmostStaticThreshold_le (Module.finrank ℝ E) Y D β ε).1).trans
          (initialCrossPotentialThreshold_pos_le (Module.finrank ℝ E) Y D hβ).2
      let hw' := distanceExpansion_initial_time_valid hβ h.epsilon_pos hδβ ha
        (by
          simp only [one_pow, mul_one, abs_of_nonpos (sub_nonpos.mpr horder)]
          linarith only [hgap])
        (by simpa only [min_eq_left horder, one_pow, mul_one] using hw)
      (riemannianWassersteinOne (S.base.metric w)
        (conjugateKernelProbability S.base.metric K hK hw'.1 hw'.2.1 hTb p)
        (conjugateKernelProbability S.base.metric K hK hw'.1 hw'.2.2 hUb q)).toReal ≤ D →
      IsAlmostStatic S K T ε 1 p := by
  let hg := hS.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hK := isEvolvingHeatKernel_compactHeatKernel S.base.metric hab hg
  dsimp only
  intro T U δ ε Y D β w p q h hsecond ha hTb hUb hβ hε hsep hgap hsmall hanchor hw hD
  exact h.isAlmostStatic_unit_of_two_poles hsecond hS hK hg (Ioo_subset_Icc_self.trans hJ)
    (hJ.trans J.regular_subset) ha hTb hUb hβ hε hsep hgap hsmall hanchor hw hD

end RicciFlow.Bamler.Structure
