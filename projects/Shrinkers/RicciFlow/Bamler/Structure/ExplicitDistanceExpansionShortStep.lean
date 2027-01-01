/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ExplicitDistanceExpansionBudgets
import RicciFlow.Bamler.Structure.DistanceExpansionTimes

/-! # Original-parameter short-step expansion with the explicit threshold -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff NNReal

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The explicit choice controls the actual loss with the unchanged short coefficient. -/
theorem IsAlmostSelfsimilar.wassersteinOne_le_short_step_explicit
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T T₁ δ r Y D β w v : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b) (h₁b : T₁ ≤ b)
    (hβ : β ∈ Ioc (0 : ℝ) 1)
    (hsmall : δ ≤ explicitDistanceExpansionShortThreshold (Module.finrank ℝ E) Y D β)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p)
    (hsep : |T - T₁| ≤ β⁻¹ * r ^ 2)
    (hw : w ∈ Icc (min T T₁ - β⁻¹ * r ^ 2) (min T T₁ - β * r ^ 2))
    (hv : v ∈ Icc (min T T₁ - β⁻¹ * r ^ 2) (min T T₁ - β * r ^ 2))
    (hwv : w ≤ v) (hshort : v - w ≤ β * r ^ 2 / 2)
    (haw : a ≤ w) (hav : a ≤ v) (hw₀ : w ≤ T) (hw₁ : w ≤ T₁)
    (hv₀ : v < T) (hv₁ : v < T₁) (q : M)
    (hD : (riemannianWassersteinOne (S.base.metric w)
      (conjugateKernelProbability S.base.metric K hK haw hw₀ hTb p)
      (conjugateKernelProbability S.base.metric K hK haw hw₁ h₁b q)).toReal ≤ D * r) :
    (riemannianWassersteinOne (S.base.metric v)
      (conjugateKernelProbability S.base.metric K hK hav hv₀.le hTb p)
      (conjugateKernelProbability S.base.metric K hK hav hv₁.le h₁b q)).toReal ≤
      distanceExpansionShortBound (Module.finrank ℝ E) Y D β * r := by
  let η := β / 4
  let A := (distanceExpansionTerminalBudget β : ℝ) + 1
  let D' := distanceExpansionTransportBudget D β
  let L := distanceExpansionTerminalBudget β
  let u := w - β * r ^ 2 / 4
  let s := w - β * r ^ 2 / 2
  have hwgap := distanceExpansion_terminal_gap_bounds hβ.1 hsep hw
  have hvgap := distanceExpansion_terminal_gap_bounds hβ.1 hsep hv
  obtain ⟨hη, _, huv, hσ, hΔ, hsub, hshort', _, hA, hL₀, hLerr, _⟩ :=
    distanceExpansion_shifted_time_bounds hβ h.radius_pos hwv hshort hvgap.1.1 hwgap.1.2
  obtain ⟨_, _, _, _, _, _, _, _, _, hL₁, _, _⟩ :=
    distanceExpansion_shifted_time_bounds hβ h.radius_pos hwv hshort hvgap.2.1 hwgap.2.2
  have hgap₁ : η * r ^ 2 ≤ T₁ - v := by
    have hh : η ≤ β := by dsimp only [η]; linarith only [hβ.1]
    exact (mul_le_mul_of_nonneg_right hh (sq_nonneg r)).trans hvgap.2.1
  have hD' : (riemannianWassersteinOne (S.base.metric w)
      (conjugateKernelProbability S.base.metric K hK haw hw₀ hTb p)
      (conjugateKernelProbability S.base.metric K hK haw hw₁ h₁b q)).toReal ≤
      D' * Real.sqrt (w - u) := by
    rw [hΔ]
    exact hD.trans (distanceExpansion_transport_rescaling D hβ.1 h.radius_pos.le)
  have hA0 : 0 < A :=
    add_pos_of_nonneg_of_pos (distanceExpansionTerminalBudget β).coe_nonneg (by norm_num)
  have hthreshold := explicitShortDistanceExpansionThreshold_spec
    (NeZero.pos (Module.finrank ℝ E)) Y (3 * β / 4) hη.1 hA0 D' L
  have hsmall' : δ ≤ η / 2 := hsmall.trans hthreshold.2.1
  have hloss := hthreshold.2.2.2 δ ⟨h.epsilon_pos, hsmall⟩
  have hh := h.wassersteinOne_le_of_short_step_data hS hK hg hflow hcarrier ha hTb h₁b
    hη hsmall' hanchor haw hw₀ hw₁ huv hav hv₀ hv₁ hsub hσ hΔ hshort' hA
    hgap₁ hLerr D' L hL₀ hL₁ q hD' hloss
  exact hh.trans_eq (mul_comm _ _)


end RicciFlow.Bamler.Structure
