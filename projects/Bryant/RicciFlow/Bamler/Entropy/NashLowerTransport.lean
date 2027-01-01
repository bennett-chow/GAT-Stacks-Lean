/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.NashRicci
import RicciFlow.Bamler.Entropy.NashDoubling
import RicciFlow.Geometry.Metric.WassersteinOne

/-! # Transporting a Nash lower bound and preserving it at later slices -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff NNReal

namespace RicciFlow.Bamler.Entropy

/-- The entropy cost of the dimensionless transport and terminal-gap
budgets. This is chosen before any geometric data. -/
def nashTransportLowerBudget (n : ℕ) (R Y : ℝ) (D L : ℝ≥0) : ℝ :=
  Y + Real.sqrt ((n : ℝ) / 2 - R) * D + (n : ℝ) / 2 * Real.log (1 + L)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A lower bound at an earlier slice persists at every later slice of
the same terminal kernel. Only the actual Ricci-flow equation is used. -/
theorem pointedNashEntropy_ge_of_reference_le
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b u t T Y : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hn : 0 < Module.finrank ℝ E) (hau : a ≤ u) (hut : u ≤ t) (htT : t < T)
    (p : M) (hN : -Y ≤ pointedNashEntropy S.base.metric K u T p) :
    -Y ≤ pointedNashEntropy S.base.metric K t T p := by
  have hh := pointedNashEntropy_antitoneOn_scale S hS hK hg hTb hflow hcarrier hn p
    (show T - t ∈ Ioc 0 (T - a) from
      ⟨sub_pos.mpr htT, sub_le_sub_left (hau.trans hut) T⟩)
    (show T - u ∈ Ioc 0 (T - a) from
      ⟨sub_pos.mpr (hut.trans_lt htT), sub_le_sub_left hau T⟩)
    (sub_le_sub_left hut T)
  simp only [sub_sub_cancel, SolutionOn.family_metric] at hh
  exact hN.trans hh

variable [ConnectedSpace M]

/-- The actual initial Wasserstein bound transfers the first pole's Nash
lower bound to the second pole at the common earlier reference time.
The scalar bound and gap budgets retain their comparison-time scale. -/
theorem pointedNashEntropy_ge_of_wassersteinOne_le
    (R Y : ℝ) (D L : ℝ≥0)
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {K : KernelFunction M} {a b s r T₀ T₁ : ℝ}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (has : a ≤ s) (hsr : s < r) (hr₀ : r ≤ T₀) (hr₁ : r ≤ T₁)
    (h₀b : T₀ ≤ b) (h₁b : T₁ ≤ b) (hn : 0 < Module.finrank ℝ E) (p q : M)
    (hR : ∀ x, R / (r - s) ≤ metricScalarAt (S.base.metric s) x)
    (hL : T₁ - r ≤ L * (r - s))
    (hW : (riemannianWassersteinOne (S.base.metric r)
      (conjugateKernelProbability S.base.metric K hK (has.trans hsr.le) hr₀ h₀b p)
      (conjugateKernelProbability S.base.metric K hK (has.trans hsr.le) hr₁ h₁b q)).toReal ≤
        D * Real.sqrt (r - s))
    (hN : -Y ≤ pointedNashEntropy S.base.metric K s T₀ p) :
    -nashTransportLowerBudget (Module.finrank ℝ E) R Y D L ≤
      pointedNashEntropy S.base.metric K s T₁ q := by
  let A := Real.sqrt ((Module.finrank ℝ E : ℝ) / 2 - R)
  have hΔ : 0 < r - s := sub_pos.mpr hsr
  have hρ : 0 < Real.sqrt (r - s) := Real.sqrt_pos.mpr hΔ
  have hh := pointedNashEntropy_comparison S hS hK hg hflow hcarrier has hsr hr₀ hr₁
    h₀b h₁b hn (R / (r - s)) hR p q
  rw [show (Module.finrank ℝ E : ℝ) / (2 * (r - s)) - R / (r - s) =
    ((Module.finrank ℝ E : ℝ) / 2 - R) / (r - s) by field_simp,
    Real.sqrt_div' _ hΔ.le] at hh
  have hlog : Real.log ((T₁ - s) / (r - s)) ≤ Real.log (1 + L) :=
    Real.log_le_log (div_pos (sub_pos.mpr (hsr.trans_le hr₁)) hΔ)
      ((div_le_iff₀ hΔ).mpr (by nlinarith only [hL]))
  have hW' := mul_le_mul_of_nonneg_left hW
    (div_nonneg (Real.sqrt_nonneg ((Module.finrank ℝ E : ℝ) / 2 - R)) hρ.le)
  have he : (A / Real.sqrt (r - s)) * (D * Real.sqrt (r - s)) = A * D := by field_simp
  rw [he] at hW'
  have hbound := add_le_add hW' (mul_le_mul_of_nonneg_left hlog
    (by positivity : 0 ≤ (Module.finrank ℝ E : ℝ) / 2))
  have hfinal : pointedNashEntropy S.base.metric K s T₀ p -
      pointedNashEntropy S.base.metric K s T₁ q ≤
      A * D + (Module.finrank ℝ E : ℝ) / 2 * Real.log (1 + L) := hh.trans hbound
  unfold nashTransportLowerBudget
  dsimp only [A] at hfinal
  linarith only [hfinal, hN]

end RicciFlow.Bamler.Entropy
