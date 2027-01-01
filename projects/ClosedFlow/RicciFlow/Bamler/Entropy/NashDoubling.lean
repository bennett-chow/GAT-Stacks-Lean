/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.PointedEnergyBounds
import RicciFlow.Geometry.Flow.RicciFlow.ScalarLowerBound
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.EnergyLowerBound
import RicciFlow.Analysis.Calculus.LogarithmicComparison

/-! # Exact positive-scale pointed Nash comparison
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
/-!
Bamler arXiv:2008.07093v3 equation (5.7); iteration136 cor:entropy-doubling.
The actual Riccati energy bound supplies positive-scale monotonicity without
assuming a zero-scale entropy limit. One explicit kernel is used throughout.
-/
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving
namespace RicciFlow.Bamler.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- Positive-scale Nash monotonicity follows from the actual Riccati energy
bound, with no zero-scale entropy asymptotic as an input. -/
theorem pointedNashEntropy_antitoneOn_scale
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {a b T : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ D.regular) (hcarrier : Icc a T ⊆ D.carrier)
    (hn : 0 < Module.finrank ℝ E) (x : M) :
    AntitoneOn (fun τ => pointedNashEntropy S.family.metric K (T - τ) T x)
      (Ioc 0 (T - a)) := by
  have hd := fun (τ : ℝ) (hτ : τ ∈ Ioc 0 (T - a)) =>
    pointedNashEntropy_hasDerivWithinAt_scale S hS hK hg hTb hflow hcarrier hτ x
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc _ _)
    (fun τ hτ => (hd τ hτ).continuousWithinAt)
  · intro τ hτ
    exact (hd τ (interior_subset hτ)).mono interior_subset
  · intro τ hτ
    exact sub_nonpos.mpr (pointedPerelmanEnergy_le S hS hK hg hTb hflow hcarrier
      (interior_subset hτ) hn x)
end RicciFlow.Bamler.Entropy

namespace RicciFlow.Bamler.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- Exact two-scale pointed Nash comparison from a scalar lower bound at the
earliest slice. Denominator positivity is proved, and R₀ may have any sign. -/
theorem pointedNashEntropy_two_scale
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {a b T τ₁ τ₂ R₀ : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ D.regular) (hcarrier : Icc a T ⊆ D.carrier)
    (hn : 0 < Module.finrank ℝ E) (hτ₁ : 0 < τ₁) (hτ₁₂ : τ₁ ≤ τ₂)
    (hτ₂ : τ₂ ≤ T - a) (x : M) (hR : ∀ y, R₀ ≤ S.scalar (T - τ₂) y) :
    0 < τ₂ / τ₁ * (1 - (2 * R₀ / (Module.finrank ℝ E : ℝ)) * (τ₂ - τ₁)) ∧
    pointedNashEntropy S.family.metric K (T - τ₁) T x -
      (Module.finrank ℝ E : ℝ) / 2 *
        Real.log (τ₂ / τ₁ * (1 - (2 * R₀ / (Module.finrank ℝ E : ℝ)) * (τ₂ - τ₁))) ≤
          pointedNashEntropy S.family.metric K (T - τ₂) T x ∧
    pointedNashEntropy S.family.metric K (T - τ₂) T x ≤
      pointedNashEntropy S.family.metric K (T - τ₁) T x := by
  let : Nonempty M := ⟨x⟩
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
  let n : ℝ := Module.finrank ℝ E
  let N : ℝ → ℝ := fun τ => pointedNashEntropy S.family.metric K (T - τ) T x
  let E' : ℝ → ℝ := fun τ => densityPerelmanEnergy (S.family.metric (T - τ)) τ
    (fun y => K x T y (T - τ)) - n / (2 * τ)
  have hnpos : 0 < n := by dsimp [n]; exact_mod_cast hn
  have hsc (τ : ℝ) (hτ : τ ∈ Icc τ₁ τ₂) :
      0 < 1 - (2 * R₀ / n) * (τ₂ - τ) ∧
      ∀ y, R₀ / (1 - (2 * R₀ / n) * (τ₂ - τ)) ≤ S.scalar (T - τ) y := by
    have hh := scalar_lower_bound_slab S hS
      (fun t (ht : t ∈ Icc (T - τ₂) T) => hcarrier ⟨by linarith [ht.1],ht.2⟩)
      (fun t (ht : t ∈ Ioo (T - τ₂) T) => hflow ⟨by linarith [ht.1],ht.2⟩)
      hR (T - τ) (show T - τ ∈ Icc (T - τ₂) T from ⟨by linarith [hτ.2],by linarith [hτ.1]⟩)
    have he : 1 - (2 / (Module.finrank ℝ E : ℝ)) * R₀ * (T - τ - (T - τ₂)) =
        1 - (2 * R₀ / n) * (τ₂ - τ) := by dsimp [n]; ring
    simpa only [he] using hh
  have hsub : Icc τ₁ τ₂ ⊆ Ioc 0 (T - a) :=
    fun τ hτ => ⟨hτ₁.trans_le hτ.1,hτ.2.trans hτ₂⟩
  have hd (τ : ℝ) (hτ : τ ∈ Icc τ₁ τ₂) : HasDerivWithinAt N (E' τ) (Icc τ₁ τ₂) τ :=
    (pointedNashEntropy_hasDerivWithinAt_scale S hS hK hg hTb hflow hcarrier (hsub hτ) x).mono hsub
  have hlower (τ : ℝ) (hτ : τ ∈ Icc τ₁ τ₂) :
      R₀ / (1 - (2 * R₀ / n) * (τ₂ - τ)) - n / (2 * τ) ≤ E' τ := by
    have htpos : 0 < τ := hτ₁.trans_le hτ.1
    have has : a ≤ T - τ := by linarith [hτ.2]
    have hst : T - τ < T := by linarith
    have hu : ContMDiff I 𝓘(ℝ) ∞ (fun y => K x T y (T - τ)) :=
      (hK.smooth.contMDiff_spatial has hst hTb).comp (contMDiff_const.prodMk contMDiff_id)
    have he := le_densityPerelmanEnergy_of_scalar_lower (S.family.metric (T - τ)) htpos
      hu (hK.positive (T - τ) T has hst hTb x) (hK.mass (T - τ) T has hst hTb x)
      (hsc τ hτ).2
    exact sub_le_sub_right he _
  have hlo := RicciFlow.Analysis.Calculus.logarithmic_two_scale_lower hnpos hτ₁ hτ₁₂
    (fun τ hτ => (hsc τ hτ).1) hd hlower
  refine ⟨hlo.1,hlo.2,?_⟩
  exact pointedNashEntropy_antitoneOn_scale S hS hK hg hTb hflow hcarrier hn x
    ⟨hτ₁,hτ₁₂.trans hτ₂⟩ ⟨hτ₁.trans_le hτ₁₂,hτ₂⟩ hτ₁₂
end RicciFlow.Bamler.Entropy
