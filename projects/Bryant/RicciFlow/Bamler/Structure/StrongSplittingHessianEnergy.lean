/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.StrongSplittingGradientEnergy

/-! # Interior Hessian energy of strong splitting coordinates

The original integrated Gram error controls Hessian energy on every
strict interior subband. This is the unweighted, single-coordinate
part of Bamler III `Prop_properties_splitting_map`. The time-integrated
Hessian energy here is invariant under parabolic coordinate rescaling.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Calculus RicciFlow.Geometry.Operator
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Hessian energy on an interior closed subband, with explicit errors
from the two outer margins. The endpoints of the subband may coincide. -/
theorem IsStrongSplittingMap.hessian_energy_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ r c e : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r p y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.regular)
    (hcarrier : Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.carrier)
    (hδ : δ ∈ Ioo (0 : ℝ) 1) (hr : 0 < r)
    (hc : splittingStart T δ r < c) (hce : c ≤ e)
    (he : e < splittingEnd T δ r) (i : Fin k) :
    (∫ t in c..e, ∫ x, normSq0S (S.base.metric t) x 2
      (hessTensorAt (S.base.metric t) (y i t) x)
      ∂conjugateKernelMeasure S.base.metric K T p t) ≤
      (δ * r ^ 2 / (c - splittingStart T δ r) +
        δ * r ^ 2 / (splittingEnd T δ r - e)) / 2 := by
  have hsub : Icc c e ⊆ Icc (splittingStart T δ r) (splittingEnd T δ r) :=
    Icc_subset_Icc hc.le he.le
  have hsubi : Ioo c e ⊆ Ioo (splittingStart T δ r) (splittingEnd T δ r) :=
    Ioo_subset_Ioo hc.le he.le
  have horder := splitting_time_order (T := T) hδ.1 hδ.2 hr
  have hupper := (hy.gradient_energy_bounds hS hK hg ha hTb hflow hcarrier hδ hr
    ⟨hc, hce.trans_lt he⟩ i).2
  have hlower := (hy.gradient_energy_bounds hS hK hg ha hTb hflow hcarrier hδ hr
    ⟨hc.trans_le hce, he⟩ i).1
  have hid := conjugate_heat_gradient_energy S hS hK hg (ha.trans hc.le) hce
    (he.trans horder.2) hTb (hsubi.trans hflow) (hsub.trans hcarrier) p (y i)
    ((hy.smooth i).mono (prod_mono hsub Subset.rfl)) (fun t ht x =>
      (hy.heat i t (hsub (Ioo_subset_Icc_self ht)) x).hasDerivAt
        (Icc_mem_nhds (hsubi ht).1 (hsubi ht).2))
  linarith only [hid, hupper, hlower]

/-- On the epsilon band, each Hessian energy is at most `2 * δ / ε`.
The radius is arbitrary and the bound has no entropy dependence. -/
theorem IsStrongSplittingMap.hessian_energy_le_on_epsilon_band
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r p y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.regular)
    (hcarrier : Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.carrier)
    (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hδε : δ ≤ ε / 2) (hr : 0 < r)
    (i : Fin k) :
    (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), ∫ x,
      normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (y i t) x)
      ∂conjugateKernelMeasure S.base.metric K T p t) ≤ 2 * δ / ε := by
  have hεpos : 0 < ε := hε.1
  have hδ1 : δ < 1 := by linarith only [hδε, hε.2]
  have hprod : δ * ε ≤ 1 := (mul_le_of_le_one_right hδ.le hε.2.le).trans hδ1.le
  have hinv : ε / 2 ≤ δ⁻¹ - ε⁻¹ := by
    have heq : δ⁻¹ - ε⁻¹ = (ε - δ) / (δ * ε) := by
      field_simp [hδ.ne', hε.1.ne']
    rw [heq]
    apply (le_div_iff₀ (mul_pos hδ hε.1)).mpr
    calc
      ε / 2 * (δ * ε) ≤ ε / 2 := mul_le_of_le_one_right (by positivity) hprod
      _ ≤ ε - δ := by linarith only [hδε]
  have hmargin : 0 < ε * r ^ 2 / 2 := by positivity
  have hleft : ε * r ^ 2 / 2 ≤ splittingStart T ε r - splittingStart T δ r := by
    have hh := mul_le_mul_of_nonneg_right hinv (sq_nonneg r)
    dsimp only [splittingStart]
    nlinarith only [hh]
  have hright : ε * r ^ 2 / 2 ≤ splittingEnd T δ r - splittingEnd T ε r := by
    have hh := mul_le_mul_of_nonneg_right hδε (sq_nonneg r)
    dsimp only [splittingEnd]
    nlinarith only [hh]
  have hb := hy.hessian_energy_le hS hK hg ha hTb hflow hcarrier ⟨hδ, hδ1⟩ hr
    (sub_pos.mp (hmargin.trans_le hleft)) (splitting_time_order hε.1 hε.2 hr).1.le
    (sub_pos.mp (hmargin.trans_le hright)) i
  have heq : δ * r ^ 2 / (ε * r ^ 2 / 2) = 2 * δ / ε := by
    field_simp [hε.1.ne', hr.ne']
  have hL := div_le_div_of_nonneg_left (mul_nonneg hδ.le (sq_nonneg r)) hmargin hleft
  have hR := div_le_div_of_nonneg_left (mul_nonneg hδ.le (sq_nonneg r)) hmargin hright
  rw [heq] at hL hR
  linarith only [hb, hL, hR]

end RicciFlow.Bamler.Structure
