/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredWindowRowPoleKernelBoundProof
import RicciFlow.Bamler.Structure.CentredPastWindowLocalLimitProof
import RicciFlow.Bamler.Structure.LimitRowRegularStarProved

/-! # `limitRowMapLocalDistance` on every window, by a change of tail

Bamler II, arXiv:2008.09298v2, Theorem 9.31(a)–(c); Bamler III, arXiv:2009.03243v2,
Theorem 15.45(c)′ (`ℛ ⊆ ℛ*`).

`limitRowMapLocalDistanceAnyWindow` proves the frozen `LimitRowMapLocalDistanceAnyWindowStatement`
(`CentredWindowRowKernelShiftProof.lean`): the proved `limitRowMapLocalDistance` without the
hypothesis `∀ k, (Z (φ (k + M))).shiftStart < a`.

*Proof.* The slab starts tend to `-∞`, so for a far tail `N` the hypothesis holds along `N`
and the window of `N` satisfies `Setting` (`IsLimitRowSlabLimit.exists_setting_restrict`).
The set `ℛ*` of the window does not depend on the tail: for any two tails with `Setting`,
`ℛ*` of the first lies in the regular part of the window limit (Lemma 9.23,
`lemma923_chart_uniform_bounded`), the window limit is the same restriction of `R` for every
tail, and the regular part lies in `ℛ*` of the second (`limitRowRegularStar`). The glued maps
`D` only see the tail through `ℛ*`, so they are glued maps of the window of `N`
(`LimitRowSpacetimeMapsAlong'.ofStarEq`), with the same maps, and `limitRowMapLocalDistance`
applies there.

As consequences, `centredWindowChartCoordSup` closes `CentredWindowChartCoordSupStatement`
through `centredWindowChartCoordSup_of_anyWindow`, and `centredPastWindowLocalLimit` closes
(L) through `centredPastWindowLocalLimit_of_coordSup`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`ℛ*` of a window does not shrink when the tail changes.** For two tails `M`, `M'` whose
windows satisfy `Setting`, `ℛ*` of `M` lies in `ℛ` of the common window limit (Lemma 9.23),
hence in `ℛ*` of `M'` (`ℛ ⊆ ℛ*`). -/
theorem limitRowStar_subset_of_setting [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (htol : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) {a : ℝ} {M M' : ℕ}
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    (hS' : Setting (limitRowWindow Z φ R M' a) (limitRowWindowCorrespondence Z φ R C M' a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
    (hI' : ∀ o, (limitRowWindow Z φ R M' a o).times.OrdConnected)
    (hIn' : ∀ o, (limitRowWindow Z φ R M' a o).times.Nontrivial)
    (hcompat' : RegularPartsCompatible (limitRowWindow Z φ R M' a)) :
    limitRowStar Z φ R C M a hI hIn hcompat ⊆ limitRowStar Z φ R C M' a hI' hIn' hcompat' := by
  rintro x ⟨hsw, hx⟩
  refine ⟨hsw, ?_⟩
  have hreg := (lemma923_chart_uniform_bounded hS hI hIn hcompat _ hx
    (limitRowWindow_htop _)).1
  exact limitRowRegularStar E Y Z htol φ R C hZ a M' hS' hI' hIn' hcompat' hreg

open scoped Classical in
/-- **Glued maps only see the tail through `ℛ*`.** Glued maps of the window of `M` are glued
maps of the window of `M'` with the same maps, when the two windows have the same `ℛ*`. -/
def LimitRowSpacetimeMapsAlong'.ofStarEq [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {a : ℝ} {M M' : ℕ}
    {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)}
    {hI' : ∀ o, (limitRowWindow Z φ R M' a o).times.OrdConnected}
    {hIn' : ∀ o, (limitRowWindow Z φ R M' a o).times.Nontrivial}
    {hcompat' : RegularPartsCompatible (limitRowWindow Z φ R M' a)} {κ : ℕ → ℕ}
    (h : limitRowStar Z φ R C M a hI hIn hcompat = limitRowStar Z φ R C M' a hI' hIn' hcompat')
    (D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat κ) :
    LimitRowSpacetimeMapsAlong' Z φ R C M' a hI' hIn' hcompat' κ where
  domain := D.domain
  map := D.map
  densityLimit := D.densityLimit
  domain_open := D.domain_open
  domain_mono := D.domain_mono
  domain_subset := by rw [← h]; exact D.domain_subset
  exhausts := by rw [← h]; exact D.exhausts
  injOn := D.injOn
  star_subset_regular := by rw [← h]; exact D.star_subset_regular
  dim_eq := by rw [← h]; exact D.dim_eq
  slice_smooth := D.slice_smooth
  slice_metric := by rw [← h]; exact D.slice_metric
  joint_smooth := D.joint_smooth
  joint_metric := by rw [← h]; exact D.joint_metric
  time_vector := by rw [← h]; exact D.time_vector
  radius_lower := by rw [← h]; exact D.radius_lower
  density_lower := by rw [← h]; exact D.density_lower
  density_tendsto := by rw [← h]; exact D.density_tendsto
  density_joint := by rw [← h]; exact D.density_joint
  density_eq := D.density_eq
  kernel_pairs := by rw [← h]; exact D.kernel_pairs

/-- **`limitRowMapLocalDistance` on every window** (`LimitRowMapLocalDistanceAnyWindowStatement`).
See the module docstring. -/
theorem limitRowMapLocalDistanceAnyWindow :
    LimitRowMapLocalDistanceAnyWindowStatement.{u} E := by
  intro _ Y Z htol φ R C hZ a M hS hI hIn hcompat D x hx ε hε
  obtain ⟨hsw, -⟩ := id hx
  have ha0 : a < 0 := hsw.1.trans hsw.2
  obtain ⟨N, hN⟩ := IsLimitRowSlabLimit.exists_setting_restrict htol hZ a
  obtain ⟨hlt, hS'⟩ := hN N le_rfl
  have hIn' := limitRowWindow_nontrivial ha0 hlt hS'
  have hstar : limitRowStar Z φ R C M a hI hIn hcompat =
      limitRowStar Z φ R C N a hS'.ordConnected_times hIn' hS'.regularPartsCompatible' :=
    (limitRowStar_subset_of_setting htol hZ hS hS' _ _ _ _ _ _).antisymm
      (limitRowStar_subset_of_setting htol hZ hS' hS _ _ _ _ _ _)
  exact limitRowMapLocalDistance htol hZ hlt hS' (D.ofStarEq hstar) (hstar.subset hx) hε

/-- **`CentredWindowChartCoordSupStatement`, with no open children.** -/
theorem centredWindowChartCoordSup : CentredWindowChartCoordSupStatement.{u} E :=
  centredWindowChartCoordSup_of_anyWindow limitRowMapLocalDistanceAnyWindow

/-- **(L) `CentredPastWindowLocalLimitStatement`, with no open children.** -/
theorem centredPastWindowLocalLimit : CentredPastWindowLocalLimitStatement.{u} E :=
  centredPastWindowLocalLimit_of_coordSup centredWindowChartCoordSup

end RicciFlow.Bamler.Structure
