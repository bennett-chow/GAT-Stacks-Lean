/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceGenRegularConvergenceGlue
import RicciFlow.Bamler.Structure.RegularPartSliceEngine
import RicciFlow.Bamler.Structure.LimitRowGlueMapsCoreTendstoClean
import RicciFlow.Bamler.Structure.LimitRowGlueFloorsProved
import RicciFlow.Bamler.Structure.LimitRowGlueMapsDensity
import RicciFlow.Bamler.Structure.LimitRowStarDim

/-! # Theorem 9.31 with exhaustion of `ℛ` and part (c), over its children

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31 and
(c), l.5430); Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.4552–4561, Theorem
15.45(c)′ and l.5017 (`ℛ ⊆ ℛ*`).

* `regularPart_subset_limitRowStar_of_regularStar` (**the isolated `ℛ ⊆ ℛ*` step**): from
  `LimitRowRegularStarStatement E` (window regular part inside `smoothSet`), a regular point of
  `R` at a window time lies in `limitRowStar`. The window limit is the restriction of `R` to
  `Ioo a 0`, whose regular points are those of `R` (`isRegularPoint_restrict_iff`).
* `limitRowSpacetimeGlueAlongTendsto_of_children`: the frozen
  `LimitRowSpacetimeGlueAlongTendstoStatement E` over three named children:
  `LimitRowRegularStarStatement E` (`ℛ ⊆ ℛ*`, proved as B's `limitRowRegularStar`, plugged in
  by `RowSliceGenGlueAlongTendstoStar.lean`), B's gluing core with point convergence
  `LimitRowGlueMapsCoreTendstoStatement' E`, and B's worldline child
  `LimitRowGlueFloorsWorldlineStatement E` (for the radius and kernel floors). The glued maps
  are assembled from the core as in `limitRowSpacetimeGlueMaps_of_children` and
  `limitRowSpacetimeGlueAlong_of_children`, with the proved `limitRowGlueDensityTendsto`,
  `limitRowStarDim`, `limitRowStar_subset_regularPart` and `limitRowStarDensity_density_eq`.
  The exhaustion of `ℛ ∩ {a < t < 0}` is the core's exhaustion of `ℛ*` after `ℛ ⊆ ℛ*`; the point
  clause is the core's point convergence at points of `ℛ*`.

This file imports no bridge file, no `LimitRowRegularScale*` file beyond those of the target
module, and no `CodimTwoWindowCapture*` module.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`ℛ ⊆ ℛ*` at window times (isolated step).** Given `ℛ ⊆ ℛ*` on the window limit
(`LimitRowRegularStarStatement E`, Bamler III Theorem 15.45(c)′ and l.5017), every regular
point of `R` at a time in `(a, 0)` lies in `limitRowStar`: its window point is regular in the
window limit by `isRegularPoint_restrict_iff`. -/
theorem regularPart_subset_limitRowStar_of_regularStar
    (hstar : LimitRowRegularStarStatement.{u} E) [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))}
    (hZ : IsLimitRowSlabLimit Z φ R C) {a : ℝ} {M : ℕ}
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
    {x : R.flow.SpaceTime} (hx : x ∈ R.flow.regularPart) (hxt : (x.time : ℝ) ∈ Ioo a 0) :
    x ∈ limitRowStar Z φ R C M a hI hIn hcompat := by
  have hR : R.times = Iic 0 := hZ.2.1
  have hmem : ∀ r : ℝ, r ≤ 0 → r ∈ R.times := fun r h => by rw [hR]; exact h
  have hJ : ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times).OrdConnected :=
    (ordConnected_Iic.inter ordConnected_Ioo).inter (by rw [hR]; exact ordConnected_Iic)
  have hopen : IsOpen (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) :
      Set R.times) := by
    have he : (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) : Set R.times) =
        {t : R.times | a < (t : ℝ)} ∩ {t : R.times | (t : ℝ) < 0} := by
      ext t
      exact ⟨fun h => ⟨h.1.2.1, h.1.2.2⟩,
        fun h => ⟨⟨(show (t : ℝ) < 0 from h.2).le, h.1, h.2⟩, t.2⟩⟩
    rw [he]
    exact (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)
  have hleft : ∀ t : ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times : Set ℝ),
      IsLeftAccumulationTime ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) t := by
    intro t
    have h1 : a < (t : ℝ) := t.2.1.2.1
    have h2 : (t : ℝ) < 0 := t.2.1.2.2
    refine isLeftAccumulationTime_of_ordConnected hJ t ⟨⟨(a + t) / 2, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩, ?_⟩
    · exact show (a + t) / 2 ≤ 0 by linarith
    · linarith
    · linarith
    · exact hmem _ (by linarith)
    · exact show (a + t) / 2 < (t : ℝ) by linarith
  have hreg : (limitRowWindow Z φ R M a none).flow.IsRegularPoint
      (limitRowWindowPoint Z φ R M a x.time.2 hxt x.point) :=
    (isRegularPoint_restrict_iff (F := R.flow) inter_subset_right hJ hopen hleft
      (limitRowWindowPoint Z φ R M a x.time.2 hxt x.point)).mpr hx
  exact ⟨hxt, hstar Y Z hlim φ R C hZ a M hS hI hIn hcompat hreg⟩

/-- **Theorem 9.31 with exhaustion of `ℛ` and part (c), over its children**: `ℛ ⊆ ℛ*`
(`LimitRowRegularStarStatement E`, isolated in
`regularPart_subset_limitRowStar_of_regularStar`), B's gluing core with point convergence
(`LimitRowGlueMapsCoreTendstoStatement' E`) and B's worldline child
(`LimitRowGlueFloorsWorldlineStatement E`). -/
theorem limitRowSpacetimeGlueAlongTendsto_of_children
    (hstar : LimitRowRegularStarStatement.{u} E)
    (hcore : LimitRowGlueMapsCoreTendstoStatement'.{u} E)
    (hW : LimitRowGlueFloorsWorldlineStatement.{u} E) :
    LimitRowSpacetimeGlueAlongTendstoStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat σ hσ
  obtain ⟨ns, hns, G, hG⟩ := hcore Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat σ hσ
  have hκ : StrictMono (σ ∘ ns) := hσ.comp hns
  have hsub : ∀ x ∈ R.flow.regularPart, (x.time : ℝ) ∈ Ioo a 0 →
      x ∈ limitRowStar Z φ R C M a hI hIn hcompat := fun x hx hxt =>
    regularPart_subset_limitRowStar_of_regularStar hstar hlim hZ hS hI hIn hcompat hx hxt
  let D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat (σ ∘ ns) :=
    { domain := G.domain
      map := G.map
      densityLimit := limitRowStarDensity R hZ.2.1
      domain_open := G.domain_open
      domain_mono := G.domain_mono
      domain_subset := G.domain_subset
      exhausts := G.exhausts
      injOn := G.injOn
      star_subset_regular := limitRowStar_subset_regularPart hZ.2.1 hS hI hIn hcompat
      dim_eq := limitRowStarDim Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat
      slice_smooth := G.slice_smooth
      slice_metric := G.slice_metric
      joint_smooth := G.joint_smooth
      joint_metric := G.joint_metric
      time_vector := G.time_vector
      radius_lower :=
        limitRowGlueRadiusFloor hW Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat _ hκ G
      density_lower :=
        limitRowGlueDensityFloor hW Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat _ hκ G
      density_tendsto :=
        limitRowGlueDensityTendsto Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat _ hκ G
      density_joint := G.density_joint
      density_eq := fun c s hs hsw => limitRowStarDensity_density_eq R hZ.2.1 a c s hs hsw
      kernel_pairs := G.kernel_pairs }
  refine ⟨ns, hns, D, ?_, ?_⟩
  · intro K hK hKr hKt
    exact G.exhausts K hK fun x hxK => hsub x (hKr hxK) (hKt x hxK)
  · intro x hx hxt s hs hsI
    exact hG x (hsub x hx hxt) s hs hsI

end RicciFlow.Bamler.Structure
