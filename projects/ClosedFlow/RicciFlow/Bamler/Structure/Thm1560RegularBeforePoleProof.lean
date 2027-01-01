/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560LimitCutoffProof
import RicciFlow.Bamler.Structure.LimitRowStarDim

/-! # No regular point of the limit at the pole time (`Thm1560RegularBeforePoleStatement`)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: the pole child of Lemma 15.27
(`Lem_eta_r_on_RR`, l.4952) on the limit `R.flow`, used in the proof of Claim 15.65
(l.5549–5559); `ℛ ⊆ ℛ*` is `Cor_RRstar_RR` (l.5264).

`thm1560RegularBeforePole` proves `Thm1560RegularBeforePoleStatement E` over the existing frozen
node `LimitRowRegularStarStatement E` (`ℛ ⊆ ℛ*`). Suppose `x ∈ ℛ` has time `0`, through a
regular chart `c` whose times are a neighbourhood of `0` in `(-∞, 0]`.

* **Dimension `0`.** The slice of `R` at `0` is a single point (`IsLimitRowSlabLimit`), and the
  slice map of `c` at `0` is injective, so the chart manifold is a nonempty subsingleton; a
  nonempty open subset of `ℝ^d` that is a single point forces `d = 0`
  (`RegularChart.dim_eq_zero_of_subsingleton`).
* **Dimension `dim E`.** The chart times contain some `(l, 0]`; at `s = l / 2` the chart point is
  regular in `R`, hence a regular window point of the window `(s - 1, 0)` of a far tail, hence in
  `ℛ*` (`LimitRowRegularStarStatement`), and every regular chart through a point of `ℛ*` has
  dimension `dim E` (`limitRowStarDim`, Bamler II, Theorem 9.21 and Lemma 9.23 in atlas form).

Since `dim E ≠ 0`, no such `x` exists.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-- **A nonempty subsingleton manifold modelled on `ℝ^d` has `d = 0`**: the target of a chart
is a nonempty open subset of `ℝ^d` which is a single point, and points of `ℝ^d`, `d > 0`, are
not isolated. -/
theorem dim_eq_zero_of_subsingleton_chartedSpace {d : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [Subsingleton N] (y : N) : d = 0 := by
  by_contra hd
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    apply Module.nontrivial_of_finrank_pos (R := ℝ)
    rw [finrank_euclideanSpace_fin]
    omega
  let e := chartAt (EuclideanSpace ℝ (Fin d)) y
  have hy : y ∈ e.source := mem_chart_source _ y
  have hsub : e.target ⊆ {e y} := by
    intro z hz
    rw [← e.right_inv hz, Subsingleton.elim (e.symm z) y]
    rfl
  have hmem : {e y} ∈ 𝓝 (e y) :=
    mem_of_superset (e.open_target.mem_nhds (e.map_source hy)) hsub
  have hint : e y ∈ interior {e y} := mem_interior_iff_mem_nhds.mpr hmem
  rw [interior_singleton] at hint
  exact hint

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **No regular point of the limit `R.flow` at the pole time `0`**
(`Thm1560RegularBeforePoleStatement`), over `ℛ ⊆ ℛ*` (`LimitRowRegularStarStatement`). -/
theorem thm1560RegularBeforePole (hstar : LimitRowRegularStarStatement.{u} E) :
    Thm1560RegularBeforePoleStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ x
  have hR : R.times = Iic 0 := hZ.2.1
  by_contra hx0
  push Not at hx0
  have hxle : ((x : R.flow.SpaceTime).time : ℝ) ≤ 0 :=
    hR.subset (x : R.flow.SpaceTime).time.2
  have ht0 : ((x : R.flow.SpaceTime).time : ℝ) = 0 := le_antisymm hxle hx0
  obtain ⟨c, hnhd, ⟨⟨y₀, t₀⟩, hy₀⟩⟩ := x.2
  have htt : ((t₀ : ℝ)) = 0 :=
    (congrArg (fun z : R.flow.SpaceTime => (z.time : ℝ)) hy₀).trans ht0
  -- the chart has dimension `0`
  obtain ⟨h0, hsing⟩ := hZ.2.2.2.2.1
  have heq : (⟨(t₀ : ℝ), c.times_subset t₀.2⟩ : R.times) = ⟨0, h0⟩ := Subtype.ext htt
  have : Subsingleton (R.flow.Slice ⟨(t₀ : ℝ), c.times_subset t₀.2⟩) := by
    rw [heq]
    exact hsing
  have : Subsingleton c.Carrier := (c.injective_slice t₀).subsingleton
  have hd0 : c.dim = 0 := dim_eq_zero_of_subsingleton_chartedSpace (N := c.Carrier) y₀
  -- a chart time `s < 0`
  have hnhd' : c.times ∈ 𝓝[Iic (0 : ℝ)] 0 := by
    convert hnhd using 2 <;> first | exact hR.symm | exact ht0.symm
  obtain ⟨l, hl, hIoc⟩ := mem_nhdsLE_iff_exists_Ioc_subset.mp hnhd'
  have hl' : l < 0 := hl
  set s : ℝ := l / 2 with hsdef
  have hs : s ∈ c.times := hIoc ⟨by linarith, by linarith⟩
  have hs0 : s < 0 := by linarith
  have hsnhd : c.times ∈ 𝓝[R.times] s :=
    mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset
      (Icc_mem_nhds (show 3 * l / 4 < s by linarith) (show s < l / 4 by linarith))
      (c.ordConnected_times.out (hIoc ⟨by linarith, by linarith⟩)
        (hIoc ⟨by linarith, by linarith⟩)))
  -- the window `(s - 1, 0)` of a far tail
  obtain ⟨N, hN⟩ := hZ.exists_setting_restrict hlim (s - 1)
  obtain ⟨hlt, hS⟩ := hN N le_rfl
  have hsw : s ∈ Ioo (s - 1) 0 := ⟨by linarith, hs0⟩
  have hI := hS.ordConnected_times
  have hIn := limitRowWindow_nontrivial (by linarith) hlt hS
  have hcompat := hS.regularPartsCompatible'
  let p : c.Carrier × c.times := (y₀, ⟨s, hs⟩)
  have hreg : (⟨⟨s, c.times_subset hs⟩, c.slice ⟨s, hs⟩ y₀⟩ : R.flow.SpaceTime) ∈
      R.flow.regularPart := ⟨c, hsnhd, ⟨p, rfl⟩⟩
  have hwin := limitRowWindowPoint_mem_regularPart Z φ R hZ.2.1 N (s - 1)
    (c.times_subset hs) hsw _ hreg
  have hpstar : c.toSpaceTime p ∈ limitRowStar Z φ R C N (s - 1) hI hIn hcompat :=
    ⟨hsw, hstar Y Z hlim φ R C hZ (s - 1) N hS hI hIn hcompat hwin⟩
  have hdim := limitRowStarDim (E := E) Y Z hlim φ R C hZ (s - 1) N hlt hS hI hIn hcompat c p
    hpstar
  rw [hd0] at hdim
  exact NeZero.ne (Module.finrank ℝ E) hdim.symm

end RicciFlow.Bamler.Structure
