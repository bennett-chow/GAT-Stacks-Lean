/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569PoleTopNullProof
import RicciFlow.Bamler.Structure.Box216BridgeStarPrime
import RicciFlow.Bamler.Structure.SpineOverThreeLeaves

/-! # The pole singular-slice nullity of Theorem 15.69 at every scale, over CSR`(n, 3)`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`. The node is
`Thm1569PoleTopSingularNullStatement` (`Thm1569PoleTopNullProof.lean`, child 2 of the pole
null condition): `ν_{x₀; -r²}(𝒮_{-r²}) = 0` for every `r > 0`, `𝒮` the singular part of the
closed-top window limit (l.608).

## Route (`Δ = 3`, every scale)

At `Δ = 1` the source gives this only for almost every scale (l.5261). At `Δ ≥ 3`,
Theorem 15.28(b) (`Thm_SS_dimension_bound_limit` (b), l.4996, "for all `t ∈ I_∞ ∖ {0}`")
gives it at every scale:

* `𝒮_t` of the slab limit `R` has measure zero (Definition 3.19) at every `t < 0`
  (`box216_singularSlice_null_of_nullEvery`, from `Thm1528NullSliceEveryStatement` at
  `n = dim E`, `Δ = 3`, and Assumption 15.6 at `Δ = 3`);
* the closed-top window flow is `R.flow` restricted to `(a, 0]`: its kernels are those of
  `R.flow` (definitional), and a point at a window time that is regular in `R` is regular in the
  window (`isRegularPoint_restrict_iff`; `(a, 0]` is relatively open in `(-∞, 0]` and every one of
  its times is a left accumulation time). So the window singular slice at `-r²` lies in `𝒮_{-r²}`
  of `R`.

## Results

* `limitRowTopWindowPoint_mem_regularPart`: regular points of `R` at times in `(a, 0]` are
  regular in the closed-top window.
* `thm1569PoleTopSingularNull_of_nullSliceEvery`: the node over Assumption 15.6 at `Δ = 3` in
  every dimension (CSR`(n, 3)`, the `hcsr` binder of the `_of_csrThree` closers) and
  Theorem 15.28(b) at every time at `Δ = 3` (`Thm1528NullSliceEveryStatement`) as explicit
  binders.
* `thm1569PoleTopSingularNull_of_csrThree`: the same over CSR`(n, 3)` alone, the second binder
  discharged by the proved `thm1528NullSliceEvery`.
* `thm1569PoleTopSingularNull_of_spineLeaves`: the same over the three spine leaves
  (`canonicalSplittingRegularityThree_of_spineLeaves`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-- **Regular points of `R` at closed-top window times are regular in the closed-top window**
(`isRegularPoint_restrict_iff` for `(a, 0] ⊆ (-∞, 0]`). -/
theorem limitRowTopWindowPoint_mem_regularPart {E : Type uE} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (hR : R.times = Iic 0) (M : ℕ) {a : ℝ} (ha : a < 0)
    (z : (limitRowTopWindow Z φ R M a none).flow.SpaceTime)
    (hz : (⟨⟨z.time, z.time.2.2⟩, z.point⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart) :
    z ∈ (limitRowTopWindow Z φ R M a none).flow.regularPart := by
  have hmem : ∀ r : ℝ, r ≤ 0 → r ∈ R.times := fun r h => by rw [hR]; exact h
  have hJ : ((Iic (0 : ℝ) ∩ Ioc a 0) ∩ R.times).OrdConnected :=
    (ordConnected_Iic.inter ordConnected_Ioc).inter (by rw [hR]; exact ordConnected_Iic)
  have hopen : IsOpen (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioc a 0) ∩ R.times) :
      Set R.times) := by
    have he : (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioc a 0) ∩ R.times) : Set R.times) =
        {t : R.times | a < (t : ℝ)} := by
      ext t
      have ht0 : (t : ℝ) ≤ 0 := (Set.ext_iff.mp hR _).1 t.2
      exact ⟨fun h => h.1.2.1, fun h => ⟨⟨ht0, h, ht0⟩, t.2⟩⟩
    rw [he]
    exact isOpen_lt continuous_const continuous_subtype_val
  have hleft : ∀ t : ((Iic (0 : ℝ) ∩ Ioc a 0) ∩ R.times : Set ℝ),
      IsLeftAccumulationTime ((Iic (0 : ℝ) ∩ Ioc a 0) ∩ R.times) t := by
    intro t
    have h1 : a < (t : ℝ) := t.2.1.2.1
    have h2 : (t : ℝ) ≤ 0 := t.2.1.2.2
    refine isLeftAccumulationTime_of_ordConnected hJ t ⟨⟨(a + t) / 2, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩, ?_⟩
    · exact show (a + t) / 2 ≤ 0 by linarith
    · linarith
    · linarith
    · exact hmem _ (by linarith)
    · exact show (a + t) / 2 < (t : ℝ) by linarith
  exact (isRegularPoint_restrict_iff (F := R.flow) inter_subset_right hJ hopen hleft z).mpr hz

/-- **The pole singular-slice nullity at every scale, over CSR`(n, 3)` and Theorem 15.28(b)**
(l.608, l.4996). The base time `-r²` is negative, so the slice `𝒮_{-r²}` of `R` has measure zero
in the sense of Definition 3.19 (`box216_singularSlice_null_of_nullEvery` at `n = dim E`,
`Δ = 3`); the window kernel from `x` is that of `R.flow`, and a window point at `-r²` that is not
regular in the window is not regular in `R` (`limitRowTopWindowPoint_mem_regularPart`). -/
theorem thm1569PoleTopSingularNull_of_nullSliceEvery {E : Type uE} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hcsr : ∀ (n : ℕ) [NeZero n], CanonicalSplittingRegularity.{u} n 3)
    (hnull : Thm1528NullSliceEveryStatement.{u} E (Module.finrank ℝ E) 3) :
    Thm1569PoleTopSingularNullStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ _ a ha M _ x hx r hr hbase
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hneg : (x.time : ℝ) - r ^ 2 < 0 := by rw [hx]; linarith
  have hts : (⟨(x.time : ℝ) - r ^ 2, hbase.2⟩ : R.times) < ⟨x.time, x.time.2.2⟩ := by
    change (x.time : ℝ) - r ^ 2 < x.time
    linarith
  have h0 := box216_singularSlice_null_of_nullEvery hnull rfl
    (hcsr (Module.finrank ℝ E)) le_rfl hlim hZ ⟨(x.time : ℝ) - r ^ 2, hbase.2⟩ hneg
    ⟨x.time, x.time.2.2⟩ hts x.point
  refine measure_mono_null ?_ h0
  intro y hy hreg
  exact hy (limitRowTopWindowPoint_mem_regularPart Z φ R hZ.2.1 M ha _ hreg)

/-- **The pole singular-slice nullity at every scale over CSR`(n, 3)` alone**: Theorem 15.28(b)
at every time is the proved `thm1528NullSliceEvery`. -/
theorem thm1569PoleTopSingularNull_of_csrThree {E : Type uE} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hcsr : ∀ (n : ℕ) [NeZero n], CanonicalSplittingRegularity.{u} n 3) :
    Thm1569PoleTopSingularNullStatement.{u} E :=
  thm1569PoleTopSingularNull_of_nullSliceEvery hcsr thm1528NullSliceEvery

/-- **The pole singular-slice nullity at every scale over the three spine leaves** A
(`CentredPastFlatChartsStatementGen`), C (`CentredForwardCoordinatesStatementGen` at
`fiberFloorGen (n - 2)`) and hDevWA (`WeakBckwdsFlatDevelopmentWAStatement`), through
`canonicalSplittingRegularityThree_of_spineLeaves`. -/
theorem thm1569PoleTopSingularNull_of_spineLeaves {E : Type uE} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hA : ∀ n : ℕ, 2 ≤ n →
      CentredPastFlatChartsStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n)
    (hC : ∀ n : ℕ, 2 ≤ n →
      CentredForwardCoordinatesStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n
        (fiberFloorGen (n - 2)))
    (hDevWA : ∀ n : ℕ, 2 ≤ n →
      WeakBckwdsFlatDevelopmentWAStatement.{u} (EuclideanSpace ℝ (Fin n))) :
    Thm1569PoleTopSingularNullStatement.{u} E :=
  thm1569PoleTopSingularNull_of_csrThree
    (canonicalSplittingRegularityThree_of_spineLeaves hA hC hDevWA)

end RicciFlow.Bamler.Structure
