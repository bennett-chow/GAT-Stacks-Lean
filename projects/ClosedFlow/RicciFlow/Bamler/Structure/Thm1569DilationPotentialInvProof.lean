/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569DilationModelSplit
import RicciFlow.Bamler.Structure.Thm1569RegularSliceDenseProof

/-! # Theorem 15.69, child (2-pot): invariance of the potential measure (J751)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69, proof l.5730–5732 (the
soliton model's `map_probability`, journal Def. 3.42(2)).

The frozen child `Thm1569DilationPotentialInvStatement` (`Thm1569DilationModelSplit.lean`,
`(ψ_s)_* ν_{x₀;s} = (ψ_t)_* ν_{x₀;t}`) is split into

* (2-pot-S) `thm1569Neg_conjugate_restrict_regular` (proved here): `ν_t|ℛ_t = ν_t` at every
  `t < 0`, from the proved `limitRow_conjugate_singularSlice_null` (Thm 15.28(b), `Δ ≥ 3`);
* (2-pot-U) `Thm1569DilationPotentialRegularStatement`: the transported regular parts
  agree, `(ψ_s)_* (ν_s|ℛ_s) = (ψ_t)_* (ν_t|ℛ_t)`.

`thm1569DilationPotentialInv_of_regular` is the glue. `thm1569DilationModel_of_regular_kernel`
closes child (2) `Thm1569DilationModelStatement` over (2-pot-U) and (2-ker)
`Thm1569DilationKernelRegularStatement` only, with child (3) filled by the proved
`thm1569RegularSliceDense`.

(2-pot-U) is localized in turn: `thm1569DilationPotentialRegular_of_local` proves it from the
open child (2-pot-U-loc) `Thm1569DilationPotentialLocalStatement` (agreement on an open
neighbourhood of each point of `U`), by the generic Lindelöf gluing
`measure_eq_of_restrict_eq_nhds` and `thm1569_map_restrict_regular_compl_eq_zero` (both
transported measures are carried by every open `V ⊇ U`). `thm1569DilationModel_of_local_kernel`
closes child (2) over (2-pot-U-loc) and (2-ker).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **(2-pot-S): `ν_t` is carried by `ℛ_t` at every `t < 0`** (Theorem 15.28(b), `Δ ≥ 3`). For
the negative-time restriction of a limit-row slab limit, restricting the distinguished conjugate
heat flow to the regular part of the slice does not change it
(`limitRow_conjugate_singularSlice_null`; no measurability of `ℛ_t` is needed). -/
theorem thm1569Neg_conjugate_restrict_regular {n Δ : ℕ} [NeZero (Module.finrank ℝ E)]
    (hn : Module.finrank ℝ E = n) (hΔ : CanonicalSplittingRegularity.{u} n Δ) (h3 : 3 ≤ Δ)
    {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))}
    (hZ : IsLimitRowSlabLimit Z φ R C) (t : (thm1569Neg R).times) :
    ((thm1569Neg R).conjugate.probability t : Measure ((thm1569Neg R).flow.Slice t)).restrict
        {x | (⟨⟨t, t.2.2⟩, x⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart} =
      ((thm1569Neg R).conjugate.probability t : Measure ((thm1569Neg R).flow.Slice t)) := by
  refine Measure.restrict_eq_self_of_ae_mem ?_
  rw [ae_iff]
  exact limitRow_conjugate_singularSlice_null hn hΔ h3 hlim hZ ⟨t, t.2.2⟩ t.2.1

variable (E) in
/-- **Child (2-pot-U): the transported regular parts of `ν_{x₀}` agree** (TeX l.5731; journal
Def. 3.42(2) on `ℛ`). In the setting of `Thm1569DilationPotentialInvStatement`, for all
`s, t < 0`, `(ψ_s)_* (ν_{x₀;s}|ℛ_s) = (ψ_t)_* (ν_{x₀;t}|ℛ_t)`.

*Why true.* `R.conjugate = ν_{x₀;·}` (`𝒳_0 = {x₀}`), and on `ℛ_t` it has density
`K(x₀;·) = (4π|t|)^{-n/2} e^{-f}` with respect to `dg_t` (Bamler II Thm 9.12(f); in charts
`comap_eq_withDensity_regularPartConjugateDensity`). By the clauses, `D = ψ_s⁻¹ ∘ ψ_t` maps `ℛ_t`
bijectively onto `ℛ_s` along the flow lines of `∂_𝔱 - ∇f`, smoothly in regular charts (smooth
dependence of the flow on initial data). Along a flow line `f` is constant
(`thm1569DilationPotential'`), and `∂_σ dg - L_{∇f} dg = -(R + Δf) dg = -(n/2τ) dg` (trace of
(15.70), `thm1569PotentialTrace`), so `D^* dg_s = (s/t)^{n/2} dg_t` while
`(4π|s|)^{-n/2} = (s/t)^{-n/2} (4π|t|)^{-n/2}`: the density measure `K dg` is `D`-invariant.
Est. 150–250 lines (split: chart change of variables for `D`; local agreement on chart domains;
gluing over a countable cover of the open `ℛ_t`, `isOpen_regularPart`). -/
def Thm1569DilationPotentialRegularStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 4 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow n x₀ → Thm1569ScalarEq R.flow n x₀ W →
        Thm1569KernelIdentity R.flow n x₀ → Thm1569Complete R.flow n x₀ →
        ∀ (X : Type u) [MetricSpace X] [MeasurableSpace X] [BorelSpace X], CompleteSpace X →
        ∀ (ψ : ∀ t : (thm1569Neg R).times,
            (thm1569Neg R).flow.Slice t ≃ᵢ ScaledMetric (solitonScale t) X) (U : Set X),
          Thm1569DilationClauses R n x₀ ψ U →
          ∀ s t : (thm1569Neg R).times,
            (((thm1569Neg R).conjugate.probability s :
                Measure ((thm1569Neg R).flow.Slice s)).restrict
                {x | (⟨⟨s, s.2.2⟩, x⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart}).map
                (fun x => (ψ s x).val) =
              (((thm1569Neg R).conjugate.probability t :
                Measure ((thm1569Neg R).flow.Slice t)).restrict
                {x | (⟨⟨t, t.2.2⟩, x⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart}).map
                (fun x => (ψ t x).val)

/-- **`Thm1569DilationPotentialInvStatement` over (2-pot-U).** The singular parts are null
(2-pot-S, `thm1569Neg_conjugate_restrict_regular`), so each `ν_t` equals its restriction to
`ℛ_t`. -/
theorem thm1569DilationPotentialInv_of_regular {n Δ : ℕ}
    (hReg : Thm1569DilationPotentialRegularStatement.{u} E n Δ) :
    Thm1569DilationPotentialInvStatement.{u} E n Δ := by
  intro _ hn hcsr hΔ Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hcomp X _ _ _ hX ψ U hcl s t
  have h := hReg hn hcsr hΔ Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hcomp X hX ψ U hcl s t
  rwa [thm1569Neg_conjugate_restrict_regular hn hcsr (by omega) hlim hZ s,
    thm1569Neg_conjugate_restrict_regular hn hcsr (by omega) hlim hZ t] at h

/-- **Child (2) `Thm1569DilationModelStatement` over (2-pot-U) and (2-ker) only.** Child (3)
is the proved `thm1569RegularSliceDense`; (2-pot) is `thm1569DilationPotentialInv_of_regular`. -/
theorem thm1569DilationModel_of_regular_kernel {n Δ : ℕ}
    (hReg : Thm1569DilationPotentialRegularStatement.{u} E n Δ)
    (hKer : Thm1569DilationKernelRegularStatement.{u} E n Δ) :
    Thm1569DilationModelStatement.{u} E n Δ :=
  thm1569DilationModel_of_children (thm1569DilationPotentialInv_of_regular hReg) hKer
    (thm1569RegularSliceDense (E := E))


/-! ## Localization of (2-pot-U) -/

/-- **Local-to-global for measures.** On a second-countable space, two measures that are both
carried by every open neighbourhood of `U` and agree near every point of `U` are equal
(Lindelöf: countably many neighbourhoods cover `U`). -/
theorem measure_eq_of_restrict_eq_nhds {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] {μ ν : Measure X} {U : Set X}
    (hμ : ∀ V, IsOpen V → U ⊆ V → μ Vᶜ = 0) (hν : ∀ V, IsOpen V → U ⊆ V → ν Vᶜ = 0)
    (hloc : ∀ y ∈ U, ∃ V, IsOpen V ∧ y ∈ V ∧ μ.restrict V = ν.restrict V) : μ = ν := by
  choose! V hVo hyV hVeq using hloc
  obtain ⟨T, hTU, hTc, hTeq⟩ := TopologicalSpace.isOpen_biUnion_countable U V hVo
  have hWo : IsOpen (⋃ y ∈ U, V y) := isOpen_biUnion hVo
  have hUW : U ⊆ ⋃ y ∈ U, V y := fun y hy => mem_biUnion hy (hyV y hy)
  have hμW : μ.restrict (⋃ y ∈ U, V y) = μ :=
    Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hμ _ hWo hUW)
  have hνW : ν.restrict (⋃ y ∈ U, V y) = ν :=
    Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hν _ hWo hUW)
  rw [← hμW, ← hνW, ← hTeq]
  exact (Measure.restrict_biUnion_congr hTc).2 fun y hy => hVeq y (hTU hy)

/-- The transported regular part `(ψ_t)_* (ν_t|ℛ_t)` is carried by every open `V ⊇ U`
(`ψ_t(ℛ_t) = U` by the clauses). -/
theorem thm1569_map_restrict_regular_compl_eq_zero {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {n : ℕ} {x₀ : R.flow.SpaceTime} {X : Type u} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X]
    {ψ : ∀ t : (thm1569Neg R).times,
      (thm1569Neg R).flow.Slice t ≃ᵢ ScaledMetric (solitonScale t) X} {U : Set X}
    (hcl : Thm1569DilationClauses R n x₀ ψ U) (t : (thm1569Neg R).times) {V : Set X}
    (hV : IsOpen V) (hUV : U ⊆ V) :
    ((((thm1569Neg R).conjugate.probability t :
        Measure ((thm1569Neg R).flow.Slice t)).restrict
        {x | (⟨⟨t, t.2.2⟩, x⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart}).map
        (fun x => (ψ t x).val)) Vᶜ = 0 := by
  have : NeZero (solitonScale t) := ⟨(solitonScale_pos t.2.1).ne'⟩
  have hm := (continuous_val_scaledIso (ψ t)).measurable
  rw [Measure.map_apply hm hV.measurableSet.compl,
    Measure.restrict_apply (hm hV.measurableSet.compl)]
  convert measure_empty (μ := ((thm1569Neg R).conjugate.probability t :
    Measure ((thm1569Neg R).flow.Slice t)))
  refine eq_empty_iff_forall_notMem.2 fun x ⟨hx, hreg⟩ => hx (hUV ((hcl.1 t _).1 ?_))
  rwa [ScaledMetric.mk_val, IsometryEquiv.symm_apply_apply]

variable (E) in
/-- **Child (2-pot-U-loc): local agreement of the transported regular parts.** In the setting of
`Thm1569DilationPotentialInvStatement`, for all `s, t < 0` every `y ∈ U` has an open
neighbourhood `V ⊆ X` on which `(ψ_s)_* (ν_s|ℛ_s)` and `(ψ_t)_* (ν_t|ℛ_t)` agree.

*Why true.* As for `Thm1569DilationPotentialRegularStatement`, chart by chart: take a regular
chart around `ψ_t⁻¹ y ∈ ℛ_t` and `V = ψ_t` of a small chart ball; the flow map
`D = ψ_s⁻¹ ∘ ψ_t` of `∂_𝔱 - ∇f` carries it diffeomorphically into a regular chart at time `s`;
the chart densities `K(x₀;·) dg` (`comap_eq_withDensity_regularPartConjugateDensity`) are
`D`-related since `f ∘ D = f` (`thm1569DilationPotential'`) and `D^* dg_s = (s/t)^{n/2} dg_t`
(trace of (15.70), `thm1569PotentialTrace`). Est. 150–250 lines. -/
def Thm1569DilationPotentialLocalStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 4 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow n x₀ → Thm1569ScalarEq R.flow n x₀ W →
        Thm1569KernelIdentity R.flow n x₀ → Thm1569Complete R.flow n x₀ →
        ∀ (X : Type u) [MetricSpace X] [MeasurableSpace X] [BorelSpace X], CompleteSpace X →
        ∀ (ψ : ∀ t : (thm1569Neg R).times,
            (thm1569Neg R).flow.Slice t ≃ᵢ ScaledMetric (solitonScale t) X) (U : Set X),
          Thm1569DilationClauses R n x₀ ψ U →
          ∀ s t : (thm1569Neg R).times, ∀ y ∈ U, ∃ V : Set X, IsOpen V ∧ y ∈ V ∧
            ((((thm1569Neg R).conjugate.probability s :
                Measure ((thm1569Neg R).flow.Slice s)).restrict
                {x | (⟨⟨s, s.2.2⟩, x⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart}).map
                (fun x => (ψ s x).val)).restrict V =
              ((((thm1569Neg R).conjugate.probability t :
                Measure ((thm1569Neg R).flow.Slice t)).restrict
                {x | (⟨⟨t, t.2.2⟩, x⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart}).map
                (fun x => (ψ t x).val)).restrict V

/-- **(2-pot-U) over (2-pot-U-loc)**: `X ≃ₜ 𝒳_s` is second countable, both transported measures
are carried by `U`, and `measure_eq_of_restrict_eq_nhds` glues the local agreement. -/
theorem thm1569DilationPotentialRegular_of_local {n Δ : ℕ}
    (hLoc : Thm1569DilationPotentialLocalStatement.{u} E n Δ) :
    Thm1569DilationPotentialRegularStatement.{u} E n Δ := by
  intro _ hn hcsr hΔ Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hcomp X _ _ _ hX ψ U hcl s t
  have : NeZero (solitonScale s) := ⟨(solitonScale_pos s.2.1).ne'⟩
  have : SecondCountableTopology X :=
    ((ψ s).toHomeomorph.trans (ScaledMetric.homeomorph _ X).symm).symm.secondCountableTopology
  exact measure_eq_of_restrict_eq_nhds
    (fun V hV hUV => thm1569_map_restrict_regular_compl_eq_zero hcl s hV hUV)
    (fun V hV hUV => thm1569_map_restrict_regular_compl_eq_zero hcl t hV hUV)
    (hLoc hn hcsr hΔ Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hcomp X hX ψ U hcl s t)

/-- **Child (2) `Thm1569DilationModelStatement` over (2-pot-U-loc) and (2-ker) only.** -/
theorem thm1569DilationModel_of_local_kernel {n Δ : ℕ}
    (hLoc : Thm1569DilationPotentialLocalStatement.{u} E n Δ)
    (hKer : Thm1569DilationKernelRegularStatement.{u} E n Δ) :
    Thm1569DilationModelStatement.{u} E n Δ :=
  thm1569DilationModel_of_regular_kernel (thm1569DilationPotentialRegular_of_local hLoc) hKer

end RicciFlow.Bamler.Structure
