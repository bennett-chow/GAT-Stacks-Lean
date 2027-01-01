/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569SurvivorTransportPrimeProof
import RicciFlow.Bamler.Structure.Thm1569SurvivorsOpenProof
import RicciFlow.Bamler.Structure.Thm1560SurvivorTransportProof
import RicciFlow.Bamler.Structure.Thm1560WorldlineProof

/-! # Theorem 15.69: the flow map of `∂_𝔱 - ∇f` between the base slices

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.69 (TeX l.5722–5724,
"again as in the proof of Theorem 15.60"), i.e. the survivor sets `S₁`, `S₂` of Claim 15.65
(TeX l.5537–5541) for the field `∂_𝔱 - ∇f`. This file proves Child 1
`Thm1569SurvivorFlowMapStatement'` (`Thm1569SurvivorTransportPrimeProof.lean`) as
`thm1569SurvivorFlowMap'`, with no open children.

## Proof

1. *Measurability*: the survivors are open in their slice (`thm1569_isOpen_survivors`), hence
   Borel.
2. *Pinned value* (`thm1569_survivor_exists_pinned`): for a survivor `y` at `s` until `s'`, the
   time-`s'` point `z` of its witnessing flow line is itself a survivor at `s'` until `s`, and
   every flow line through `y` at `s` passes through `z` at `s'`, by uniqueness of flow lines
   (`thm1569_flowLine_eqOn`) on the intersection of the two open time sets.
3. *Bijection* (`thm1569_survivorFlow_exists_equiv`): the pinned maps in the two directions are
   mutually inverse, since the witnessing flow line of `y` passes through the image of `y`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

section FlowMap

variable {R : MetricFlowPair.{u} (Iic (0 : ℝ))}

/-- **The pinned time-`s'` value of a survivor.** For a survivor `y` at `s` until `s'`, there is a
survivor `z` at `s'` until `s` such that every flow line of `∂_𝔱 - ∇f` through `y` at `s`, on an
open set of negative times containing `[s, s']`, passes through `z` at `s'`. -/
theorem thm1569_survivor_exists_pinned (hT : R.times = Iic 0) {n : ℕ} {x₀ : R.flow.SpaceTime}
    (hx₀ : (x₀.time : ℝ) = 0) {s s' : ℝ} (hs : s ∈ R.times) (hs' : s' ∈ R.times)
    (y : thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs s') :
    ∃ z : thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs' s,
      ∀ (J' : Set ℝ) (β : ℝ → R.flow.SpaceTime), IsOpen J' → uIcc s s' ⊆ J' → J' ⊆ Iio 0 →
        β s = ⟨⟨_, hs⟩, y⟩ → Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) β J' →
        β s' = ⟨⟨_, hs'⟩, z⟩ := by
  obtain ⟨J₀, β₀, ho, hsub, hneg, hβs, hfl⟩ := y.2
  have ht : (β₀ s').time = ⟨s', hs'⟩ := Subtype.ext (hfl s' (hsub right_mem_uIcc)).1
  have hz : (⟨⟨s', hs'⟩, thm1560SliceOf R.flow (β₀ s') ht⟩ : R.flow.SpaceTime) = β₀ s' :=
    thm1560_mk_sliceOf R.flow (β₀ s') ht
  have hmem : thm1560SliceOf R.flow (β₀ s') ht ∈
      thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs' s :=
    ⟨J₀, β₀, ho, by rw [uIcc_comm]; exact hsub, hneg, hz.symm, hfl⟩
  refine ⟨⟨_, hmem⟩, fun J' β ho' hsub' hneg' hβs' hfl' => ?_⟩
  have hEq := thm1569_flowLine_eqOn hT hx₀ (K := J₀ ∩ J') (ho.inter ho')
    (inter_subset_left.trans hneg) (hfl.mono inter_subset_left)
    (hfl'.mono inter_subset_right) isPreconnected_uIcc
    (subset_inter hsub hsub') left_mem_uIcc (hβs.trans hβs'.symm)
  rw [← hEq right_mem_uIcc]
  exact hz.symm

/-- **The flow map of `∂_𝔱 - ∇f` between two slices is a pinned bijection of survivors.** -/
theorem thm1569_survivorFlow_exists_equiv (hT : R.times = Iic 0) {n : ℕ}
    {x₀ : R.flow.SpaceTime} (hx₀ : (x₀.time : ℝ) = 0) {s s' : ℝ} (hs : s ∈ R.times)
    (hs' : s' ∈ R.times) :
    ∃ e : thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs s' ≃
        thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs' s,
      ∀ (y : thm1569Survivors R.flow (thm1569Potential R.flow n x₀) hs s') (J' : Set ℝ)
        (β : ℝ → R.flow.SpaceTime), IsOpen J' → uIcc s s' ⊆ J' → J' ⊆ Iio 0 →
        β s = ⟨⟨_, hs⟩, y⟩ → Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) β J' →
        β s' = ⟨⟨_, hs'⟩, e y⟩ := by
  choose g hg using thm1569_survivor_exists_pinned hT hx₀ hs hs' (n := n)
  choose g' hg' using thm1569_survivor_exists_pinned hT hx₀ hs' hs (n := n)
  refine ⟨⟨g, g', fun y => ?_, fun z => ?_⟩, hg⟩
  · obtain ⟨J₀, β₀, ho, hsub, hneg, hβs, hfl⟩ := y.2
    have h1 := hg y J₀ β₀ ho hsub hneg hβs hfl
    have h2 := hg' (g y) J₀ β₀ ho (by rw [uIcc_comm]; exact hsub) hneg h1 hfl
    exact Subtype.ext (thm1560_point_eq_of_mk_eq (h2.symm.trans hβs))
  · obtain ⟨J₀, β₀, ho, hsub, hneg, hβs, hfl⟩ := z.2
    have h1 := hg' z J₀ β₀ ho hsub hneg hβs hfl
    have h2 := hg (g' z) J₀ β₀ ho (by rw [uIcc_comm]; exact hsub) hneg h1 hfl
    exact Subtype.ext (thm1560_point_eq_of_mk_eq (h2.symm.trans hβs))

end FlowMap

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child 1 `Thm1569SurvivorFlowMapStatement'` (Theorem 15.69, flow map of `∂_𝔱 - ∇f`),
proved.** The pair's times are `(-∞, 0]` (`hZ.2.1`) and its regular charts are compatible
(`thm1560_compat`). The survivors are open (`thm1569_isOpen_survivors`), hence measurable, and
the pinned flow map is a bijection (`thm1569_survivorFlow_exists_equiv`). -/
theorem thm1569SurvivorFlowMap' {n Δ : ℕ} : Thm1569SurvivorFlowMapStatement'.{u} E n Δ := by
  intro _ _ _ _ _ _ _ _ _ _ hZ _ _ hx₀ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs₁ hs₂
  have hT := hZ.2.1
  exact ⟨(thm1569_isOpen_survivors hT hx₀ (thm1560_compat hZ) hs₁).measurableSet,
    (thm1569_isOpen_survivors hT hx₀ (thm1560_compat hZ) hs₂).measurableSet,
    thm1569_survivorFlow_exists_equiv hT hx₀ hs₁ hs₂⟩

/-! ## Child 2 `hPot` over the chain-rule child -/

variable (E) in
/-- **(P-1) The kernel along the two flow lines solves `k' = -(n/2) k / σ`** ((15.71), TeX l.5589).
In the setting of `Thm1569DilationPotentialStatement'`, for flow lines `γ` on an open `J` and `β`
on an open `J'` of negative times, `a > 0`, `σ ∈ J` with `(1+a)σ ∈ J'`, the function
`k(σ') = K(γ σ'; β((1+a)σ'))` has derivative `-(n/2) k(σ)/σ` at `σ`.

*Why true.* Near `σ`, lift `γ` to a regular chart `c₁` and `β` near `(1+a)σ` to a chart `c₀`;
the lifts solve `b' = -∇f` (`Thm1569IsFlowLine`). `K` read in `c₁ × c₀` is jointly smooth at
times `(1+a)σ < σ < 0` (`contMDiffOn_regularPartHeatKernel_chartProd`, `T = 0`), so by the chain
rule `k'(σ) = D₁ + (1+a) D₂` with `Dᵢ = ∂_t K - ⟨∇f, ∇K⟩` in the `i`-th variable. With
`τ₁ = -σ`, `τ₀ = -(1+a)σ`, `Thm1569KernelIdentity` reads `-σ (D₁ + (1+a) D₂) = (n/2) K`. Est.
150–250 lines (chain rule as in `hasDerivAt_timeSpace_comp`, `Thm1569FlowLinePotentialConstProof`,
applied on the product chart; `deriv` and `gradientFun` pairing identified with the partials). -/
def Thm1569DilationKernelDerivStatement' (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow n x₀ → Thm1569ScalarEq R.flow n x₀ W →
        Thm1569KernelIdentity R.flow n x₀ →
        ∀ (J : Set ℝ) (γ : ℝ → R.flow.SpaceTime), IsOpen J → J ⊆ Iio 0 →
          Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ J →
          ∀ a : ℝ, 0 < a → ∀ (J' : Set ℝ) (β : ℝ → R.flow.SpaceTime), IsOpen J' → J' ⊆ Iio 0 →
            Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) β J' →
            ∀ σ ∈ J, (1 + a) * σ ∈ J' →
              HasDerivAt (fun σ' => R.flow.regularPartHeatKernel (γ σ') (β ((1 + a) * σ')))
                (-((n : ℝ) / 2) * R.flow.regularPartHeatKernel (γ σ) (β ((1 + a) * σ)) / σ) σ

variable (E) in
/-- **(P-2) Child 2 `Thm1569DilationPotentialStatement'` over (P-1).** With `sᵢ = (1+a)σᵢ`
(`𝔱(γ σ) = σ`), the map `h(σ) = -log k(σ) - (n/2) log(4πa(-σ))` has derivative
`(n/2)/σ - (n/2)/σ = 0` on `[σ₁, σ₂] ⊆ J` (`k > 0` by `MetricFlowPair.regularPartHeatKernel_pos`),
hence is constant there. -/
theorem thm1569DilationPotential'_of_kernelDeriv {n Δ : ℕ}
    (hD : Thm1569DilationKernelDerivStatement'.{u} E n Δ) :
    Thm1569DilationPotentialStatement'.{u} E n Δ := by
  intro _ hn hCSR hΔ Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hscal hker J γ hJo hJc hJ0 hγ
    a ha σ₁ hσ₁ σ₂ hσ₂ J' β hJ'o hJ' hJ'0 hβ
  have hT : R.times = Iic 0 := hZ.2.1
  have e₁ : ((γ σ₁).time : ℝ) - a * -σ₁ = (1 + a) * σ₁ := by rw [(hγ σ₁ hσ₁).1]; ring
  have e₂ : ((γ σ₂).time : ℝ) - a * -σ₂ = (1 + a) * σ₂ := by rw [(hγ σ₂ hσ₂).1]; ring
  rw [e₁, e₂] at hJ'
  rw [e₁, e₂]
  have hDJ : uIcc σ₁ σ₂ ⊆ J := hJc.uIcc_subset hσ₁ hσ₂
  have h1a : 0 ≤ 1 + a := by linarith
  have hmem : ∀ σ ∈ uIcc σ₁ σ₂, (1 + a) * σ ∈ uIcc ((1 + a) * σ₁) ((1 + a) * σ₂) := by
    intro σ hσ
    rcases mem_uIcc.1 hσ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact mem_uIcc.2 (Or.inl ⟨mul_le_mul_of_nonneg_left h1 h1a,
        mul_le_mul_of_nonneg_left h2 h1a⟩)
    · exact mem_uIcc.2 (Or.inr ⟨mul_le_mul_of_nonneg_left h1 h1a,
        mul_le_mul_of_nonneg_left h2 h1a⟩)
  have hderiv : ∀ σ ∈ uIcc σ₁ σ₂, HasDerivAt (fun σ' =>
      -Real.log (R.flow.regularPartHeatKernel (γ σ') (β ((1 + a) * σ'))) -
        (n : ℝ) / 2 * Real.log (4 * Real.pi * (a * -σ'))) 0 σ := by
    intro σ hσ
    have hσJ := hDJ hσ
    have hσ0 : σ < 0 := hJ0 hσJ
    have hsJ' : (1 + a) * σ ∈ J' := hJ' (hmem σ hσ)
    have hk := hD hn hCSR hΔ Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hscal hker J γ hJo hJ0 hγ
      a ha J' β hJ'o hJ'0 hβ σ hσJ hsJ'
    have hpos : 0 < R.flow.regularPartHeatKernel (γ σ) (β ((1 + a) * σ)) := by
      refine R.regularPartHeatKernel_pos (thm1569_ordConnected_times hT)
        (thm1569_exists_lt_times hT) (hβ _ hsJ').2.1 ?_
      rw [(hβ _ hsJ').1, (hγ σ hσJ).1]
      have h3 : (1 + a) * σ = σ + a * σ := by ring
      have h4 := mul_neg_of_pos_of_neg ha hσ0
      linarith
    have hg : HasDerivAt (fun σ' : ℝ => 4 * Real.pi * (a * -σ')) (4 * Real.pi * (a * -1)) σ :=
      ((hasDerivAt_id' σ).neg.const_mul a).const_mul (4 * Real.pi)
    have hgpos : 0 < 4 * Real.pi * (a * -σ) :=
      mul_pos (mul_pos (by norm_num) Real.pi_pos) (mul_pos ha (neg_pos.2 hσ0))
    refine (((hk.log hpos.ne').neg).sub ((hg.log hgpos.ne').const_mul ((n : ℝ) / 2))).congr_deriv
      ?_
    have hk0 := hpos.ne'
    have hσne : σ ≠ 0 := hσ0.ne
    have ha0 : a ≠ 0 := ha.ne'
    have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  have hc := constant_of_has_deriv_right_zero (a := σ₁ ⊓ σ₂) (b := σ₁ ⊔ σ₂)
    (fun σ hσ => (hderiv σ hσ).continuousAt.continuousWithinAt)
    (fun σ hσ => (hderiv σ (Ico_subset_Icc_self hσ)).hasDerivWithinAt)
  exact (hc σ₂ right_mem_uIcc).trans (hc σ₁ left_mem_uIcc).symm

end RicciFlow.Bamler.Structure
