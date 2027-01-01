/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569DilationKernelSplit

/-! # Theorem 15.69, child (k-1): the dilation pullback of a regular heat solution (J779)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69, proof l.5730–5731 ("the flow
of `τ∂_𝔱 - τ∇f_∞` is a dilation on `ℛ`").

The frozen child `Thm1569DilationPullbackRegularStatement` (`Thm1569DilationKernelSplit.lean`)
asks: in the frozen setting, for `s, s' < 0` (`λ = s'/s > 0`) and a regular heat solution `v` from
`s'`, the pullback `v ∘ D_λ` (`thm1569DilationPullback`) is a regular heat solution from `s`.
`Thm1528RegularHeatSolution` has three clauses (bound, continuity, chart heat equation). Here:

* `thm1569DilationST`: the space-time dilation `z ↦ (λ𝔱z, ψ_{λ𝔱z}⁻¹ ψ_{𝔱z} z)` (the identity
  off `𝔱 < 0`), with `thm1569DilationPullback = v ∘ thm1569DilationST` at negative times.
* (p-0, proved) `thm1569DilationST_mem_regularPart`: by the regular-part clause
  (`ψ_τ(ℛ_τ) = U` for every `τ`), `D_λ` maps `ℛ_τ` into `ℛ_{λτ}`; with `s ≤ τ < 0 ⇒ s' ≤ λτ < 0`
  this gives the **bound clause** (`thm1569DilationPullback_bound`).
* (p-cont, child) `Thm1569DilationContinuousStatement`: `D_λ` is continuous on `ℛ_{<0}`. This
  gives the **continuity clause** (`thm1569DilationPullback_continuousOn`).
* (p-heat, child) `Thm1569DilationChartHeatStatement`: the chart heat clause transfers,
  `□(v ∘ D_λ) = λ (□v) ∘ D_λ`.
* glue: `thm1569DilationPullbackRegular_of_children`.

## Check of the children (Gaussian test)

`ℝⁿ`, `x₀ = (0,0)`, `f = |x|²/4τ`: flow lines of `∂_𝔱 - ∇f` are `x(σ) = |σ|^{1/2} y`, so
`D_λ(x, τ) = (λ^{1/2} x, λτ)`, a homeomorphism of `ℝⁿ × (-∞,0)` (p-cont), and for a solution `v`
of `∂_𝔱 v = Δv`, `w(x, τ) = v(λ^{1/2} x, λτ)` has `∂_τ w = λ (∂_𝔱 v)(D_λ ·) = λ (Δ v)(D_λ ·)
= Δ w` (p-heat).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The space-time dilation -/

open scoped Classical in
/-- **The space-time dilation `D_λ`** (`λ = s'/s`): `z ↦ (λ𝔱z, ψ_{λ𝔱z}⁻¹ ψ_{𝔱z} z)` at points
with `𝔱 z < 0` and `λ𝔱 z` a time of the flow; the identity elsewhere. -/
def thm1569DilationST (R : MetricFlowPair.{u} (Iic (0 : ℝ))) {X : Type u} [MetricSpace X]
    (ψ : ∀ t : (thm1569Neg R).times,
      (thm1569Neg R).flow.Slice t ≃ᵢ ScaledMetric (solitonScale t) X)
    (s s' : (thm1569Neg R).times) (z : R.flow.SpaceTime) : R.flow.SpaceTime :=
  if h : (z.time : ℝ) < 0 ∧ (s' : ℝ) / s * z.time ∈ R.times then
    ⟨⟨(s' : ℝ) / s * z.time, h.2⟩,
      sliceDilation ψ ⟨z.time, h.1, z.time.2⟩
        ⟨(s' : ℝ) / s * z.time, mul_neg_of_pos_of_neg (div_pos_of_neg_of_neg s'.2.1 s.2.1) h.1,
          h.2⟩ z.point⟩
  else z

/-- The pullback is `v ∘ D_λ` at points with `𝔱 z < 0` and `λ𝔱 z` a time of the flow. -/
theorem thm1569DilationPullback_eq_comp (R : MetricFlowPair.{u} (Iic (0 : ℝ))) {X : Type u}
    [MetricSpace X] (ψ : ∀ t : (thm1569Neg R).times,
      (thm1569Neg R).flow.Slice t ≃ᵢ ScaledMetric (solitonScale t) X)
    (s s' : (thm1569Neg R).times) (v : R.flow.SpaceTime → ℝ) (z : R.flow.SpaceTime)
    (h : (z.time : ℝ) < 0 ∧ (s' : ℝ) / s * z.time ∈ R.times) :
    thm1569DilationPullback R ψ s s' v z = v (thm1569DilationST R ψ s s' z) := by
  unfold thm1569DilationPullback thm1569DilationST
  rw [dite_eq_left h, dite_eq_left h]

/-- The time of `D_λ z` is `λ𝔱z`. -/
theorem thm1569DilationST_time (R : MetricFlowPair.{u} (Iic (0 : ℝ))) {X : Type u}
    [MetricSpace X] (ψ : ∀ t : (thm1569Neg R).times,
      (thm1569Neg R).flow.Slice t ≃ᵢ ScaledMetric (solitonScale t) X)
    (s s' : (thm1569Neg R).times) (z : R.flow.SpaceTime)
    (h : (z.time : ℝ) < 0 ∧ (s' : ℝ) / s * z.time ∈ R.times) :
    ((thm1569DilationST R ψ s s' z).time : ℝ) = (s' : ℝ) / s * z.time := by
  unfold thm1569DilationST
  rw [dite_eq_left h]

/-- **(p-0) `D_λ` preserves `ℛ`** (regular-part clause: `ψ_τ(ℛ_τ) = U = ψ_{λτ}(ℛ_{λτ})`). -/
theorem thm1569DilationST_mem_regularPart {R : MetricFlowPair.{u} (Iic (0 : ℝ))} {n : ℕ}
    {x₀ : R.flow.SpaceTime} {X : Type u} [MetricSpace X]
    {ψ : ∀ t : (thm1569Neg R).times,
      (thm1569Neg R).flow.Slice t ≃ᵢ ScaledMetric (solitonScale t) X} {U : Set X}
    (hcl : Thm1569DilationClauses R n x₀ ψ U) (s s' : (thm1569Neg R).times)
    (z : R.flow.SpaceTime) (hz : z ∈ R.flow.regularPart)
    (h : (z.time : ℝ) < 0 ∧ (s' : ℝ) / s * z.time ∈ R.times) :
    thm1569DilationST R ψ s s' z ∈ R.flow.regularPart := by
  obtain ⟨⟨τ, hτ⟩, p⟩ := z
  unfold thm1569DilationST
  rw [dite_eq_left h]
  set τ' : (thm1569Neg R).times :=
    ⟨(s' : ℝ) / s * τ, mul_neg_of_pos_of_neg (div_pos_of_neg_of_neg s'.2.1 s.2.1) h.1, h.2⟩
  have hU : ((ψ ⟨τ, h.1, hτ⟩ p).val) ∈ U := by
    refine (hcl.1 ⟨τ, h.1, hτ⟩ _).1 ?_
    rw [show (ψ ⟨τ, h.1, hτ⟩).symm (ScaledMetric.mk (ψ ⟨τ, h.1, hτ⟩ p).val) = p from
      (ψ ⟨τ, h.1, hτ⟩).symm_apply_apply p]
    exact hz
  exact (hcl.1 τ' _).2 hU

/-! ## The chart heat clause and the children -/

/-- The third clause of `Thm1528RegularHeatSolution` (verbatim): in every regular chart, at
interior chart times `σ ∈ (t', 0)`, `u` is jointly smooth with `∂_σ u = Δ_{g_σ} u`. -/
def Thm1569ChartHeatClause {I : Set ℝ} (F : MetricFlow.{u} I) (t' : ℝ) (u : F.SpaceTime → ℝ) :
    Prop :=
  ∀ c : F.RegularChart,
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 c.dim)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × c.Carrier => c.chartValue u q.1 q.2)
      {q | q.1 ∈ interior c.times ∧ t' < q.1 ∧ q.1 < 0} ∧
    ∀ s ∈ interior c.times, t' < s → s < 0 → ∀ p : c.Carrier,
      HasDerivAt (fun σ => c.chartValue u σ p)
        (sliceLaplacian c.metric s (c.chartValue u s) p) s

variable (E) in
/-- **Child (p-cont): `D_λ` is continuous on `ℛ_{<0}`** (TeX l.5730). In the setting of
`Thm1569DilationPullbackRegularStatement`, for `s, s' < 0` the space-time dilation
`thm1569DilationST` is continuous on `{z ∈ ℛ, 𝔱 z < 0}` (natural space-time topology).

*Why true.* Near `z ∈ ℛ_τ`, `τ < 0`, take regular charts `c ∋ z`, `c' ∋ D_λ z` (`D_λ z ∈ ℛ` by
the clauses). By the flow-line clause and uniqueness of flow lines (`thm1569_flowLine_eqOn`),
`D_λ(c(q, σ))` is the point at time `λσ` of the flow line of `∂_𝔱 - ∇f` through `c(q, σ)`, i.e.
`c'(Φ(σ, q, λσ), λσ)` with `Φ` the time-dependent chart flow, jointly smooth in the initial time,
the initial point and the end time (`exists_smooth_timeDependent_localFlow_fd`, chained along the
compact segment `[σ, λσ]` as in `thm1569FlowSmoothBetween_of_flowLine` and
`thm1569_flowMap_continuousAt`). Charts are open embeddings, so `D_λ` is continuous at `z`.
Est. 120–200 lines (the joint-in-start-time version of `thm1569FlowMapJointContinuity`). -/
def Thm1569DilationContinuousStatement (n Δ : ℕ) : Prop :=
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
        ∀ (X : Type u) [MetricSpace X], CompleteSpace X →
        ∀ (ψ : ∀ t : (thm1569Neg R).times,
            (thm1569Neg R).flow.Slice t ≃ᵢ ScaledMetric (solitonScale t) X) (U : Set X),
          Thm1569DilationClauses R n x₀ ψ U →
          ∀ s s' : (thm1569Neg R).times,
            ContinuousOn (thm1569DilationST R ψ s s')
              {z | z ∈ R.flow.regularPart ∧ (z.time : ℝ) < 0}

variable (E) in
/-- **Child (p-heat): the chart heat clause transfers under `D_λ`** (TeX l.5730;
`□(v ∘ D_λ) = λ (□v) ∘ D_λ`). In the setting of `Thm1569DilationPullbackRegularStatement`, for
`s, s' < 0` (`λ = s'/s`) and `v` with the chart heat clause from `s'`, the pullback
`thm1569DilationPullback R ψ s s' v` has the chart heat clause from `s`.

*Why true.* Fix a regular chart `c`, `σ₀ ∈ interior c.times ∩ (s, 0)` and `p₀`. As in the
continuity child, near `(σ₀, p₀)`, `D_λ(c(q, σ)) = c'(Θ(σ, q), λσ)` for a regular chart `c'` and a
jointly smooth `Θ`, with `λσ ∈ interior c'.times ∩ (s', 0)`; so the chart value of the pullback is
`(σ, q) ↦ c'.chartValue v (λσ) (Θ(σ, q))`, smooth by the clause for `v`.
(p-2) *drift cancellation*: `∂_σ Θ(σ, q) = λ V(λσ, Θ) - dΦ_{σ→λσ}(V(σ, q))` with
`V = -∇f`; by (FM-g) `Φ^* g_{λσ} = λ g_σ` and `f ∘ Φ = f` (`f` is constant along flow lines),
`dΦ(∇_{g_σ} f) = λ ∇_{g_{λσ}} f`, so `∂_σ Θ = 0` and `∂_σ (v ∘ D_λ) = λ (∂_𝔱 v) ∘ D_λ`.
(p-1) *Laplacian under a homothety*: `Θ(σ, ·)^* g'_{λσ} = λ g_σ` gives
`Δ_{g_σ}(w ∘ Θ) = λ (Δ_{g'_{λσ}} w) ∘ Θ` (locality of the Laplacian in a neighbourhood of `q`).
Hence `∂_σ (v ∘ D_λ) = λ (Δ v) ∘ D_λ = Δ_{g_σ}(v ∘ D_λ)`. Gaussian check: `D_λ(x, σ) =
(λ^{1/2}x, λσ)`, `Θ` independent of `σ`. Est. 200–300 lines (split: (p-1) Laplacian of a
homothety pullback; (p-2) local chart representation `Θ` with `∂_σ Θ = 0` and `Θ^* g' = λ g`;
(p-3) assembly with chart locality of `sliceLaplacian`). -/
def Thm1569DilationChartHeatStatement (n Δ : ℕ) : Prop :=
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
        ∀ (X : Type u) [MetricSpace X], CompleteSpace X →
        ∀ (ψ : ∀ t : (thm1569Neg R).times,
            (thm1569Neg R).flow.Slice t ≃ᵢ ScaledMetric (solitonScale t) X) (U : Set X),
          Thm1569DilationClauses R n x₀ ψ U →
          ∀ (s s' : (thm1569Neg R).times) (v : R.flow.SpaceTime → ℝ),
            Thm1569ChartHeatClause R.flow s' v →
            Thm1569ChartHeatClause R.flow s (thm1569DilationPullback R ψ s s' v)

/-! ## The glue -/

/-- `𝔱 z < 0` puts `z` in the domain of `D_λ` (`R.times = Iic 0`). -/
theorem thm1569Dilation_dom {R : MetricFlowPair.{u} (Iic (0 : ℝ))} (hR : R.times = Iic 0)
    (s s' : (thm1569Neg R).times) (z : R.flow.SpaceTime) (hz : (z.time : ℝ) < 0) :
    (z.time : ℝ) < 0 ∧ (s' : ℝ) / s * z.time ∈ R.times := by
  refine ⟨hz, (Set.ext_iff.1 hR _).2 ?_⟩
  exact (mul_neg_of_pos_of_neg (div_pos_of_neg_of_neg s'.2.1 s.2.1) hz).le

/-- **`D_λ` maps `ℛ_{[s,0)}` into `ℛ_{[s',0)}`** (p-0 and `s ≤ τ < 0 ⇒ s' ≤ λτ < 0`). -/
theorem thm1569DilationST_mapsTo {R : MetricFlowPair.{u} (Iic (0 : ℝ))} (hR : R.times = Iic 0)
    {n : ℕ} {x₀ : R.flow.SpaceTime} {X : Type u} [MetricSpace X]
    {ψ : ∀ t : (thm1569Neg R).times,
      (thm1569Neg R).flow.Slice t ≃ᵢ ScaledMetric (solitonScale t) X} {U : Set X}
    (hcl : Thm1569DilationClauses R n x₀ ψ U) (s s' : (thm1569Neg R).times) :
    MapsTo (thm1569DilationST R ψ s s')
      {z | z ∈ R.flow.regularPart ∧ (s : ℝ) ≤ z.time ∧ (z.time : ℝ) < 0}
      {z | z ∈ R.flow.regularPart ∧ (s' : ℝ) ≤ z.time ∧ (z.time : ℝ) < 0} := by
  intro z ⟨hz, hsz, hz0⟩
  have hd := thm1569Dilation_dom hR s s' z hz0
  have ht := thm1569DilationST_time R ψ s s' z hd
  have hlam : 0 < (s' : ℝ) / s := div_pos_of_neg_of_neg s'.2.1 s.2.1
  refine ⟨thm1569DilationST_mem_regularPart hcl s s' z hz hd, ?_, ?_⟩
  · rw [ht]
    calc (s' : ℝ) = s' / s * s := (div_mul_cancel₀ (s' : ℝ) s.2.1.ne).symm
      _ ≤ s' / s * z.time := mul_le_mul_of_nonneg_left hsz hlam.le
  · rw [ht]
    exact mul_neg_of_pos_of_neg hlam hz0

/-- **`Thm1569DilationPullbackRegularStatement` over (p-cont) and (p-heat).** Bound: (p-0) and
the bound of `v`; continuity: `v ∘ D_λ` with (p-cont); chart heat clause: (p-heat). -/
theorem thm1569DilationPullbackRegular_of_children {n Δ : ℕ}
    (hCont : Thm1569DilationContinuousStatement.{u} E n Δ)
    (hHeat : Thm1569DilationChartHeatStatement.{u} E n Δ) :
    Thm1569DilationPullbackRegularStatement.{u} E n Δ := by
  intro _ hn hcsr hΔ Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hcomp X _ hX ψ U hcl s s' v
    hv
  have hR : R.times = Iic 0 := hZ.2.1
  obtain ⟨⟨B, hvB⟩, hvc, hvh⟩ := hv
  have hmaps := thm1569DilationST_mapsTo hR hcl s s'
  have hsub : {z : R.flow.SpaceTime | z ∈ R.flow.regularPart ∧ (s : ℝ) ≤ z.time ∧
      (z.time : ℝ) < 0} ⊆ {z | z ∈ R.flow.regularPart ∧ (z.time : ℝ) < 0} :=
    fun z hz => ⟨hz.1, hz.2.2⟩
  refine ⟨⟨B, fun z hz hsz hz0 => ?_⟩, ?_,
    hHeat hn hcsr hΔ Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hcomp X hX ψ U hcl s s' v
      hvh⟩
  · rw [thm1569DilationPullback_eq_comp R ψ s s' v z (thm1569Dilation_dom hR s s' z hz0)]
    obtain ⟨h1, h2, h3⟩ := hmaps ⟨hz, hsz, hz0⟩
    exact hvB _ h1 h2 h3
  · have hD := (hCont hn hcsr hΔ Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hcomp X hX ψ U
      hcl s s').mono hsub
    refine (hvc.comp hD hmaps).congr fun z hz => ?_
    exact thm1569DilationPullback_eq_comp R ψ s s' v z (thm1569Dilation_dom hR s s' z hz.2.2)

end RicciFlow.Bamler.Structure
