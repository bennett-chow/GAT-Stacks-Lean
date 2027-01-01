/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569SelfSimilar
import RicciFlow.Bamler.Structure.NashSupportRowPrime

/-! # Theorem 15.69, completeness of `∂_𝔱 - ∇f` (`Δ ≥ 3`), over named children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69 (`Thm_limit_from_selfsimilar`,
TeX l.5581), proof paragraph "Next, suppose that `Δ ≥ 3`" (TeX l.5722–5726), which refers to the
proof of Theorem 15.60 (Claim `Cl_traj_dt_exist_unti_t_star`, TeX l.5506–5571) and to
`Thm_NN_in_limit` (Theorem 15.45, TeX l.5245).

The frozen statement `Thm1569CompletenessStatement` (`Thm1569SelfSimilar.lean`) is closed in
`thm1569Completeness_of_children` over three children and Lane B's primed Theorem 15.45(b):

* `Thm1569LocalFlowLineStatement` — local existence of a flow line of `∂_𝔱 - ∇f` through each
  regular point at a negative time (ODE in a regular chart);
* `Thm1569EntropyConstancyStatement` — `σ ↦ 𝒩_{γ σ}(a |σ|)` is constant along every flow line on
  an open interval (TeX l.5723–5724, via (15.71) and the Claim 15.65 argument, `Δ ≥ 3`);
* `Thm1569ContinuationStatement` — a flow line on an open interval `J ⊊ (-∞, 0)` along which
  these entropies are constant extends to a strictly larger open interval (TeX l.5725, via
  Theorem 15.45(b),(c) and Lemma 15.27(b4)).

## The glue (proved here)

Flow-line pieces through `x` (`Thm1569Piece`: an open interval `J ∋ 𝔱(x)` inside `(-∞, 0)`
and a flow line on `J` through `x`) are preordered by extension. Unions of chains are pieces
(`Thm1569IsFlowLine` is local in time: `thm1569IsFlowLine_congr`), so by Zorn's lemma
(`exists_maximal_of_chains_bounded`) there is a maximal piece; by continuation its interval is
`(-∞, 0)`. No uniqueness of flow lines is used in the glue.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Locality of flow lines -/

section Local

variable {I : Set ℝ} {F : MetricFlow.{u} I} {f : F.SpaceTime → ℝ}

/-- Flow lines restrict to smaller time sets. -/
theorem Thm1569IsFlowLine.mono {γ : ℝ → F.SpaceTime} {J J' : Set ℝ}
    (h : Thm1569IsFlowLine F f γ J) (hJ : J' ⊆ J) : Thm1569IsFlowLine F f γ J' :=
  fun σ hσ => h σ (hJ hσ)

/-- Being a flow line at the times `J` depends only on the germs of `γ` at the points of `J`. -/
theorem thm1569IsFlowLine_congr {γ γ' : ℝ → F.SpaceTime} {J : Set ℝ}
    (h : Thm1569IsFlowLine F f γ J) (hγ : ∀ σ ∈ J, γ' =ᶠ[𝓝 σ] γ) :
    Thm1569IsFlowLine F f γ' J := by
  intro σ hσ
  obtain ⟨ht, hr, hc⟩ := h σ hσ
  have e : γ' σ = γ σ := (hγ σ hσ).eq_of_nhds
  refine ⟨e ▸ ht, e ▸ hr, ?_⟩
  intro c hσc p hp
  obtain ⟨β, hβ, hev, hd⟩ := hc c hσc p (hp.trans e)
  refine ⟨β, hβ, ?_, hd⟩
  filter_upwards [hev, hγ σ hσ] with σ' h1 h2 hmem
  rw [h1 hmem, h2]

/-- A flow-line piece through `x`: an open interval `J ∋ 𝔱(x)` of negative times and a flow line
`γ` of `∂_𝔱 - ∇f` on `J` through `x`. -/
structure Thm1569Piece (F : MetricFlow.{u} I) (f : F.SpaceTime → ℝ) (x : F.SpaceTime) where
  /-- The time interval. -/
  J : Set ℝ
  /-- The curve. -/
  γ : ℝ → F.SpaceTime
  isOpen : IsOpen J
  ordConnected : J.OrdConnected
  mem : (x.time : ℝ) ∈ J
  sub : J ⊆ Iio 0
  start : γ x.time = x
  flow : Thm1569IsFlowLine F f γ J

/-- **The Zorn glue.** If some flow line through `x` lives on an open interval of negative times,
and every flow line through `x` on an open interval `J ⊊ (-∞, 0)` extends to a strictly larger
open interval, then some flow line through `x` lives on all of `(-∞, 0)`. -/
theorem thm1569_exists_flowLine_Iio (x : F.SpaceTime)
    (hloc : ∃ J : Set ℝ, IsOpen J ∧ J.OrdConnected ∧ (x.time : ℝ) ∈ J ∧ J ⊆ Iio 0 ∧
      ∃ γ : ℝ → F.SpaceTime, γ x.time = x ∧ Thm1569IsFlowLine F f γ J)
    (hext : ∀ (J : Set ℝ) (γ : ℝ → F.SpaceTime), IsOpen J → J.OrdConnected →
      (x.time : ℝ) ∈ J → J ⊆ Iio 0 → J ≠ Iio 0 → γ x.time = x → Thm1569IsFlowLine F f γ J →
      ∃ (J' : Set ℝ) (γ' : ℝ → F.SpaceTime), IsOpen J' ∧ J'.OrdConnected ∧ J ⊂ J' ∧
        J' ⊆ Iio 0 ∧ EqOn γ' γ J ∧ Thm1569IsFlowLine F f γ' J') :
    ∃ γ : ℝ → F.SpaceTime, γ x.time = x ∧ Thm1569IsFlowLine F f γ (Iio 0) := by
  classical
  obtain ⟨J₀, hJ₀o, hJ₀c, hx₀, hJ₀s, γ₀, hγ₀, hfl₀⟩ := hloc
  let p₀ : Thm1569Piece F f x := ⟨J₀, γ₀, hJ₀o, hJ₀c, hx₀, hJ₀s, hγ₀, hfl₀⟩
  let r : Thm1569Piece F f x → Thm1569Piece F f x → Prop :=
    fun p q => p.J ⊆ q.J ∧ EqOn p.γ q.γ p.J
  have htrans : ∀ {a b c}, r a b → r b c → r a c := fun hab hbc =>
    ⟨hab.1.trans hbc.1, fun σ hσ => (hab.2 hσ).trans (hbc.2 (hab.1 hσ))⟩
  have hchain : ∀ c, IsChain r c → ∃ ub, ∀ a ∈ c, r a ub := by
    intro c hc
    by_cases hne : c.Nonempty
    · let J : Set ℝ := ⋃ p ∈ c, p.J
      let γ : ℝ → F.SpaceTime := fun σ => if h : ∃ p ∈ c, σ ∈ p.J then h.choose.γ σ else x
      have key : ∀ p ∈ c, ∀ σ ∈ p.J, γ σ = p.γ σ := by
        intro p hp σ hσ
        have h : ∃ p ∈ c, σ ∈ p.J := ⟨p, hp, hσ⟩
        simp only [γ, dite_eq_left h]
        obtain ⟨hq, hσq⟩ := h.choose_spec
        rcases eq_or_ne h.choose p with e | e
        · rw [e]
        rcases hc hq hp e with h1 | h1
        · exact h1.2 hσq
        · exact (h1.2 hσ).symm
      obtain ⟨p₁, hp₁⟩ := hne
      have hflow : Thm1569IsFlowLine F f γ J := by
        intro σ hσ
        obtain ⟨p, hp, hσp⟩ := mem_iUnion₂.1 hσ
        refine thm1569IsFlowLine_congr p.flow (fun σ' hσ' => ?_) σ hσp
        filter_upwards [p.isOpen.mem_nhds hσ'] with τ hτ using key p hp τ hτ
      have hord : J.OrdConnected := by
        refine ⟨fun a ha b hb => ?_⟩
        obtain ⟨p, hp, hap⟩ := mem_iUnion₂.1 ha
        obtain ⟨q, hq, hbq⟩ := mem_iUnion₂.1 hb
        have hsub : ∀ s ∈ c, a ∈ s.J → b ∈ s.J → Icc a b ⊆ J := fun s hs has hbs =>
          (s.ordConnected.out has hbs).trans (subset_iUnion₂ (s := fun p _ => p.J) s hs)
        rcases eq_or_ne p q with e | e
        · exact hsub q hq (e ▸ hap) hbq
        rcases hc hp hq e with h1 | h1
        · exact hsub q hq (h1.1 hap) hbq
        · exact hsub p hp hap (h1.1 hbq)
      refine ⟨⟨J, γ, isOpen_biUnion fun p _ => p.isOpen, hord,
        subset_iUnion₂ (s := fun p _ => p.J) p₁ hp₁ p₁.mem,
        iUnion₂_subset fun p _ => p.sub, (key p₁ hp₁ _ p₁.mem).trans p₁.start, hflow⟩,
        fun p hp => ⟨subset_iUnion₂ (s := fun p _ => p.J) p hp,
          fun σ hσ => (key p hp σ hσ).symm⟩⟩
    · exact ⟨p₀, fun a ha => absurd ⟨a, ha⟩ hne⟩
  obtain ⟨m, hm⟩ := exists_maximal_of_chains_bounded hchain htrans
  by_cases hJ : m.J = Iio 0
  · exact ⟨m.γ, m.start, hJ ▸ m.flow⟩
  · obtain ⟨J', γ', hJ'o, hJ'c, hss, hJ's, heq, hfl⟩ :=
      hext m.J m.γ m.isOpen m.ordConnected m.mem m.sub hJ m.start m.flow
    rw [Set.ssubset_def] at hss
    let q : Thm1569Piece F f x :=
      ⟨J', γ', hJ'o, hJ'c, hss.1 m.mem, hJ's, (heq m.mem).trans m.start, hfl⟩
    exact absurd (hm q ⟨hss.1, fun σ hσ => (heq hσ).symm⟩).1 hss.2

end Local

/-! ## Children

Each child is stated in the full setting of `Thm1569CompletenessStatement` (same binders, same
premises), so it is no stronger than what the source proves there. -/

variable (E) in
/-- **Child (local flow lines).** Source: implicit in TeX l.5723 ("any maximal trajectory `γ`
of `τ∂_𝔱 - τ∇f`"), and the trajectories of `∂_𝔱` in Claim 15.65 (TeX l.5506). *Why true:* `ℛ`
is covered by regular charts (Bamler II, Def. 9.1 / Thm 9.12), and in a regular chart `c` the
potential `f = -log K(x₀; ·) - (n/2) log(4πτ)` is smooth on `ℛ_{<0}` (Bamler II Thm 9.12(f):
`K(x₀; ·)` is smooth and positive on `ℛ_{<0}`, `x₀` at time `0`). So `∂_𝔱 - ∇f` is a smooth
time-dependent vector field in the chart, and Picard–Lindelöf gives a solution `β` through the
chart point of `x` on a short open time interval around `𝔱(x)`; its image `γ σ = c(β σ, σ)` is
a flow line in every other chart by uniqueness of ODE solutions under the smooth chart
transitions (regular charts of `R.flow` are mutually compatible: `R.flow` is `H`-concentrated,
so `transitionsTimeIndependent_of_isHConcentrated` applies, as in
`Setting.regularPartsCompatible'`). -/
def Thm1569LocalFlowLineStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  NashTransferCoreStatement.{u} E → (∀ [NeZero n], Lem1527Statement.{u, u} n Δ) →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow n x₀ → Thm1569ScalarEq R.flow n x₀ W →
        Thm1569KernelIdentity R.flow n x₀ →
        ∀ x ∈ R.flow.regularPart, (x.time : ℝ) < 0 →
          ∃ J : Set ℝ, IsOpen J ∧ J.OrdConnected ∧ (x.time : ℝ) ∈ J ∧ J ⊆ Iio 0 ∧
            ∃ γ : ℝ → R.flow.SpaceTime, γ x.time = x ∧
              Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ J

variable (E) in
/-- **Child (entropy constancy along flow lines, `Δ ≥ 3`).** Source: TeX l.5723–5724, "again
as in the proof of Theorem 15.60, we obtain that for any maximal trajectory `γ` of
`τ∂_𝔱 - τ∇f` and `a > 0` we have `d/ds 𝒩_{γ(s)}(a 𝔱(γ(s))) = 0`" (the scale is `a τ`,
`τ = -𝔱`). Here for any flow line of `∂_𝔱 - ∇f` on an open interval `J` of negative times,
reparametrised by time (`dσ/ds = τ`). *Why true:* by (15.70) the flow `Φ` of `τ∂_𝔱 - τ∇f` is a
parabolic dilation of `ℛ` (`Φ_s^* g_{e^{-s}t} = e^{-s} g_t`), and by (15.71) it carries
`K(γ(s); ·)` to `K(γ(s'); ·)` up to the factor `e^{n(s'-s)/2}`; as in Claim 15.65
(TeX l.5520–5571) the points of `ℛ_t` not surviving under `Φ` carry no `ν`-mass, since the mass
of non-survivors is bounded by `lim_r ∫∫ |∂_𝔱 η_r| ≤ C lim_r r^{Δ-2-ε} = 0` (Lem 15.27(a),(b),
`Δ ≥ 3`). Hence the entropy integral over `ℛ_{σ - aτ}` is transported to itself, scale `aτ`
included. -/
def Thm1569EntropyConstancyStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  NashTransferCoreStatement.{u} E → (∀ [NeZero n], Lem1527Statement.{u, u} n Δ) →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow n x₀ → Thm1569ScalarEq R.flow n x₀ W →
        Thm1569KernelIdentity R.flow n x₀ →
        ∀ (J : Set ℝ) (γ : ℝ → R.flow.SpaceTime), IsOpen J → J.OrdConnected → J ⊆ Iio 0 →
          Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ J →
          ∀ a : ℝ, 0 < a → ∀ σ₁ ∈ J, ∀ σ₂ ∈ J,
            limitPointedNash R.flow n (γ σ₁) (a * -σ₁) =
              limitPointedNash R.flow n (γ σ₂) (a * -σ₂)

variable (E) in
/-- **Child (continuation).** Source: TeX l.5725, "As before, using Theorem 15.45, we obtain
that `γ` is defined on all of `ℝ`", i.e. the reduction in Claim 15.65 (TeX l.5521–5522: Thm
15.45(b) and Lem 15.16(g)), and Lem 15.27(b4). Takes Lane B's primed Theorem 15.45(b)
(`Thm1545bStatement'`) as a further premise. *Why true:* `J = (α, β)` with `-∞ ≤ α < β ≤ 0`
and `α > -∞` or `β < 0`. Fix `σ₀ ∈ J`; by 15.45(c) (`NashTransferCoreStatement`) there is
`r₀ > 0` with `𝒩_{γ σ₀}(r₀²) ≥ -ε₀`; with `a = r₀²/|σ₀|`, entropy constancy gives
`𝒩_{γ σ}(a|σ|) ≥ -ε₀` on `J`, so by 15.45(b) (applied on far-tail windows through
`limitRowWindowNashSupportRow'`; the null condition on the kernel is automatic for `Δ ≥ 3`,
Thm 15.28(b)) the parabolic neighbourhoods `P(γ σ; ε₀ √(a|σ|))` are unscathed in `ℛ` with
`|Rm| ≤ (ε₀² a|σ|)⁻¹`. Near a finite endpoint `σ* ∈ {α, β}`, `σ* < 0`, this gives a uniform
regularity scale; with Lem 15.27(b4) (relative compactness of `{η_r > 0} ∩ B`) and the bound on
`|∇f|` there (15.70), `γ σ` converges in `ℛ` as `σ → σ*`, and a local flow line through the
limit point (ODE uniqueness in a chart) continues `γ` past `σ*`. -/
def Thm1569ContinuationStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Thm1545bStatement'.{u} E → Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  NashTransferCoreStatement.{u} E → (∀ [NeZero n], Lem1527Statement.{u, u} n Δ) →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow n x₀ → Thm1569ScalarEq R.flow n x₀ W →
        Thm1569KernelIdentity R.flow n x₀ →
        ∀ (J : Set ℝ) (γ : ℝ → R.flow.SpaceTime), IsOpen J → J.OrdConnected → J.Nonempty →
          J ⊆ Iio 0 → J ≠ Iio 0 →
          Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ J →
          (∀ a : ℝ, 0 < a → ∀ σ₁ ∈ J, ∀ σ₂ ∈ J,
            limitPointedNash R.flow n (γ σ₁) (a * -σ₁) =
              limitPointedNash R.flow n (γ σ₂) (a * -σ₂)) →
          ∃ (J' : Set ℝ) (γ' : ℝ → R.flow.SpaceTime), IsOpen J' ∧ J'.OrdConnected ∧
            J ⊂ J' ∧ J' ⊆ Iio 0 ∧ EqOn γ' γ J ∧
            Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ' J'

/-! ## The closure -/

/-- **Theorem 15.69, completeness of `∂_𝔱 - ∇f` (`Δ ≥ 3`), over its children.** Local flow
lines, entropy constancy and continuation, with Lane B's primed Theorem 15.45(b), give
`Thm1569CompletenessStatement` by the Zorn glue `thm1569_exists_flowLine_Iio`. -/
theorem thm1569Completeness_of_children {n Δ : ℕ}
    (hLoc : Thm1569LocalFlowLineStatement.{u} E n Δ)
    (hEnt : Thm1569EntropyConstancyStatement.{u} E n Δ)
    (hCont : Thm1569ContinuationStatement.{u} E n Δ)
    (h1545 : ∀ [NeZero (Module.finrank ℝ E)], Thm1545bStatement'.{u} E) :
    Thm1569CompletenessStatement.{u} E n Δ := by
  intro _ hn hΔ h3 hN hL Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker x hx hxt
  rw [hx₀] at hxt
  obtain ⟨γ, hγ, hfl⟩ := thm1569_exists_flowLine_Iio x
    (hLoc hn hΔ h3 hN hL Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker x hx hxt)
    (fun J γ hJo hJc hxJ hJs hJne _ hγJ =>
      hCont h1545 hn hΔ h3 hN hL Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker J γ hJo hJc
        ⟨_, hxJ⟩ hJs hJne hγJ
        (hEnt hn hΔ h3 hN hL Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker J γ hJo hJc hJs
          hγJ))
  refine ⟨γ, hγ, hfl.mono ?_⟩
  rw [hx₀]
  exact inter_subset_right

end RicciFlow.Bamler.Structure
