/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowSpacetimeCore
import RicciFlow.Bamler.Structure.AlmostSelfsimilar
import RicciFlow.Bamler.Structure.NashTransferCore
import RicciFlow.Bamler.Structure.Lem1527EtaCutoff
import RicciFlow.Bamler.Structure.CanonicalSplittingRegularity
import RicciFlow.Bamler.MetricFlow.Soliton
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernel

/-! # Theorem 15.69: metric soliton limits (`Thm_limit_from_selfsimilar`)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69
(`Thm_limit_from_selfsimilar`, TeX line 5581, proof lines 5604–5741), ledger `Thm15.69`.

## Setting and readings

* Rows `Z : ℕ → LimitRow E Y` (pole `(pᵢ, Tᵢ)`, translated to time `0` in the slab pairs), row
  tolerances `→ 0`, an `𝔽`-limit `(φ, R, C)` with `I_∞ = (-∞, 0]` (`IsLimitRowSlabLimit`), the
  standing assumptions of Bamler II §9.4 on far-tail windows `Ioo a 0`, `a < 0`
  (`Thm1569WindowSetting`), and Assumption 15.6 at `Δ` (`CanonicalSplittingRegularity n Δ`,
  `n = dim E`). `Δ` is general. `x∞ = x₀` is the point of the (singleton) slice at time `0`.
* **No glued maps.** All conclusions are intrinsic to `R.flow`: none of them mentions the maps
  `ψᵢ`, a subsequence or the sequence of rows. The tree does not depend on Lane B's
  `LimitRowSpacetimeMaps` nor on `Thm1550Statement` (Theorem 15.50 is not cited by the proof).
* **Potential.** "`dν_{x∞} = (4πτ)^{-n/2} e^{-f} dg` on `ℛ`" is read through the heat kernel on the
  regular part (Bamler II Thm 9.12(f), `ν_{x∞;s} = K(x∞;·) dg_s` on `ℛ_s`):
  `f(y) = -log K(x∞; y) - (n/2) log(4πτ)`, `τ = 𝔱(x∞) - 𝔱(y) = -𝔱(y)` (`thm1569Potential`).
  This is the same normalisation as `limitPointedNash` (D02).
* Identities are stated in every regular chart, at relatively open chart times `s < 0` (the
  chart points there are regular, `RegularChart.isRegularPoint`); time derivatives at interior
  chart times. In a regular chart the time direction is `∂_𝔱`.
* "complete on `(-T∞, 0)`" (`Δ ≥ 3`) is stated chart-free: through every `x ∈ ℛ` passes a curve
  `γ`, defined at every time `σ < 0`, with `𝔱(γ σ) = σ`, `γ σ ∈ ℛ`, which is in every regular
  chart an integral curve of `∂_𝔱 - ∇f` (`Thm1569IsFlowLine`).
* The `Δ ≥ 4` clause: the restriction of `(R, ν_{x∞})` to `t < 0` is a metric soliton
  (`IsMetricSoliton`, journal Def. 3.42 with the pinned corrections) with a model `X` that is
  complete, a dense set `U ⊆ X` that is the image of `ℛ_t` under every slice map, a Riemannian
  `n`-manifold `(M∞, g∞)` with `ι : M∞ → U` onto, distance-preserving for `d_{g∞}`, such that
  `g_t = |t| g∞` read through `ι` in every chart and `t ↦ φ_t⁻¹(y)` is a flow line of `∂_𝔱 - ∇f`.
  This is `ℛ = M∞ × (-T∞, 0)`, `𝒳_{<0} = X∞ × (-T∞, 0)`, `d_t = |t|^{1/2} d∞`, `X∞` the
  completion of `(M∞, d_{g∞})`.

## Refutation checks (all passed)

* Sign/normalisation: on `ℝⁿ` with `x∞ = (0, 0)`, `f = |x|²/4τ`, `∇²f = g/2τ`, `Ric = 0`:
  (15.70) holds; `τ(2Δf - |∇f|²) + f - n = τ(n/τ - |x|²/4τ²) + |x|²/4τ - n = 0 = W`.
* Kernel identity (15.71): the Gaussian is invariant under `(x, t) ↦ (λx, λ²t)` up to `λ^{-n}`;
  the generator gives `Σ_j (2t_j ∂_{t_j} + x_j·∇_j) K = -nK`, i.e. with `τ = -t`, `τ∇f = x/2`,
  `Σ_j (τ_j ∂_{t_j} - τ_j ∇f·∇_j) K = (n/2) K`. Matches the print.
* `∂_𝔱 - ∇f`: `L_{∂_t - ∇f} g = -2Ric - 2∇²f = -g/τ = ∂_t(τ g∞)/τ`, so `g_t = |t| g∞` along it.
* Time slices: all `t ∈ (-∞, 0)`; `(εᵢ, r)`-selfsimilarity covers `[-εᵢ⁻¹r², -εᵢr²]`.
* `W`: in case (a) `W = 𝒩_{x∞}(r²)`; in case (b) the constant value.

## Specialisations and notes (REVISE)

1. (Setting) Only `T∞ = ∞` is expressible in the `LimitRow` setting (`R.times = Iic 0`); the
   "more generally `(-T∞, 0]`" case with `T∞ < ∞` is not covered.
2. (Placement) The source prints the `ℛ = M∞ × (-T∞, 0)` sentence after "If `Δ ≥ 4`"; the
   proof derives it in the `Δ ≥ 4` paragraph. It is frozen under `Δ ≥ 4`. By the proof of
   Thm 15.60 it should already hold for `Δ ≥ 3` (completeness of the dilation field); this
   stronger reading is not asserted.
3. (Infrastructure) The kernel child needs the two-point convergence `Kⁱ∘(ψᵢ,ψᵢ) → K` of the
   source's `ψᵢ` (as Thm 15.50 REVISE (1)); it is internal to the child.
4. (Thm 15.45) The completeness child uses `Thm_NN_in_limit` (a), (c) — Lane B's
   `NashTransferCoreStatement` — and also (b) (radius lower bound from entropy), which Lane B's
   nodes do not cover.

## Children and glue

* `Thm1569SelfsimilarConstantStatement` (case (a) ⇒ case (b) with `W = 𝒩_{x∞}(r²)`);
* `Thm1569TensorStatement`, `Thm1569ScalarStatement` (15.70, case (b));
* `Thm1569KernelStatement` (15.71);
* `Thm1569CompletenessStatement` (`Δ ≥ 3`, over `NashTransferCoreStatement` and Lem 15.27);
* `Thm1569StructureStatement` (`Δ ≥ 4`, Thm 15.28(c)(d)).

`thm1569_of_children` is the glue; `thm1569Structure_isMetricSoliton` derives the
metric-soliton assertion from the structure clause.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Intrinsic objects on the limit -/

section Intrinsic

variable {I : Set ℝ}

/-- **The potential `f` of `ν_{x₀}` on `ℛ`**: `K(x₀; y) = (4πτ)^{-n/2} e^{-f(y)}`, i.e.
`f(y) = -log K(x₀; y) - (n/2) log(4πτ)` with `τ = 𝔱(x₀) - 𝔱(y)`, `K = regularPartHeatKernel`
(first argument the later point). Same normalisation as `limitPointedNash`. -/
def thm1569Potential (F : MetricFlow.{u} I) (n : ℕ) (x₀ y : F.SpaceTime) : ℝ :=
  -Real.log (F.regularPartHeatKernel x₀ y) -
    (n : ℝ) / 2 * Real.log (4 * Real.pi * ((x₀.time : ℝ) - y.time))

/-- **(15.70), first line** (`eq_soliton_eq_limit_1`, TeX l.5585):
`Ric + ∇²f - g/(2τ) = 0`, `τ = 𝔱(x₀) - s`, in every regular chart at relatively open chart times
`s < 𝔱(x₀)`. -/
def Thm1569SolitonEq (F : MetricFlow.{u} I) (n : ℕ) (x₀ : F.SpaceTime) : Prop :=
  ∀ (c : F.RegularChart) (s : ℝ) (hs : s ∈ c.openTimes), s < x₀.time → ∀ p : c.Carrier,
    metricRicciAt (c.metric s) p +
        hessTensorAt (c.metric s)
          (fun q => thm1569Potential F n x₀ (c.toSpaceTime (q, ⟨s, hs.1⟩))) p -
        (1 / (2 * ((x₀.time : ℝ) - s))) • metricTensor0S (c.metric s) p = 0

/-- **(15.70), second line** (`eq_soliton_eq_limit_2`, TeX l.5586):
`τ(2Δf - |∇f|² + R) + f - n ≡ W` (Perelman's differential bracket, with `n` the chart
dimension, which is `dim E` on the limit), in every regular chart at relatively open chart times
`s < 𝔱(x₀)`. -/
def Thm1569ScalarEq (F : MetricFlow.{u} I) (n : ℕ) (x₀ : F.SpaceTime) (W : ℝ) : Prop :=
  ∀ (c : F.RegularChart) (s : ℝ) (hs : s ∈ c.openTimes), s < x₀.time → ∀ p : c.Carrier,
    perelmanDifferentialBracket (c.metric s) ((x₀.time : ℝ) - s)
      (fun q => thm1569Potential F n x₀ (c.toSpaceTime (q, ⟨s, hs.1⟩))) p = W

/-- **(15.71)** (`eq_K_dt_nab_f_invariance`, TeX l.5589): for `x₁ = c₁(p₁, s₁)`,
`x₀' = c₀(p₀, s₀)` with `s₀ < s₁ < 𝔱(x₀)` interior chart times,
`(τ∂_𝔱 - τ∇f)_{x₁} K(x₁; x₀') + (τ∂_𝔱 - τ∇f)_{x₀'} K(x₁; x₀') = (n/2) K(x₁; x₀')`,
`τ = 𝔱(x₀) - 𝔱(·)` at each point. -/
def Thm1569KernelIdentity (F : MetricFlow.{u} I) (n : ℕ) (x₀ : F.SpaceTime) : Prop :=
  ∀ (c₁ c₀ : F.RegularChart) (s₁ s₀ : ℝ) (h₁ : s₁ ∈ interior c₁.times)
    (h₀ : s₀ ∈ interior c₀.times), s₀ < s₁ → s₁ < x₀.time →
    ∀ (p₁ : c₁.Carrier) (p₀ : c₀.Carrier),
      ((x₀.time : ℝ) - s₁) * (deriv (fun σ => c₁.chartValue
            (fun z => F.regularPartHeatKernel z (c₀.toSpaceTime (p₀, ⟨s₀, interior_subset h₀⟩)))
            σ p₁) s₁ -
          (c₁.metric s₁).inner p₁
            (gradientFun (c₁.metric s₁) (fun q => thm1569Potential F n x₀
              (c₁.toSpaceTime (q, ⟨s₁, interior_subset h₁⟩))) p₁)
            (gradientFun (c₁.metric s₁) (fun q => F.regularPartHeatKernel
              (c₁.toSpaceTime (q, ⟨s₁, interior_subset h₁⟩))
              (c₀.toSpaceTime (p₀, ⟨s₀, interior_subset h₀⟩))) p₁)) +
        ((x₀.time : ℝ) - s₀) * (deriv (fun σ => c₀.chartValue
            (fun z => F.regularPartHeatKernel (c₁.toSpaceTime (p₁, ⟨s₁, interior_subset h₁⟩)) z)
            σ p₀) s₀ -
          (c₀.metric s₀).inner p₀
            (gradientFun (c₀.metric s₀) (fun q => thm1569Potential F n x₀
              (c₀.toSpaceTime (q, ⟨s₀, interior_subset h₀⟩))) p₀)
            (gradientFun (c₀.metric s₀) (fun q => F.regularPartHeatKernel
              (c₁.toSpaceTime (p₁, ⟨s₁, interior_subset h₁⟩))
              (c₀.toSpaceTime (q, ⟨s₀, interior_subset h₀⟩))) p₀)) =
      (n : ℝ) / 2 * F.regularPartHeatKernel (c₁.toSpaceTime (p₁, ⟨s₁, interior_subset h₁⟩))
        (c₀.toSpaceTime (p₀, ⟨s₀, interior_subset h₀⟩))

/-- `γ` is, at the times `J`, a flow line of `∂_𝔱 - ∇f` in `ℛ`: `𝔱(γ σ) = σ`, `γ σ ∈ ℛ`, and in
every regular chart whose interior times contain `σ`, the chart lift `β` of `γ` near `σ`
satisfies `β'(σ) = -∇_{g_σ} f(·, σ)(β σ)`. -/
def Thm1569IsFlowLine (F : MetricFlow.{u} I) (f : F.SpaceTime → ℝ) (γ : ℝ → F.SpaceTime)
    (J : Set ℝ) : Prop :=
  ∀ σ ∈ J, ((γ σ).time : ℝ) = σ ∧ γ σ ∈ F.regularPart ∧
    ∀ (c : F.RegularChart) (hσ : σ ∈ interior c.times) (p : c.Carrier),
      c.toSpaceTime (p, ⟨σ, interior_subset hσ⟩) = γ σ →
      ∃ β : ℝ → c.Carrier, β σ = p ∧
        (∀ᶠ σ' in 𝓝 σ, ∀ h : σ' ∈ c.times, c.toSpaceTime (β σ', ⟨σ', h⟩) = γ σ') ∧
        HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 c.dim) β σ ((1 : ℝ →L[ℝ] ℝ).smulRight
          (-gradientFun (c.metric σ)
            (fun q => f (c.toSpaceTime (q, ⟨σ, interior_subset hσ⟩))) (β σ)))

/-- **`Δ ≥ 3`: `∂_𝔱 - ∇f` is complete on `(-T∞, 0)`** (TeX l.5592), chart-free: through every
`x ∈ ℛ` with `𝔱(x) < 𝔱(x₀)` passes a flow line of `∂_𝔱 - ∇f` defined at every time `σ < 𝔱(x₀)`
of the flow. -/
def Thm1569Complete (F : MetricFlow.{u} I) (n : ℕ) (x₀ : F.SpaceTime) : Prop :=
  ∀ x ∈ F.regularPart, (x.time : ℝ) < x₀.time → ∃ γ : ℝ → F.SpaceTime, γ x.time = x ∧
    Thm1569IsFlowLine F (thm1569Potential F n x₀) γ (I ∩ Iio (x₀.time : ℝ))

end Intrinsic

/-- The restriction of a pair over `(-∞, 0]` to negative times. -/
abbrev thm1569Neg (R : MetricFlowPair.{u} (Iic (0 : ℝ))) : MetricFlowPair.{u} (Iio (0 : ℝ)) :=
  R.restrict Iio_subset_Iic_self

/-- **`Δ ≥ 4`: the metric-soliton structure** (TeX l.5593–5598). `(𝒳_{<0}, ν_{x₀;·})` has a
soliton model `S` (journal Def. 3.42, `SolitonModel`) on a complete model `X`, with:

* a dense `U ⊆ X` with `φ_t(𝒳_t ∩ ℛ) = U` for every `t < 0`;
* `t ↦ φ_t⁻¹(y)`, `y ∈ U`, a flow line of `∂_𝔱 - ∇f` (the standard field on the second factor);
* a Riemannian `n`-manifold `(M∞, g∞)` and `ι : M∞ → X` onto `U` with `d_{g∞} = d ∘ ι`, such that
  `g_t = |t| g∞` through `ι` in every regular chart.

Hence `ℛ = M∞ × (-∞, 0)`, `g_t = |t| g∞`, `𝒳_{<0} = X × (-∞, 0)`, `d_t = |t|^{1/2} d`, and `X`
is the completion of `(M∞, d_{g∞})`. -/
def Thm1569SolitonStructure (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (n : ℕ)
    (x₀ : R.flow.SpaceTime) : Prop :=
  ∃ hI : IsSolitonTimes (thm1569Neg R).times, ∃ (X : Type u) (_ : MetricSpace X)
    (_ : MeasurableSpace X) (_ : BorelSpace X)
    (S : SolitonModel hI (thm1569Neg R).flow (thm1569Neg R).conjugate X),
    CompleteSpace X ∧ ∃ U : Set X, Dense U ∧
    (∀ (t : (thm1569Neg R).times) (y : X),
      (⟨⟨t, t.2.2⟩, S.phiInv t y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart ↔ y ∈ U) ∧
    (∀ y ∈ U, ∃ γ : ℝ → R.flow.SpaceTime,
      (∀ t : (thm1569Neg R).times, γ t = ⟨⟨t, t.2.2⟩, S.phiInv t y⟩) ∧
      Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) γ (thm1569Neg R).times) ∧
    ∃ (Minf : Type u) (_ : TopologicalSpace Minf)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) Minf) (_ : IsManifold (𝓡 n) ∞ Minf)
      (ginf : SmoothRiemannianMetric (𝓡 n) Minf) (ι : Minf → X),
      range ι = U ∧
      (∀ a b, riemannianEDistOf (I := 𝓡 n) ginf a b = edist (ι a) (ι b)) ∧
      ∀ (t : (thm1569Neg R).times) (c : R.flow.RegularChart) (ht : (t : ℝ) ∈ c.openTimes)
        (β : c.Carrier → Minf), (∀ q, ι (β q) = S.phi t (c.slice ⟨t, ht.1⟩ q)) →
        ContMDiff (𝓡 c.dim) (𝓡 n) ∞ β ∧ ∀ (q : c.Carrier) (v w : TangentSpace (𝓡 c.dim) q),
          (c.metric t).inner q v w =
            -(t : ℝ) * ginf.inner (β q) (mfderiv (𝓡 c.dim) (𝓡 n) β q v)
              (mfderiv (𝓡 c.dim) (𝓡 n) β q w)

/-- The structure clause gives the metric-soliton assertion of TeX l.5593. -/
theorem thm1569Structure_isMetricSoliton {R : MetricFlowPair.{u} (Iic (0 : ℝ))} {n : ℕ}
    {x₀ : R.flow.SpaceTime} (h : Thm1569SolitonStructure R n x₀) :
    IsMetricSoliton (thm1569Neg R).flow (thm1569Neg R).conjugate := by
  obtain ⟨hI, X, i1, i2, i3, S, -⟩ := h
  exact ⟨hI, X, i1, i2, i3, ⟨S⟩⟩

/-! ## Hypotheses -/

section Hyp

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ}

/-- The standing assumptions of Bamler II §9.4 on far-tail windows: for every `a < 0` some tail
`M` of the sequence lives on `(a, 0]`-slabs and the window satisfies `Setting`. -/
def Thm1569WindowSetting (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ)
    (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) : Prop :=
  ∀ a : ℝ, a < 0 → ∃ M : ℕ, (∀ j, (Z (φ (j + M))).shiftStart < a) ∧
    Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E))

/-- **Case (a)** (TeX l.5582): `(xᵢ, 0)` is `(εᵢ, r)`-selfsimilar, `εᵢ → 0`, `r > 0` fixed, and
`W = 𝒩_{x∞}(r²)`. -/
def Thm1569CaseA (Z : ℕ → LimitRow.{u} E Y) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (x₀ : R.flow.SpaceTime) (W : ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
    (∀ i, IsAlmostSelfsimilar (Z i).S (Z i).K (Z i).T (ε i) r (Z i).p) ∧
    W = limitPointedNash R.flow (Module.finrank ℝ E) x₀ (r ^ 2)

variable (E) in
/-- **Case (b)** (TeX l.5582, `T∞ = ∞`): `𝒩_{x∞}(τ) = W` for every `τ ∈ (0, ∞)`. -/
def Thm1569CaseB (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (x₀ : R.flow.SpaceTime) (W : ℝ) :
    Prop :=
  ∀ τ : ℝ, 0 < τ → limitPointedNash R.flow (Module.finrank ℝ E) x₀ τ = W

end Hyp

/-! ## The frozen statement -/

variable (E) in
/-- **Bamler III, Theorem 15.69 (`Thm_limit_from_selfsimilar`, TeX line 5581).** Rows with
tolerances `→ 0`, an `𝔽`-limit `(φ, R, C)` over `I_∞ = (-∞, 0]` with the standing window
assumptions, Assumption 15.6 at `Δ`, `x₀` the point at time `0`, and either case (a) or case (b)
for `W`. Then, with `dν_{x₀} = (4πτ)^{-n/2} e^{-f} dg` on `ℛ`: (15.70) both lines, (15.71); if
`Δ ≥ 3`, `∂_𝔱 - ∇f` is complete on `(-∞, 0)`; if `Δ ≥ 4`, the metric-soliton structure
(`Thm1569SolitonStructure`, which gives `IsMetricSoliton`). See the module docstring. -/
def Thm1569Statement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ,
      (Thm1569CaseA Z R x₀ W ∨ Thm1569CaseB E R x₀ W) →
        Thm1569SolitonEq R.flow n x₀ ∧ Thm1569ScalarEq R.flow n x₀ W ∧
        Thm1569KernelIdentity R.flow n x₀ ∧ (3 ≤ Δ → Thm1569Complete R.flow n x₀) ∧
        (4 ≤ Δ → Thm1569SolitonStructure R n x₀)

/-! ## Children -/

variable (E) in
/-- **Child (case (a) ⇒ case (b)).** Source: proof, first paragraph, with the converse of
`Prop_NN_almost_constant_selfsimilar` (TeX l.2346) and `Thm_NN_in_limit` (a). *Why true:*
`(εᵢ, r)`-selfsimilarity gives `|𝒩_{xᵢ,0}(τ₁) - 𝒩_{xᵢ,0}(τ₂)| ≤ δᵢ → 0` on
`[δᵢ r², δᵢ⁻¹ r²]`; by Thm 15.45(a) `𝒩_{xᵢ,0}(τ) → 𝒩_{x∞}(τ)` for a.e. `τ` (the null condition
holds for a.e. scale), and `τ ↦ 𝒩_{x∞}(τ)` is monotone and continuous, so `𝒩_{x∞}(τ) =
𝒩_{x∞}(r²)` for all `τ > 0`. -/
def Thm1569SelfsimilarConstantStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ,
      Thm1569CaseA Z R x₀ W → Thm1569CaseB E R x₀ W

variable (E) in
/-- **Child (15.70, first line, case (b)).** Source: proof, second paragraph. *Why true:*
`𝒩_{xᵢ,0}(T) → W` for every `T` (Thm 15.45(a) and monotonicity), hence `𝒲_{xᵢ,0} → W`
(as in `Prop_NN_almost_constant_selfsimilar`); `Prop_NN_basic_properties` and
`Lem_integral_soliton_id` give `∫∫ τ|Ric + ∇²fᵢ - g/2τ|² dνⁱ dt → 0`; the smooth convergence on
`ℛ` (Bamler II Thm 9.31, along any subsequence) with the kernel floor passes this to the limit,
where the integrand is continuous and `ν > 0`. -/
def Thm1569TensorStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow (Module.finrank ℝ E) x₀

variable (E) in
/-- **Child (15.70, second line, case (b)).** Source: proof, second paragraph. *Why true:* as
for the tensor child, `∫∫ |τ(2Δfᵢ - |∇fᵢ|² + R) + fᵢ - n - W| dνⁱ dt → 0`
(`eq_almost_self_similar_2`, from `Prop_NN_basic_properties`), passed to the limit by the smooth
convergence on `ℛ`. -/
def Thm1569ScalarStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569ScalarEq R.flow (Module.finrank ℝ E) x₀ W

variable (E) in
/-- **Child (15.71).** Source: proof, paragraphs 3–7, with the Claim (TeX l.5655). *Why true:*
for `u∞ ∈ C_c^∞(ℛ_{t₀})` and heat flows `u''ⁱ_h` with
`(τ∂_t - τ∇fᵢ)u''ⁱ_h + τ∂_h u''ⁱ_h = 0` at `t = h`, the error
`□((τ∂_t - τ∇fᵢ)u'') = (2τRic + 2τ∇²fᵢ - g)·∇²u'' - ∇□(τfᵢ)·∇u''` has weighted integral
`→ 0`: the first term by (15.70) in `L²` and `∫∫|∇²u''|² ≤ ∫|∇u''|²`, the second by the Claim
(the `L²` bound `eq_nab_f_4_bound_special`, `w ≤ 0`, `□*(wv) ≤ 0`). The kernel tie
`Kⁱ∘(ψᵢ,ψᵢ) → K` gives `τ∂_h u''∞ + (τ∂_t - τ∇f)u''∞ = 0`, and integration by parts with
`Δf = n/2τ - R - …` (15.70) gives (15.71) tested against every `u∞`. -/
def Thm1569KernelStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow (Module.finrank ℝ E) x₀ →
        Thm1569ScalarEq R.flow (Module.finrank ℝ E) x₀ W →
        Thm1569KernelIdentity R.flow (Module.finrank ℝ E) x₀

variable (E) in
/-- **Child (completeness, `Δ ≥ 3`).** Source: proof, paragraph "Next, suppose that `Δ ≥ 3`",
via the proof of Thm 15.60 (TeX l.5453) and `Thm_NN_in_limit`. Takes Lane B's
`NashTransferCoreStatement` and Lemma 15.27 as premises. *Why true:* by (15.71) the averaged
entropy `s ↦ 𝒩_{γ(s)}(a 𝔱(γ s))` is constant along a maximal trajectory `γ` of
`τ∂_𝔱 - τ∇f` (the boundary terms against the cutoffs `η_r` of Lem 15.27(b) vanish by
Lem 15.27(a), using `Δ ≥ 3`); Thm 15.45(b),(c) then bound the curvature scale of `γ(s)` below by
`c√τ`, and Lem 15.27(b4) keeps `γ` in compact subsets of `ℛ` on bounded parameter intervals, so
`γ` is defined on all of `ℝ`, i.e. for every time `σ < 0`. -/
def Thm1569CompletenessStatement (n Δ : ℕ) : Prop :=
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
        Thm1569KernelIdentity R.flow n x₀ → Thm1569Complete R.flow n x₀

variable (E) in
/-- **Child (metric soliton structure, `Δ ≥ 4`).** Source: proof, last paragraph, with
`Thm_SS_dimension_bound_limit` (c),(d) (Thm 15.28). *Why true:* by completeness the flow
`Φ_s` of `τ∂_𝔱 - τ∇f` is defined on `ℛ` for all `s`; by (15.70) it is a dilation:
`Φ_s^* g_{e^{-s}t} = e^{-s} g_t`, and by (15.71) it preserves `K` up to `e^{ns/2}`, hence
`ν_{x₀}`. Set `M∞ = ℛ_{-1}`, `g∞ = g_{-1}`. By Thm 15.28(c) (`Δ ≥ 4`) `(𝒳_t, d_t)` is the
completion of `(ℛ_t, d_{g_t})`, so the dilations extend to isometries `𝒳_t → (𝒳_{-1}, √|t| d)`;
by Thm 15.28(d) bounded heat flows on `ℛ` are determined on `ℛ`, so the kernels transform as
in Def. 3.42. `X` is the completion of `(M∞, d_{g∞})`. -/
def Thm1569StructureStatement (n Δ : ℕ) : Prop :=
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
        Thm1569SolitonStructure R n x₀

/-! ## The glue -/

/-- **Theorem 15.69 over its children.** Case (a) is reduced to case (b); then (15.70), (15.71),
completeness and the soliton structure are the children, fed the same `x₀` and `W`. -/
theorem thm1569_of_children {n Δ : ℕ}
    (hA : Thm1569SelfsimilarConstantStatement.{u} E)
    (hT : Thm1569TensorStatement.{u} E)
    (hS : Thm1569ScalarStatement.{u} E)
    (hK : Thm1569KernelStatement.{u} E)
    (hV : Thm1569CompletenessStatement.{u} E n Δ)
    (hP : Thm1569StructureStatement.{u} E n Δ)
    (hN : ∀ [NeZero (Module.finrank ℝ E)], NashTransferCoreStatement.{u} E)
    (hL : ∀ [NeZero n], Lem1527Statement.{u, u} n Δ) :
    Thm1569Statement.{u} E n Δ := by
  intro _ hn hΔ Y Z hlim φ R C hZ hW x₀ hx₀ W hcase
  have hB : Thm1569CaseB E R x₀ W := hcase.elim
    (hA Y Z hlim φ R C hZ hW x₀ hx₀ W) id
  subst hn
  have hsol := hT Y Z hlim φ R C hZ hW x₀ hx₀ W hB
  have hsc := hS Y Z hlim φ R C hZ hW x₀ hx₀ W hB
  have hker := hK Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc
  have hcomp : 3 ≤ Δ → Thm1569Complete R.flow (Module.finrank ℝ E) x₀ := fun h3 =>
    hV rfl hΔ h3 hN hL Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker
  exact ⟨hsol, hsc, hker, hcomp, fun h4 =>
    hP rfl hΔ h4 Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker (hcomp (by omega))⟩

end RicciFlow.Bamler.Structure
