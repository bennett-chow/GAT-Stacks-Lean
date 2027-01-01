/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredBaseKernelFloorLimit

/-! # The base-changed kernel convergence (β), split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7123–7125 (`SYNChangeBaseConv`); Bamler II, arXiv:2008.09298v2, Theorems 6.40 and 9.31.

The frozen node `CentredBaseKernelLimitConvergenceStatement` (`CentredBaseKernelFloorLimit.lean`)
is closed here by `centredBaseKernelLimitConvergence_of_children`, over two named open children
and the (BP-local) placeholder `CentredRepointedKernelPointLimitStatement` (an implication
hypothesis of the frozen node, so not an extra input).

## Split

* (β-i) **Identification** (`CentredBaseKernelChartIdentificationStatement`, open child). Along
  a further subsequence `κ'` and for some `0 < η < -(s + 1/2)`: for every `x ∈ K` and
  `|σ| ≤ η` there are a regular chart `c'`, a chart point `y'` at chart time `t = s + σ` and a
  continuous chart density `v` of `ν_{x∞; t}`, such that the chart points `Lc.chart x'ₙ` at
  shifted time `t` converge within `C` to `c'(y', t)` whenever `x'ₙ → x` in `K`, along every
  further subsequence. This is the sequential form of "`Lc.chart → ι` locally uniformly, and
  the worldline of `ι(x)` stays in `ℛ` for `|σ| ≤ η`".
* (β-t) **Time equicontinuity** (`CentredBaseKernelTimeEquicontinuityStatement`, open child).
  Row-level: the base-pole kernels on chart images of `K` are asymptotically equicontinuous in
  the time shift `σ`, along every subsequence, for `|σ| ≤ η₁`.
* (β-ii) **Upgrade, proved** (`continuousOn_of_seqLimit`, `eventually_uniform_of_seqLimit` and
  the closing theorem). The placeholder gives convergence at moving points at a fixed time;
  (β-t) moves the time. This is continuous convergence on the compact `K × [-η, η]`, which
  gives continuity of the limit and uniform convergence (pure topology).

The time-equicontinuity child is needed because the placeholder is a fixed-time statement:
it says nothing about the kernels at times `zᵢ + 1/2 + tₙ` with `tₙ` moving.

No `hBoot`, Box210 nullity, `Thm214Nash`, all-`φ` or all-`Δ` input.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## (β-ii) Continuous convergence on a compact set -/

/-- **Continuous convergence gives a continuous limit.** If `F (ψ n) (qₙ) → u q` along every
subsequence `ψ` and every sequence `qₙ → q` in `S`, then `u` is continuous on `S`. -/
theorem continuousOn_of_seqLimit {α : Type*} [TopologicalSpace α] [FirstCountableTopology α]
    {S : Set α} {F : ℕ → α → ℝ} {u : α → ℝ}
    (hF : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ qs : ℕ → α, (∀ n, qs n ∈ S) → ∀ q ∈ S,
      Tendsto qs atTop (𝓝 q) → Tendsto (fun n => F (ψ n) (qs n)) atTop (𝓝 (u q))) :
    ContinuousOn u S := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro qs q hq
  have hq' : Tendsto (fun n => (qs n : α)) atTop (𝓝 (q : α)) :=
    (continuous_subtype_val.tendsto _).comp hq
  apply tendsto_of_subseq_tendsto
  intro ns hns
  refine ⟨id, ?_⟩
  have hev : ∀ j : ℕ, ∀ᶠ n in atTop,
      |F n (qs (ns j)) - u (qs (ns j))| < 1 / ((j : ℝ) + 1) := by
    intro j
    have h1 := hF id strictMono_id (fun _ => (qs (ns j) : α)) (fun _ => (qs (ns j)).2) _
      (qs (ns j)).2 tendsto_const_nhds
    have h2 := h1.sub_const (u (qs (ns j)))
    rw [sub_self] at h2
    filter_upwards [h2.eventually (Metric.ball_mem_nhds (0 : ℝ)
      (show (0 : ℝ) < 1 / ((j : ℝ) + 1) by positivity))] with n hn
    simpa [Real.dist_eq] using hn
  obtain ⟨ψ, hψ, hψP⟩ := Filter.extraction_forall_of_eventually hev
  have h1 := hF ψ hψ (fun j => (qs (ns j) : α)) (fun j => (qs (ns j)).2) q q.2
    (hq'.comp hns)
  have h2 : Tendsto (fun j => F (ψ j) (qs (ns j)) - u (qs (ns j))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun j => (hψP j).le) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have h3 := h1.sub h2
  rw [sub_zero] at h3
  refine h3.congr fun j => ?_
  simp

/-- **Continuous convergence on a compact set is uniform.** -/
theorem eventually_uniform_of_seqLimit {α : Type*} [TopologicalSpace α]
    [FirstCountableTopology α] {S : Set α} (hS : IsCompact S) {F : ℕ → α → ℝ} {u : α → ℝ}
    (hF : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ qs : ℕ → α, (∀ n, qs n ∈ S) → ∀ q ∈ S,
      Tendsto qs atTop (𝓝 q) → Tendsto (fun n => F (ψ n) (qs n)) atTop (𝓝 (u q))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ q ∈ S, |F n q - u q| ≤ ε := by
  intro ε hε
  by_contra hne
  have hfr : ∃ᶠ n in atTop, ∃ q ∈ S, ε < |F n q - u q| :=
    (Filter.not_eventually.mp hne).mono fun n hn => by
      simpa only [not_forall, not_le, exists_prop] using hn
  obtain ⟨ψ, hψ, hψP⟩ := Filter.extraction_of_frequently_atTop hfr
  choose qs hqS hqbad using hψP
  obtain ⟨q, hqS', ψ', hψ', hlim⟩ := hS.tendsto_subseq hqS
  have h1 := hF (ψ ∘ ψ') (hψ.comp hψ') (qs ∘ ψ') (fun n => hqS _) q hqS' hlim
  have h2 : Tendsto (fun n => u (qs (ψ' n))) atTop (𝓝 (u q)) :=
    ((continuousOn_of_seqLimit hF) q hqS').tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall fun n => hqS _⟩)
  have h3 := h1.sub h2
  rw [sub_self] at h3
  obtain ⟨n, hn⟩ := (h3.eventually (Metric.ball_mem_nhds (0 : ℝ) hε)).exists
  have hb := hqbad (ψ' n)
  simp only [Real.dist_eq, sub_zero, Function.comp_apply] at hn
  linarith

/-! ## (β-i) Identification -/

/-- **(β-i) Child: identification of the chart points with regular points of the limit.**
Same binders as `CentredBaseKernelLimitConvergenceStatement`. Along a further subsequence `κ'`
and for some `0 < η < -(s + 1/2)`: for every `x ∈ K` and `σ ∈ [-η, η]` there are a regular
chart `c'`, a time `t = s + σ` of `c'`, a chart point `y'` and a continuous chart density `v` of
`ν_{x∞; t}` (`IsBaseKernelChartDensity`), such that along every further subsequence `ψ` and for
every sequence `x'ₙ → x` in `K`, the row points `Lc.chart x'ₙ` at shifted time `t` converge
within `C` to `c'(y', t)`.

*Why true.* Bamler II Theorem 9.31 setting. `Lc.radius_lower` and `Lc.density_lower` give
`r_Rm ≥ r` and a forward-kernel floor on `Lc.chart(K)`, so the chart points stay a bounded `W₁`
distance from the forward pole measure; compactness of good row points (as in
`LimitRowAlongCaptureRoute.lean`) and the `C^∞` convergence of the pulled-back metrics (local
equi-Lipschitz charts) give, along a subsequence, a continuous `ι : K → ℛ_s` with
`Lc.chart x'ₙ → ι(x)` within `C` whenever `x'ₙ → x` (limits of points with `r_Rm ≥ r` lie in
`ℛ`). `ℛ` is open and `ι(K)` compact, so for small `η` the worldline points `ι(x)(s + σ)` lie in
regular charts, with `s + σ` interior to the chart times; since `r_Rm` is two-sided, the static
row worldlines of the chart points converge to them (the time vector fields converge on `ℛ`).
Condition (5) of `RegularChart` for the restriction of `ν_{x∞}` to a right-open window below
`-1/2` gives a continuous density `v`. Size: 400–700 (the 9.31 transport is the bulk).

*Refute verdict.* Not false for junk input: `Lc.chart i` is junk off `Lc.domain i`, but
`K ⊆ Lc.domain i` eventually (`Lc.exhausts`) and `κ'` may skip finitely many indices; likewise
`CentredLimitPointsConverge` needs row points at time `t` for every `n`, so `t` must lie in
every slab `[-(1/2 + δᵢ⁻¹), 0]` used, which again holds after dropping finitely many indices
(`δᵢ → 0`; `t ≥ s - η`). Empty `K`: trivial. Not vacuous: static flat rows, `Lc.chart` a
convergent family of isometric embeddings, `ι` their limit, Gaussian density. Times:
`t = s + σ ≤ s + η < -1/2`, strictly before `𝔱(x∞)`. `y'`, `c'` and `v` may depend on `(x, σ)`;
the continuity of the resulting limit is not asked for here (it is derived in (β-ii)). -/
def CentredBaseKernelChartIdentificationStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times),
    c₀.dim = 4 → Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times →
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun n => p (φ (κ n)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∀ (c : R.flow.RegularChart) (s : ℝ), s ∈ c.times → s < -1 / 2 →
    ∀ Lc : SliceConvergence (h.limitRow Y hent) φ s (c.metric s),
    ∀ K : Set c.Carrier, IsCompact K →
    ∃ κ' : ℕ → ℕ, StrictMono κ' ∧ ∃ η : ℝ, 0 < η ∧ η < -(s + 1 / 2) ∧
      ∀ x ∈ K, ∀ σ ∈ Icc (-η) η, ∃ (c' : R.flow.RegularChart) (t : ℝ) (ht : t ∈ c'.times)
        (hle : t ≤ ((c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)).time : ℝ)) (y' : c'.Carrier)
        (v : c'.Carrier → ℝ), t = s + σ ∧
        IsBaseKernelChartDensity R.flow (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) c' t ht hle v ∧
        ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ xs : ℕ → c.Carrier, (∀ n, xs n ∈ K) →
          Tendsto xs atTop (𝓝 x) →
          CentredLimitPointsConverge C (κ ∘ (κ' ∘ ψ)) (fun _ => t)
            (fun n => Lc.chart (κ (κ' (ψ n))) (xs n)) (c'.toSpaceTime (y', ⟨t, ht⟩))

/-! ## (β-t) Time equicontinuity -/

/-- **(β-t) Child: asymptotic equicontinuity in time of the base-pole kernels on chart images.**
Same binders as `CentredBaseKernelLimitConvergenceStatement`. For every subsequence `κ'` there
is `0 < η₁` such that, along every further subsequence `ψ`, for `x'ₙ ∈ K` and time shifts
`σₙ → σ` in `[-η₁, η₁]`, the difference of the kernels
`K(pᵢ, zᵢ; Lc.chart x'ₙ, zᵢ + (s + 1/2) + σₙ) - K(pᵢ, zᵢ; Lc.chart x'ₙ, zᵢ + (s + 1/2) + σ)`
tends to zero (`i = φ (κ (κ' (ψ n)))`).

*Why true.* Row-level parabolic estimates. `Lc.radius_lower` gives a two-sided curvature radius
`r_Rm ≥ r` at `(Lc.chart x, Tᵢ + s)` for `x ∈ K`, eventually, so `|Rm| ≤ r⁻²` on the two-sided
parabolic ball of size `r`. Take `η₁ < min(r²/4, -(s + 1/2))`. On these balls the kernel solves
`□* K = 0`, is bounded (mean-value inequality from `∫ K = 1` with volume non-collapsing at scale
`r`, which follows from the entropy floor `hent` transported along a bounded `W₁` distance given
by `Lc.density_lower`), so interior estimates bound `∂_t K` uniformly, which gives the
statement (eventually, which is all a `Tendsto` sees). Size: 300–500 (the bound on `∂_t K`).

*Refute verdict.* Not false for junk: only eventual behaviour matters, the kernel times
`zᵢ + (s + 1/2) + σ < zᵢ` lie in the slab eventually (`δᵢ → 0`), and `K ⊆ Lc.domain i`
eventually. Not vacuous: static flat rows, Gaussian kernels are uniformly Lipschitz in time away
from the pole. Times strictly before the base pole because `η₁ < -(s + 1/2)` can be chosen (the
`∃ η₁` lets it be small). `η₁` may depend on `κ'`, which makes the child weaker. -/
def CentredBaseKernelTimeEquicontinuityStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times),
    c₀.dim = 4 → Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times →
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun n => p (φ (κ n)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∀ (c : R.flow.RegularChart) (s : ℝ), s ∈ c.times → s < -1 / 2 →
    ∀ Lc : SliceConvergence (h.limitRow Y hent) φ s (c.metric s),
    ∀ K : Set c.Carrier, IsCompact K →
    ∀ κ' : ℕ → ℕ, StrictMono κ' → ∃ η₁ : ℝ, 0 < η₁ ∧
      ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ xs : ℕ → c.Carrier, (∀ n, xs n ∈ K) →
      ∀ (σs : ℕ → ℝ) (σ : ℝ), (∀ n, σs n ∈ Icc (-η₁) η₁) → σ ∈ Icc (-η₁) η₁ →
        Tendsto σs atTop (𝓝 σ) →
        Tendsto (fun n =>
          (h.poleSource (φ (κ (κ' (ψ n))))).kernel (p (φ (κ (κ' (ψ n)))))
              (z (φ (κ (κ' (ψ n))))).time (Lc.chart (κ (κ' (ψ n))) (xs n))
              ((z (φ (κ (κ' (ψ n))))).time + (s + 1 / 2) + σs n) -
            (h.poleSource (φ (κ (κ' (ψ n))))).kernel (p (φ (κ (κ' (ψ n)))))
              (z (φ (κ (κ' (ψ n))))).time (Lc.chart (κ (κ' (ψ n))) (xs n))
              ((z (φ (κ (κ' (ψ n))))).time + (s + 1 / 2) + σ))
          atTop (𝓝 0)

/-! ## Closing -/

/-- **(β) over its children.** `CentredBaseKernelLimitConvergenceStatement` from (β-i) and
(β-t); the placeholder `CentredRepointedKernelPointLimitStatement` is the frozen node's own
implication hypothesis. Conditional on the two open children. -/
theorem centredBaseKernelLimitConvergence_of_children
    (hI : CentredBaseKernelChartIdentificationStatement.{u} E)
    (hT : CentredBaseKernelTimeEquicontinuityStatement.{u} E) :
    CentredBaseKernelLimitConvergenceStatement.{u} E := by
  intro hBP _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hd ht hconv
    c s hs hs' Lc K hK
  obtain ⟨κ', hκ', η₀, hη₀, hη₀s, hid⟩ :=
    hI hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hd ht hconv
      c s hs hs' Lc K hK
  obtain ⟨η₁, hη₁, heq⟩ :=
    hT hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hd ht hconv
      c s hs hs' Lc K hK κ' hκ'
  set η := min η₀ η₁ with hη
  have hηpos : 0 < η := lt_min hη₀ hη₁
  have hη0 : η ≤ η₀ := min_le_left _ _
  have hη1 : η ≤ η₁ := min_le_right _ _
  have hIcc0 : ∀ σ ∈ Icc (-η) η, σ ∈ Icc (-η₀) η₀ := fun σ hσ =>
    ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hIcc1 : ∀ σ ∈ Icc (-η) η, σ ∈ Icc (-η₁) η₁ := fun σ hσ =>
    ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  let F : ℕ → c.Carrier × ℝ → ℝ := fun n q =>
    (h.poleSource (φ (κ (κ' n)))).kernel (p (φ (κ (κ' n)))) (z (φ (κ (κ' n)))).time
      (Lc.chart (κ (κ' n)) q.1) ((z (φ (κ (κ' n)))).time + (s + 1 / 2) + q.2)
  -- the limit value at each point, with its density and its moving-point convergence
  have hval : ∀ x ∈ K, ∀ σ ∈ Icc (-η) η, ∃ a : ℝ,
      (∃ (c' : R.flow.RegularChart) (t : ℝ) (ht : t ∈ c'.times)
        (hle : t ≤ ((c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)).time : ℝ)) (y' : c'.Carrier)
        (v : c'.Carrier → ℝ), t = s + σ ∧
        IsBaseKernelChartDensity R.flow (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) c' t ht hle v ∧
        a = v y') ∧
      ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ xs : ℕ → c.Carrier, (∀ n, xs n ∈ K) →
        Tendsto xs atTop (𝓝 x) → Tendsto (fun n => F (ψ n) (xs n, σ)) atTop (𝓝 a) := by
    intro x hx σ hσ
    obtain ⟨c', t, ht', hle, y', v, htσ, hv, hcv⟩ := hid x hx σ (hIcc0 σ hσ)
    refine ⟨v y', ⟨c', t, ht', hle, y', v, htσ, hv, rfl⟩, ?_⟩
    intro ψ hψ xs hxs hxlim
    have htlt : t < -1 / 2 := by rw [htσ]; linarith [hσ.2]
    have hlim' := hBP hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hconv
      c' t ht' hle htlt v hv (κ' ∘ ψ) (hκ'.comp hψ)
      (fun n => Lc.chart (κ (κ' (ψ n))) (xs n)) y' (hcv ψ hψ xs hxs hxlim)
    subst htσ
    simp only [Function.comp_apply,
      show ∀ r : ℝ, r + 1 / 2 + (s + σ) = r + (s + 1 / 2) + σ from fun r => by ring]
      at hlim'
    exact hlim'
  choose! u hu using hval
  -- continuous convergence on `K × [-η, η]`
  have hF : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ qs : ℕ → c.Carrier × ℝ,
      (∀ n, qs n ∈ K ×ˢ Icc (-η) η) → ∀ q ∈ K ×ˢ Icc (-η) η, Tendsto qs atTop (𝓝 q) →
      Tendsto (fun n => F (ψ n) (qs n)) atTop (𝓝 (u q.1 q.2)) := by
    intro ψ hψ qs hqs q hq hqlim
    have hx : Tendsto (fun n => (qs n).1) atTop (𝓝 q.1) :=
      (continuous_fst.tendsto _).comp hqlim
    have hσ : Tendsto (fun n => (qs n).2) atTop (𝓝 q.2) :=
      (continuous_snd.tendsto _).comp hqlim
    have hA := heq ψ hψ (fun n => (qs n).1) (fun n => (hqs n).1) (fun n => (qs n).2) q.2
      (fun n => hIcc1 _ (hqs n).2) (hIcc1 _ hq.2) hσ
    have hB := (hu q.1 hq.1 q.2 hq.2).2 ψ hψ (fun n => (qs n).1) (fun n => (hqs n).1) hx
    have hC := hA.add hB
    rw [zero_add] at hC
    refine hC.congr fun n => ?_
    simp only [F, sub_add_cancel]
  have hS : IsCompact (K ×ˢ Icc (-η) η) := hK.prod isCompact_Icc
  have : TopologicalSpace.MetrizableSpace c.Carrier := Manifold.metrizableSpace (𝓡 c.dim) _
  refine ⟨κ', hκ', η, hηpos, lt_of_le_of_lt hη0 hη₀s, u,
    continuousOn_of_seqLimit (F := F) (u := fun q => u q.1 q.2) hF, ?_, ?_⟩
  · intro x hx σ hσ
    obtain ⟨c', t, ht', hle, y', v, htσ, hv, hav⟩ := (hu x hx σ hσ).1
    exact ⟨c', t, ht', hle, y', v, htσ, hv, hav⟩
  · intro ε hε
    filter_upwards [eventually_uniform_of_seqLimit hS (F := F)
      (u := fun q => u q.1 q.2) hF ε hε] with n hn σ hσ x hx
    exact hn (x, σ) ⟨hx, hσ⟩

end RicciFlow.Bamler.Structure
