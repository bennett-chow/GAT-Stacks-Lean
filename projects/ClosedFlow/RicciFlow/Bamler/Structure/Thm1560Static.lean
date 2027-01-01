/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550Full
import RicciFlow.Bamler.Structure.AlmostStatic
import RicciFlow.Bamler.Structure.Lem1527EtaCutoff

/-! # Theorem 15.60: static limits (`Thm_limit_from_static`)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.60 (`Thm_limit_from_static`,
TeX line 5453, proof lines 5480–5575, Claim 15.65 `Cl_traj_dt_exist_unti_t_star` at line 5512),
ledger `Thm15.60`.

## Setting and readings

* The setting of `Thm1550Full.lean`: rows `LimitRow E Y` at scale `r = 1`, tolerances `εᵢ → 0`,
  an `𝔽`-limit `(φ, R, C)` over `I_∞ = (-∞, 0]` (`IsLimitRowSlabLimit`), Assumption 15.6 at a
  general `Δ` (`CanonicalSplittingRegularity n Δ`, `n = dim E`), and a window `Ioo a 0` with its
  `Setting`. **No glued maps `D` are bound**: every conclusion is intrinsic to `R.flow`, so it
  is stated for the limit alone (the source's maps `ψᵢ`, along any subsequence, are a device of
  the proof, inside the children).
* **Hypotheses.** (B) `Thm1560RicciEnergyVanishes Z`: for every compact `[t₁, t₂] ⊂ (-∞, 0)`,
  `∫_{T+t₁}^{T+t₂} ∫ |Ric|² dν_{p,T;t} dt → 0` (`eq_intint_Ric_to_0`). (A) `(pᵢ, Tᵢ)` is
  `(εᵢ, 1)`-static (`IsAlmostStatic`, the printed `Def_static`). (A) implies (B)
  (`thm1560RicciEnergyVanishes_of_static`, proved: the static band `[T - εᵢ⁻¹, T - εᵢ]`
  eventually contains `[T + t₁, T + t₂]`). `Thm1560Statement` is stated under (B),
  `Thm1560StaticStatement` under (A), and the second is proved from the first.
* **Scope.** The repository's limit setting has `I_∞ = (-∞, 0]` only, so (B) is formalized for
  `T_∞ = ∞`. The case `T_∞ < ∞` of (B) needs the §2.3 setting (Lane C) and is not stated here.
* **Readings of the conclusions** (window `ℛ_{(a,0)} = thm1550Reg R.flow a`, for every `a`):
  1. `Ric = 0` on `ℛ`: in every regular chart, at every chart point of `ℛ_{(a,0)}`.
  2. `eq_K_dt_invariant`: for chart points `x₁ = c₁(p₁, s₁)`, `x₀ = c₀(p₀, s₀)` of `ℛ_{(a,0)}`,
     interior chart times `s₀ < s₁`, the chart time derivatives of `K(·; x₀)` at `x₁` and of
     `K(x₁; ·)` at `x₀` exist and sum to `0` (`K = regularPartHeatKernel`; the time direction
     of a regular chart is `∂_𝔱`).
  3. (`Δ ≥ 3`) "`ℛ = M_∞ × (-T_∞, 0)`, `g_t = g_∞` Ricci-flat, `∂_𝔱` the unit field": one
     regular chart `c` with `c.times = (a, 0)`, image exactly `ℛ_{(a,0)}`, and time-independent
     Ricci-flat metric `g_∞` (`Thm1560StaticChart`). In a regular chart `∂_𝔱` is the unit
     field of the time factor by definition.
  4. (`Δ ≥ 4`) "`𝒳_{<0} = X_∞ × (-T_∞, 0)`, `d_t = d_∞`, `X_∞` the completion of
     `(M_∞, d_{g_∞})`": for the **same** chart `c`, every slice map `c_t : M_∞ → 𝒳_t` preserves
     distances for the length metric of `g_t = g_∞` and has dense range (`Thm1560Completion`).
     Slices of metric flows are complete, so `𝒳_t` is the metric completion of
     `(M_∞, d_{g_∞})` through `c_t`, and the identification of `𝒳_t` with `X_∞` is the unique
     extension of `c_t`; since `g_t = g_∞`, `d_t = d_∞`.

## Refutation checks

* Each hypothesis suffices: (A) implies (B) (proved here), and the proof uses only (B).
* Sign of `eq_K_dt_invariant`: for a static flow `K(x₁; x₀) = H(t₁ - t₀, ·)`, so
  `∂_{t₁} K + ∂_{t₀} K = H' - H' = 0`; on flat `ℝⁿ` this is the Euclidean heat kernel. Correct.
* `Δ ≥ 3` product: needs completeness of `∂_𝔱` (Claim 15.65), which is where `Δ ≥ 3` enters:
  `∫∫ |∂_𝔱 η_r| ≤ C r^{-2} r^{Δ - ε} → 0` (Lem 15.27(a),(b3)), and condition
  `eq_dnu_SS_0_condition` of Thm 15.45 is automatic for `Δ ≥ 3` (Thm 15.28(b)). Kept as a
  separate child `Thm1560WorldlineStatement` over `Lem1527Statement`.
* Completion: of `(M_∞, d_{g_∞})` (length metric), not `X_∞` itself; `𝒳_t` is that completion
  by Thm 15.28(c) (`d_{g_t} = d_t|ℛ_t`, `Δ ≥ 4`) and density of `ℛ_t` (Thm 15.28(b), full
  support). The source is consistent.
* Quantifiers: one identification for (3) and (4) (one chart `c`, obtained once).
* No defect of the printed theorem was found. Remarks: the source's `(εᵢ, r)` with fixed `r`
  is read at `r = 1`, the scale of the rows (the printed `Def_static` scalar bound is not
  scale-invariant, see `AlmostStatic.lean`); in the printed Claim 15.65 proof, `d g^ℛ` and
  `∫ e^{-f} dg = (4πτ)^{n/2}` are consistent with `K = (4πτ)^{-n/2} e^{-f}`.

## Children (each a `…Statement : Prop`) and glue

* `Thm1560RicciFlatStatement` (conclusion 1, from (B));
* `Thm1560KernelIdentityStatement` (conclusion 2);
* `Thm1560WorldlineStatement` (Claim 15.65: `∂_𝔱` complete on `(a, 0)`, `Δ ≥ 3`), over
  `Lem1527Statement` (Lemma 15.27, frozen elsewhere);
* `Thm1560StaticChartStatement` (conclusion 3 from completeness and `Ric = 0`);
* `Thm1560CompletionStatement` (conclusion 4, Thm 15.28(b),(c)).

`thm1560_of_children` is the glue; `thm1560Static_of_children` adds (A) ⇒ (B).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor0SBundle RicciFlow.Analysis.Heat.Evolving
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : MeasurableSpace X.M := borel _
private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : BorelSpace X.M := ⟨rfl⟩

/-! ## The hypothesis (B) and (A) ⇒ (B) -/

/-- `∫_{T+t₁}^{T+t₂} ∫_M |Ric|² dν_{p,T;t} dt` for a row (lower integrals). -/
def thm1560RicciEnergyOn {Y : ℝ} (X : LimitRow.{u} E Y) (t₁ t₂ : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Icc (X.T + t₁) (X.T + t₂),
    ∫⁻ x, ENNReal.ofReal (normSq0S (X.S.base.metric t) x 2 (metricRicciAt (X.S.base.metric t) x))
      ∂conjugateKernelMeasure X.S.base.metric X.K X.T X.p t

/-- **Hypothesis (B), `eq_intint_Ric_to_0`, with `T_∞ = ∞`**: for every `[t₁, t₂] ⊂ (-∞, 0)`
the integrated Ricci energy of the rows on `[T + t₁, T + t₂]` tends to `0`. -/
def Thm1560RicciEnergyVanishes {Y : ℝ} (Z : ℕ → LimitRow.{u} E Y) : Prop :=
  ∀ t₁ t₂ : ℝ, t₂ < 0 → Tendsto (fun i => thm1560RicciEnergyOn (Z i) t₁ t₂) atTop (𝓝 0)

/-- **(A) ⇒ (B).** If `(pᵢ, Tᵢ)` is `(εᵢ, 1)`-static with `εᵢ → 0`, the Ricci energy vanishes
on every compact subinterval of `(-∞, 0)`. -/
theorem thm1560RicciEnergyVanishes_of_static {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y}
    (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    (hA : ∀ i, IsAlmostStatic (Z i).S (Z i).K (Z i).T (Z i).tolerance 1 (Z i).p) :
    Thm1560RicciEnergyVanishes Z := by
  intro t₁ t₂ ht₂
  set δ : ℝ := min (-t₂) (1 / (|t₁| + 1)) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by positivity)
  have hev : ∀ᶠ i in atTop, (Z i).tolerance < δ := hlim.eventually (gt_mem_nhds hδ0)
  have hup : Tendsto (fun i => ENNReal.ofReal (Z i).tolerance) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hev] with i hi
  have hε0 : 0 < (Z i).tolerance := (Z i).tolerance_mem.1
  have hε2 : (Z i).tolerance ≤ -t₂ := hi.le.trans (min_le_left _ _)
  have hε1 : (Z i).tolerance ≤ 1 / (|t₁| + 1) := hi.le.trans (min_le_right _ _)
  have hinv : |t₁| + 1 ≤ (Z i).tolerance⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hε0]
    simpa using hε1
  have hsub : Icc ((Z i).T + t₁) ((Z i).T + t₂) ⊆
      Icc (splittingStart (Z i).T (Z i).tolerance 1) (splittingEnd (Z i).T (Z i).tolerance 1) := by
    apply Icc_subset_Icc
    · simp only [splittingStart, one_pow, mul_one]
      have := neg_abs_le t₁
      linarith
    · simp only [splittingEnd, one_pow, mul_one]
      linarith
  have hE := (hA i).ricci_energy
  simp only [staticRicciEnergy, one_pow, ENNReal.ofReal_one, one_mul] at hE
  exact (lintegral_mono_set hsub).trans hE

/-! ## The conclusions, intrinsic to the limit -/

/-- (1) `Ric = 0` at every chart point lying in `S`. -/
def Thm1560RicciFlatOn {I : Set ℝ} (F : MetricFlow.{u} I) (S : Set F.SpaceTime) : Prop :=
  ∀ (c : F.RegularChart) (s : ℝ) (hs : s ∈ c.times) (p : c.Carrier),
    c.toSpaceTime (p, ⟨s, hs⟩) ∈ S → metricRicciAt (c.metric s) p = 0

/-- (2) `eq_K_dt_invariant`: `∂_{𝔱,x₁} K(x₁; x₀) + ∂_{𝔱,x₀} K(x₁; x₀) = 0` for
`x₁, x₀ ∈ ℛ_{(a,0)}`, `𝔱(x₀) < 𝔱(x₁)`, read in regular charts at interior chart times; both
derivatives exist. -/
def Thm1560KernelIdentity {I : Set ℝ} (F : MetricFlow.{u} I) (a : ℝ) : Prop :=
  ∀ (c₁ c₀ : F.RegularChart) (s₁ s₀ : ℝ) (h₁ : s₁ ∈ interior c₁.times)
    (h₀ : s₀ ∈ interior c₀.times), s₀ < s₁ → ∀ (p₁ : c₁.Carrier) (p₀ : c₀.Carrier),
    c₁.toSpaceTime (p₁, ⟨s₁, interior_subset h₁⟩) ∈ thm1550Reg F a →
    c₀.toSpaceTime (p₀, ⟨s₀, interior_subset h₀⟩) ∈ thm1550Reg F a →
    ∃ d₁ d₀ : ℝ,
      HasDerivAt (fun σ => c₁.chartValue (fun x => F.regularPartHeatKernel x
        (c₀.toSpaceTime (p₀, ⟨s₀, interior_subset h₀⟩))) σ p₁) d₁ s₁ ∧
      HasDerivAt (fun σ => c₀.chartValue (fun y => F.regularPartHeatKernel
        (c₁.toSpaceTime (p₁, ⟨s₁, interior_subset h₁⟩)) y) σ p₀) d₀ s₀ ∧
      d₁ + d₀ = 0

/-- **Completeness of `∂_𝔱` on `(a, 0)`**: through every `x ∈ ℛ_{(a,0)}` passes a worldline
`γ : (a, 0) → ℛ`, `𝔱(γ t) = t`, which is a trajectory of `∂_𝔱`: wherever `γ t` is a chart point
`c(p, t)` at an interior chart time, `γ σ = c(p, σ)` for `σ` near `t`. -/
def Thm1560Worldlines {I : Set ℝ} (F : MetricFlow.{u} I) (a : ℝ) : Prop :=
  ∀ x ∈ thm1550Reg F a, ∃ γ : Ioo a (0 : ℝ) → F.SpaceTime,
    (∀ t : Ioo a (0 : ℝ), ((γ t).time : ℝ) = t) ∧ (∀ t, γ t ∈ F.regularPart) ∧
    (∀ t : Ioo a (0 : ℝ), (t : ℝ) = x.time → γ t = x) ∧
    ∀ (c : F.RegularChart) (t : Ioo a (0 : ℝ)) (p : c.Carrier) (ht : (t : ℝ) ∈ c.times),
      (t : ℝ) ∈ interior c.times → γ t = c.toSpaceTime (p, ⟨t, ht⟩) →
      ∀ᶠ σ in 𝓝 (t : ℝ), ∀ (hσ : σ ∈ Ioo a (0 : ℝ)) (hσ' : σ ∈ c.times),
        γ ⟨σ, hσ⟩ = c.toSpaceTime (p, ⟨σ, hσ'⟩)

/-- (3) `ℛ_{(a,0)} = M_∞ × (a, 0)` with `g_t = g_∞` Ricci-flat: the chart `c` has times
`(a, 0)`, image `ℛ_{(a,0)}`, and a time-independent Ricci-flat metric. -/
def Thm1560StaticChart {I : Set ℝ} (F : MetricFlow.{u} I) (a : ℝ) (c : F.RegularChart) :
    Prop :=
  c.times = Ioo a 0 ∧ range c.toSpaceTime = thm1550Reg F a ∧
  ∃ g : SmoothRiemannianMetric (𝓡 c.dim) c.Carrier, (∀ s ∈ c.times, c.metric s = g) ∧
    ∀ p, metricRicciAt g p = 0

/-- (4) Each slice map `c_t` is distance preserving from the length metric of `g_t` and has
dense range, so `𝒳_t` (complete) is the metric completion of `(M_∞, d_{g_t})` through `c_t`. -/
def Thm1560Completion {I : Set ℝ} (F : MetricFlow.{u} I) (c : F.RegularChart) : Prop :=
  ∀ s : c.times, (∀ p q : c.Carrier,
    edist (c.slice s p) (c.slice s q) = riemannianEDistOf (I := 𝓡 c.dim) (c.metric s) p q) ∧
    DenseRange (c.slice s)

/-- Ricci-flatness passes to subsets. -/
theorem Thm1560RicciFlatOn.mono {I : Set ℝ} {F : MetricFlow.{u} I} {S S' : Set F.SpaceTime}
    (h : Thm1560RicciFlatOn F S') (hSS : S ⊆ S') : Thm1560RicciFlatOn F S :=
  fun c s hs p hp => h c s hs p (hSS hp)

/-! ## The frozen statements -/

variable (E) in
/-- **Bamler III, Theorem 15.60 (`Thm_limit_from_static`, TeX line 5453), case (B) with
`T_∞ = ∞`.** Rows with tolerances `εᵢ → 0` whose Ricci energy vanishes on compact subintervals
of `(-∞, 0)`; an `𝔽`-limit `(φ, R, C)` over `(-∞, 0]`; Assumption 15.6 at `Δ`; a window
`Ioo a 0` with its setting. Then on `ℛ_{(a,0)}`: (1) `Ric = 0`; (2) `eq_K_dt_invariant`;
(3) if `Δ ≥ 3`, a static Ricci-flat chart `ℛ_{(a,0)} = M_∞ × (a, 0)`; (4) if `Δ ≥ 4`, through
the same chart, `𝒳_t` is the completion of `(M_∞, d_{g_∞})` for `t ∈ (a, 0)`. See the module
docstring for the readings. -/
def Thm1560Statement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) → Thm1560RicciEnergyVanishes Z →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      Thm1560RicciFlatOn R.flow (thm1550Reg R.flow a) ∧ Thm1560KernelIdentity R.flow a ∧
      (3 ≤ Δ → ∃ c : R.flow.RegularChart, Thm1560StaticChart R.flow a c ∧
        (4 ≤ Δ → Thm1560Completion R.flow c))

variable (E) in
/-- **Bamler III, Theorem 15.60, case (A).** As `Thm1560Statement`, with `(pᵢ, Tᵢ)`
`(εᵢ, 1)`-static (`IsAlmostStatic`, printed `Def_static`) in place of (B). -/
def Thm1560StaticStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    (∀ i, IsAlmostStatic (Z i).S (Z i).K (Z i).T (Z i).tolerance 1 (Z i).p) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      Thm1560RicciFlatOn R.flow (thm1550Reg R.flow a) ∧ Thm1560KernelIdentity R.flow a ∧
      (3 ≤ Δ → ∃ c : R.flow.RegularChart, Thm1560StaticChart R.flow a c ∧
        (4 ≤ Δ → Thm1560Completion R.flow c))

/-! ## Children -/

variable (E) in
/-- **Child (conclusion 1, `Ric = 0`).** Source: "follows directly from the static condition
or from (`eq_intint_Ric_to_0`)". *Why true:* by Theorem 9.31 (Bamler II) along a subsequence
there are maps `ψᵢ` with `ψᵢ^* gᵢ → g` in `C^∞_loc(ℛ*)` and `ℛ ⊆ ℛ*` (`Cor_RRstar_RR`), so
`ψᵢ^* Ricᵢ → Ric` locally uniformly; the kernel densities are bounded below by `c > 0` on
space-time compacta of `ℛ*`, whence `∫∫_K |Ric|² dg dt ≤ c⁻¹ lim ∫∫ |Ricᵢ|² dνᵢ dt = 0` for
compact `K ⊂ ℛ_{(a,0)}` in the interior of a chart; `Ric = 0` at interior chart times, and at
chart end times by continuity of the chart's smooth Ricci flow. -/
def Thm1560RicciFlatStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) → Thm1560RicciEnergyVanishes Z →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      Thm1560RicciFlatOn R.flow (thm1550Reg R.flow a)

variable (E) in
/-- **Child (conclusion 2, `eq_K_dt_invariant`).** Source: proof, paragraphs 2–3. *Why true:*
for `u∞ ∈ C^∞_c(ℛ_{t₀})` the heat flows `u''ⁱ_h` (starting at time `h`, with
`∂_t u''ⁱ_h + ∂_h u''ⁱ_h = 0` at `t = h`) satisfy `□ ∂_h u''ⁱ_h = 0` and
`□ ∂_t u''ⁱ_h = 2 Ric · ∇²u''ⁱ_h`; by Cauchy–Schwarz and the weighted Hessian bound,
`∫ |∂_h u''ⁱ + ∂_t u''ⁱ| dν_{t₁} ≤ (2 ∫∫ |Ric|² dν)^{1/2} (∫ |∇u''ⁱ|² dν_h)^{1/2} → 0` by (B);
with the kernel tie of the source's `ψᵢ` (along a subsequence), `u''∞_h = ∫ u''∞_h K dg_h`, and
integration by parts at `h = t₀` gives `∫ u∞ (∂_{𝔱,x₁} K + ∂_{𝔱,x} K) dg = 0` for every `u∞`.
`K` is smooth on `{(x₁, x₀) ∈ ℛ × ℛ : 𝔱(x₀) < 𝔱(x₁)}` (Bamler II, Thm 9.12(f)), so both chart
derivatives exist and the identity holds pointwise. -/
def Thm1560KernelIdentityStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) → Thm1560RicciEnergyVanishes Z →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      Thm1560RicciFlatOn R.flow (thm1550Reg R.flow a) → Thm1560KernelIdentity R.flow a

variable (E) in
/-- **Child (Claim 15.65, `Cl_traj_dt_exist_unti_t_star`: `∂_𝔱` is complete on `(a, 0)`,
`Δ ≥ 3`), over Lemma 15.27.** Source: proof, paragraphs 4–7. *Why true:* the reduction (as in
Thm 15.50) is to the constancy of `𝒩_{γ(t)}(τ)` along worldlines, with Thm 15.45(b) and
Lem 15.16(g) (a uniform lower bound for `r̃` along worldlines, hence no escape to `𝒮`) and
Lem 15.27(b6) (backward ends). Writing `K(γ(𝔱 x + τ); x) = (4πτ)^{-n/2} e^{-f}`,
`∂_𝔱 f = 0` by (2), `f ≥ -C` by `Prop_L_infty_HK_bound`, and the mass of non-surviving points
`∫_{ℛ_{t₂} ∖ S₂} e^{-f}` is `≤ lim_r C r^{-2} · r^{Δ - ε}` (Lem 15.27(a),(b3)) `= 0` since
`Δ ≥ 3`; so `𝒩` is constant along `γ`, maximal worldlines reach `t* = 0` (the translation
identity and the strong maximum principle exclude `t* < 0`), and backwards they reach `a`.
Condition `eq_dnu_SS_0_condition` is automatic for `Δ ≥ 3` (Thm 15.28(b)). -/
def Thm1560WorldlineStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n → ∀ [NeZero n],
  Lem1527Statement.{u, u} n Δ → CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) → Thm1560RicciEnergyVanishes Z →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      Thm1560RicciFlatOn R.flow (thm1550Reg R.flow a) → Thm1560KernelIdentity R.flow a →
      Thm1560Worldlines R.flow a

variable (E) in
/-- **Child (conclusion 3 from completeness).** Source: the sentence "we prove that the
trajectories of `∂_𝔱` are complete", which yields (`eq_identification_RR`). *Why true:* fix
`t₀ ∈ (a, 0)` and let `M_∞ = ℛ_{t₀}`, an `n`-manifold (all regular charts meeting
`ℛ_{(a,0)}` have dimension `n = dim E`, Bamler II Thm 9.31) with the smooth structure and
metric `g_∞ = g_{t₀}` of the regular charts (compatible by Myers–Steenrod, since chart slices
are local isometries); it is σ-compact as an open subset of a separable slice. The worldlines
through `M_∞` are unique (they are chart curves, and chart times determine `∂_𝔱` by condition
(4) of `RegularChart`) and defined on `(a, 0)`, so `(p, t) ↦ γ_p(t)` is a bijective local
homeomorphism `M_∞ × (a, 0) → ℛ_{(a,0)}`, hence an open embedding; conditions (3)–(5) of a
regular chart are local and hold since they hold in the given charts. In each chart the
worldlines are `σ ↦ c(p, σ)` and `∂_t g = -2 Ric = 0`, so the transported metric is `g_∞` at
all times, Ricci-flat. If `a ≥ 0` the empty chart works. -/
def Thm1560StaticChartStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      Thm1560RicciFlatOn R.flow (thm1550Reg R.flow a) → Thm1560Worldlines R.flow a →
      ∃ c : R.flow.RegularChart, Thm1560StaticChart R.flow a c

variable (E) in
/-- **Child (conclusion 4, `Δ ≥ 4`).** Source: "a consequence of
Theorem 15.28(c),(d)" (`Thm_SS_dimension_bound_limit`). *Why true:* for a static chart `c`,
`c_t : M_∞ → ℛ_t` is a bijective local isometry of Riemannian manifolds, so it maps the length
metric of `g_t` to the length metric of `g_t` on `ℛ_t`, which is `d_t|ℛ_t` by Thm 15.28(c)
(`Δ ≥ 4`): `c_t` preserves distances. `ℛ_t` is dense in `𝒳_t`: `𝒮*_t` is a null set for every
`t < 0` (Thm 15.28(b), `Δ ≥ 3`), `ℛ* ⊆ ℛ`, and the conjugate kernels of the `𝔽`-limit have
full support, so every ball of `𝒳_t` meets `ℛ_t`. -/
def Thm1560CompletionStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 4 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ c : R.flow.RegularChart, Thm1560StaticChart R.flow a c → Thm1560Completion R.flow c

/-! ## The glue -/

/-- **Theorem 15.60, case (B), over its children.** One static chart is obtained once and fed
to the completion child. -/
theorem thm1560_of_children {n Δ : ℕ}
    (hRic : Thm1560RicciFlatStatement.{u} E)
    (hK : Thm1560KernelIdentityStatement.{u} E)
    (hL : ∀ [NeZero n], Lem1527Statement.{u, u} n Δ)
    (hW : Thm1560WorldlineStatement.{u} E n Δ)
    (hS : Thm1560StaticChartStatement.{u} E)
    (hX : Thm1560CompletionStatement.{u} E n Δ) :
    Thm1560Statement.{u} E n Δ := by
  intro _ hn hΔ Y Z hlim hB φ R C hZ a M hlt hSet
  have hflat := hRic Y Z hlim hB φ R C hZ a M hlt hSet
  have hker := hK Y Z hlim hB φ R C hZ a M hlt hSet hflat
  refine ⟨hflat, hker, fun h3 => ?_⟩
  have : NeZero n := ⟨hn ▸ NeZero.ne _⟩
  have hwl := hW hn hL hΔ h3 Y Z hlim hB φ R C hZ a M hlt hSet hflat hker
  obtain ⟨c, hc⟩ := hS Y Z hlim φ R C hZ a M hlt hSet hflat hwl
  exact ⟨c, hc, fun h4 => hX hn hΔ h4 Y Z hlim φ R C hZ a M hlt hSet c hc⟩

/-- **Theorem 15.60, case (A), over the same children**: (A) ⇒ (B), then case (B). -/
theorem thm1560Static_of_children {n Δ : ℕ}
    (hRic : Thm1560RicciFlatStatement.{u} E)
    (hK : Thm1560KernelIdentityStatement.{u} E)
    (hL : ∀ [NeZero n], Lem1527Statement.{u, u} n Δ)
    (hW : Thm1560WorldlineStatement.{u} E n Δ)
    (hS : Thm1560StaticChartStatement.{u} E)
    (hX : Thm1560CompletionStatement.{u} E n Δ) :
    Thm1560StaticStatement.{u} E n Δ := by
  intro _ hn hΔ Y Z hlim hA φ R C hZ a M hlt hSet
  exact thm1560_of_children hRic hK hL hW hS hX hn hΔ Y Z hlim
    (thm1560RicciEnergyVanishes_of_static hlim hA) φ R C hZ a M hlt hSet

end RicciFlow.Bamler.Structure
