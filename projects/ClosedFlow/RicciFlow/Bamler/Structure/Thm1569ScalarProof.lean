/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569SelfsimilarConstantProof
import RicciFlow.Bamler.Structure.IntervalScalarSolitonL1AllDimensions
import RicciFlow.Bamler.Entropy.Signs

/-! # Theorem 15.69, second line of (15.70): the scalar child, split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69
(`Thm_limit_from_selfsimilar`, l.5581), (`eq_soliton_eq_limit_2`, l.5586), proof second
paragraph (l.5607–5614): in case (b) `𝒩_{xᵢ,0}(T) → W` for every `T`, hence `𝒲_{xᵢ,0} → W`
("as in the proof of `Prop_NN_almost_constant_selfsimilar`"), so the almost selfsimilar identity
(`eq_almost_self_similar_2`) holds on the rows by `Prop_NN_basic_properties`, and it passes to
the limit.

`Thm1569ScalarStatement` (`Thm1569SelfSimilar.lean`, frozen) is closed here
(`thm1569Scalar_of_children`) over

* (Sc-1) `Thm1569RowScalarL1Statement`: for every `τ₀ > 0` the row slice defect
  `∫ |τ₀(2Δfₖ - |∇fₖ|² + R) + fₖ - n - W| dν^k_{T_k - τ₀}` tends to `0` along `φ`;
* (Sc-2) `Thm1569ScalarLimitPassageStatement`: the slice defects tending to `0` give
  (15.70, second line) in every regular chart of the limit.

(Sc-1) is closed in turn (`thm1569RowScalarL1_of_children`) by the PROVED row estimate
`integral_abs_scalar_defect_le_of_W_near_constant_on_interval_all_dimensions` (nearly constant
`𝒲` controls the slice `L¹` defect by `scalarSolitonL1Error n Y δ → 0`), over

* the existing open child `Thm1569PoleNashConvergenceStatement` (`Thm_NN_in_limit` (a) at the
  pole, `Thm1569SelfsimilarConstantProof.lean`), reused verbatim;
* (Sc-1a) `Thm1569RowWEntropyOfNashStatement`: row Nash entropies converging to a constant
  `W` at every scale force `𝒲` to be uniformly close to `W` on compact scale intervals.

The sign `W ≤ 0` and the uniform floor are proved here from `pointedNashEntropy_nonpos` and the
convergence. Case (b) is used only in (Sc-1); (Sc-2) holds for any `W`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : MeasurableSpace X.M := borel _
private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : BorelSpace X.M := ⟨rfl⟩

/-- **The row slice defect** `∫ |τ₀(2Δf - |∇f|² + R) + f - n - W| dν_{p,T; T - τ₀}` of a limit
row at scale `τ₀`, with `f = kernelPotential` the potential of the conjugate kernel at the pole
(`dν = (4πτ₀)^{-n/2} e^{-f} dg`). This is the integrand of `eq_almost_self_similar_2` at the
time `T - τ₀`. -/
def thm1569RowScalarDefectL1 {Y : ℝ} (X : LimitRow.{u} E Y) (W τ₀ : ℝ) : ℝ :=
  ∫ x, |perelmanDifferentialBracket (X.S.base.metric (X.T - τ₀)) τ₀
      (kernelPotential X.S.base.metric X.K (X.T - τ₀) X.T X.p) x - W|
    ∂conjugateKernelMeasure X.S.base.metric X.K X.T X.p (X.T - τ₀)

variable (E) in
/-- **(Sc-1) Row slice defects tend to `0` in case (b).** Source: proof of Theorem 15.69, second
paragraph (l.5607–5614), `eq_almost_self_similar_2` from `Prop_NN_basic_properties`. *Why true:*
see `thm1569RowScalarL1_of_children` (pole Nash convergence + (Sc-1a) + the proved row estimate).
-/
def Thm1569RowScalarL1Statement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        ∀ τ₀ : ℝ, 0 < τ₀ →
          Tendsto (fun k => thm1569RowScalarDefectL1 (Z (φ k)) W τ₀) atTop (𝓝 0)

variable (E) in
/-- **(Sc-2) Passage of the scalar identity to the limit.** Source: proof of Theorem 15.69,
second paragraph, "Passing these properties to the limit" (l.5612–5613), with Bamler II
Thm 9.31 (smooth convergence on `ℛ`) and Thm 9.12(f) (`dν_{x₀;s} = K(x₀; ·) dg_s` on `ℛ_s`).
If along `φ` the row slice defects at every scale `τ₀ > 0` tend to `0`, then
`τ(2Δf - |∇f|² + R) + f - n = W` at every point of every regular chart at every relatively open
chart time `s < 0`, `f = thm1569Potential`.

*Why true.* Fix a chart `c`, `s ∈ c.openTimes`, `s < 0`, `τ₀ = -s`, and a window `(a, 0) ∋ s`
(`Thm1569WindowSetting`). `ℛ ⊆ ℛ*` (`Cor_RRstar_RR`, l.5264), so Thm 9.31 along `φ`
(`limitRowSmoothConvergenceAlong'`, proved: slice charts `ψₖ ∘ c(·, s)`, `ψₖ^* g_k → g^∞`
and `vₖ ∘ ψₖ → v^∞` in `C^∞_loc`) gives `C²` convergence of the pulled back potentials to
`f(·, s)` (`v^∞ = K(x₀; ·)` since `R.conjugate` is based at the singleton `x₀`), hence locally
uniform convergence of the pulled back brackets. For a compact `Q` of the chart, Fatou and
injectivity of `ψₖ` give `∫_Q |bracket_∞ - W| K(x₀; ·) dg_s ≤ liminf_k (row slice defect) = 0`;
the integrand is continuous, `K(x₀; ·) > 0` on `ℛ` and nonempty open chart sets have positive
volume, so the bracket equals `W` on `c(·, s)`. (An empty chart is vacuous; a nonempty one has
`c.dim = dim E`, so both `n` agree.) *Size:* 300–500 lines; natural sub-split (Sc-2a) chart
Fatou `∫_Q … = 0`, (Sc-2b) pointwise from the vanishing integral (continuity + positivity). -/
def Thm1569ScalarLimitPassageStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)],
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ,
        (∀ τ₀ : ℝ, 0 < τ₀ →
          Tendsto (fun k => thm1569RowScalarDefectL1 (Z (φ k)) W τ₀) atTop (𝓝 0)) →
        Thm1569ScalarEq R.flow (Module.finrank ℝ E) x₀ W

variable (E) in
/-- **(Sc-1a) Nash convergence to a constant forces `𝒲 → W` uniformly on compact scale
intervals.** Source: proof of Theorem 15.69, second paragraph (l.5609–5611), "as in the proof of
`Prop_NN_almost_constant_selfsimilar`" (l.2346), with `Prop_NN_basic_properties`
(`eq_NN_basic_2`, `eq_ddt_2_NN`: `d/dτ (τ𝒩(τ)) = 𝒲(τ)`, `𝒲` nonincreasing in `τ`).

*Why true.* Eventually (tolerances `→ 0`) the slab `[Tₖ - τ₀ - 1, Tₖ]` is a row time interval.
For `h ∈ (0, δτ₀)` and `τ ∈ [δτ₀, τ₀]`, monotonicity of `𝒲ₖ` and the mean value identity give
`((τ₀ + h)𝒩ₖ(τ₀ + h) - τ₀𝒩ₖ(τ₀))/h ≤ 𝒲ₖ(τ₀) ≤ 𝒲ₖ(τ) ≤ 𝒲ₖ(δτ₀) ≤
(δτ₀𝒩ₖ(δτ₀) - (δτ₀ - h)𝒩ₖ(δτ₀ - h))/h`, and both outer quotients tend to `W` by hypothesis.
*Size:* 150–250 lines (the row identity `(τ𝒩)' = 𝒲` and `𝒲` antitone may already exist in
`Bamler/Entropy`; the rest is real analysis). -/
def Thm1569RowWEntropyOfNashStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (X : ℕ → LimitRow.{u} E Y),
    Tendsto (fun k => (X k).tolerance) atTop (𝓝 0) → ∀ W : ℝ,
    (∀ τ : ℝ, 0 < τ → Tendsto (fun k => pointedNashEntropy (X k).S.base.metric (X k).K
        ((X k).T - τ) (X k).T (X k).p) atTop (𝓝 W)) →
    ∀ τ₀ : ℝ, 0 < τ₀ → ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, ∀ τ ∈ Icc (δ * τ₀) τ₀,
      |densityWEntropy ((X k).S.base.metric ((X k).T - τ)) τ
          (fun x => (X k).K (X k).p (X k).T x ((X k).T - τ)) - W| ≤ δ

/-- Eventually (tolerances `→ 0`) a limit row contains the slab `[T - τ₀, T]`. -/
theorem thm1569_eventually_slab {Y : ℝ} {X : ℕ → LimitRow.{u} E Y}
    (hX : Tendsto (fun k => (X k).tolerance) atTop (𝓝 0)) {τ₀ : ℝ} (hτ₀ : 0 < τ₀) :
    ∀ᶠ k in atTop, Icc ((X k).T - τ₀) (X k).T ⊆ (X k).D.carrier := by
  filter_upwards [hX.eventually (gt_mem_nhds (inv_pos.2 hτ₀))] with k hk
  refine Subset.trans (Icc_subset_Icc_left ?_) (X k).window
  have hpos : 0 < (X k).tolerance := (X k).tolerance_mem.1
  have h1 : τ₀ ≤ (X k).tolerance⁻¹ := by
    rw [le_inv_comm₀ hτ₀ hpos]
    exact hk.le
  simp only [splittingStart, one_pow, mul_one]
  linarith

/-- The pointed Nash entropy of a limit row is nonpositive at every scale `τ` whose slab
`[T - τ, T]` is a row time interval (`pointedNashEntropy_nonpos`). -/
theorem thm1569_rowNash_nonpos [NeZero (Module.finrank ℝ E)] {Y : ℝ} (X : LimitRow.{u} E Y)
    {τ : ℝ} (hτ : 0 < τ) (hslab : Icc (X.T - τ) X.T ⊆ X.D.carrier) :
    pointedNashEntropy X.S.base.metric X.K (X.T - τ) X.T X.p ≤ 0 := by
  have hlt : X.T - τ < X.T := sub_lt_self _ hτ
  have hK := X.kernel _ _ hlt hslab
  have hg := metricFamilyLocallySmoothOn_of_locallySmoothOn X.flow.metric_local_extension hslab
  have hflow : Ioo (X.T - τ) X.T ⊆ X.D.regular :=
    ((isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hslab)).trans X.regular
  exact pointedNashEntropy_nonpos X.S X.isSolutionOn hK hg le_rfl hflow hslab
    ⟨hτ, by linarith⟩ X.p

/-- **(Sc-1) over the pole Nash convergence and (Sc-1a).** In case (b) the row Nash entropies
along `φ` tend to `W` at every scale; so `W ≤ 0`, eventually `𝒩ₖ(τ₀) ≥ W - 1`, and (Sc-1a)
makes `𝒲` `δ`-close to `W` on `[δτ₀, τ₀]`; the proved row estimate bounds the slice defect by
`scalarSolitonL1Error n (1 - W) δ`, which is small for small `δ`. -/
theorem thm1569RowScalarL1_of_children
    (hpole : Thm1569PoleNashConvergenceStatement.{u} E)
    (hWent : Thm1569RowWEntropyOfNashStatement.{u} E) :
    Thm1569RowScalarL1Statement.{u} E := by
  intro _ Y Z hlim φ R C hZ hW x₀ hx₀ W hB τ₀ hτ₀
  have htol : Tendsto (fun k => (Z (φ k)).tolerance) atTop (𝓝 0) :=
    hlim.comp hZ.1.tendsto_atTop
  have hN : ∀ τ : ℝ, 0 < τ → Tendsto (fun k => pointedNashEntropy (Z (φ k)).S.base.metric
      (Z (φ k)).K ((Z (φ k)).T - τ) (Z (φ k)).T (Z (φ k)).p) atTop (𝓝 W) := by
    intro τ hτ
    have h := hpole Y Z hlim φ R C hZ hW x₀ hx₀ τ hτ
    rwa [hB τ hτ] at h
  have hslab := thm1569_eventually_slab htol hτ₀
  have hW0 : W ≤ 0 := by
    refine le_of_tendsto (hN τ₀ hτ₀) ?_
    filter_upwards [hslab] with k hk
    exact thm1569_rowNash_nonpos (Z (φ k)) hτ₀ hk
  have hfloor : ∀ᶠ k in atTop, -(1 - W) ≤ pointedNashEntropy (Z (φ k)).S.base.metric
      (Z (φ k)).K ((Z (φ k)).T - τ₀) (Z (φ k)).T (Z (φ k)).p := by
    filter_upwards [(hN τ₀ hτ₀).eventually (lt_mem_nhds (show W - 1 < W by linarith))]
      with k hk
    linarith
  have hWmem : W ∈ Icc (-(1 - W)) 0 := ⟨by linarith, hW0⟩
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun k => lt_of_lt_of_le ha
    (integral_nonneg fun _ => abs_nonneg _), fun ε hε => ?_⟩
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      scalarSolitonL1Error (Module.finrank ℝ E) (1 - W) δ < ε ∧ δ ∈ Ioc (0 : ℝ) (1 / 4) :=
    (((tendsto_scalarSolitonL1Error_zero _ (1 - W)).eventually (gt_mem_nhds hε)).filter_mono
      nhdsWithin_le_nhds).and (Ioc_mem_nhdsGT (by norm_num))
  obtain ⟨δ, hδε, hδ⟩ := hev.exists
  filter_upwards [hslab, hfloor,
    hWent Y (fun k => Z (φ k)) htol W hN τ₀ hτ₀ δ hδ.1] with k hk hfl hnear
  have hbd := integral_abs_scalar_defect_le_of_W_near_constant_on_interval_all_dimensions
    (Z (φ k)).S (Z (φ k)).interval (Z (φ k)).regular (Z (φ k)).flow (Z (φ k)).kernel hτ₀ hk
    (Z (φ k)).p hδ hWmem hfl hnear
  exact lt_of_le_of_lt hbd hδε

/-- **`Thm1569ScalarStatement` over (Sc-1) and (Sc-2).** -/
theorem thm1569Scalar_of_children
    (hrow : Thm1569RowScalarL1Statement.{u} E)
    (hpass : Thm1569ScalarLimitPassageStatement.{u} E) :
    Thm1569ScalarStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ hW x₀ hx₀ W hB
  exact hpass Y Z hlim φ R C hZ hW x₀ hx₀ W (hrow Y Z hlim φ R C hZ hW x₀ hx₀ W hB)

/-- **`Thm1569ScalarStatement` over the leaves**: the existing pole Nash convergence child,
(Sc-1a) and (Sc-2). -/
theorem thm1569Scalar_of_leaves
    (hpole : Thm1569PoleNashConvergenceStatement.{u} E)
    (hWent : Thm1569RowWEntropyOfNashStatement.{u} E)
    (hpass : Thm1569ScalarLimitPassageStatement.{u} E) :
    Thm1569ScalarStatement.{u} E :=
  thm1569Scalar_of_children (thm1569RowScalarL1_of_children hpole hWent) hpass

end RicciFlow.Bamler.Structure
