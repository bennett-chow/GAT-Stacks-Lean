/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevNoExpansionRowSliceChartProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevFarPStarContainmentProof
import RicciFlow.Bamler.Variance.CenterBallConcentration

/-! # (SC-E) of `Cl_x_pp_no_expansion`: the `C₀`-location, proved over a centre chart child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Claim `Cl_x_pp_no_expansion`,
lines 7244–7285; Bamler I, arXiv:2008.07093v3, Cor. 9.6 (b) (`Cor_P_sub_Pvar`);
Perelman 2002, 10.3.

Target: `WeakBckwdsDevNoExpansionFarEarlyChartStatement` (SC-E,
`WeakBckwdsDevNoExpansionCurvBallSliceChartProof.lean`). Closed here
(`weakBckwdsDevNoExpansionFarEarlyChart_of_centreChart`) over one limit-level child:

* **(E12)** `WeakBckwdsDevFarCentreEarlyChartStatement`: eventually along `L`, EVERY
  `Hₙ`-centre `z` of `(x'ᵢ, Tᵢ)` at the slice `tᵢ` carries an early chart `B(0, r₁) → M`,
  `Φ 0 = z`, `η₀`-controlled with `|Rm| ≤ η₀` over `[Tᵢ - 131, tᵢ]` (parts (E1) far limit point /
  flat static region and (E2) row charts of J555's plan).

(E3), the `C₀`-location, is PROVED in the glue: `C₀ = A'/2` with `A' = max A'₀ (160 Hₙ + 1)`,
`A'₀` from the proved `P*`-containment (K1-b) `weakBckwdsDevFarPStarContainment`. At one fixed
`Hₙ`-centre `z` (`exists_isHnCenter_of_regular`), (E12) is read twice, at `(η₀, r₁)` for the
conclusion and at the chart size `(r_P, η_P)` that the proved pseudolocality (SC-P)
`weakBckwdsDevPseudolocalFlatBall` asks for at `(1, A')`; (SC-P) gives `|Rm| ≤ 1` on
`B_{tᵢ}(z, A') × [tᵢ, Tᵢ]`; Chebyshev at the centre (`one_sub_variance_div_le_ball_mass`) gives
mass `≥ 4/5` on `B_{tᵢ}(z, A'/4)`; (K1-b) gives `d_{tᵢ}(x'ᵢ, z) < A'/2`. Because (E12) is stated
for every centre, both readings are at the same point (no second `obtain`).

`weakBckwdsDevNoExpansionCurvBallSliceChart_of_centreChart`: (IG-SC) over (E12) alone, with the
proved (SC-R) `weakBckwdsDevNoExpansionRowSliceChart` (J565).

Guard: no lemma proved through SC, SC-a, FX, WC1/WC2, PW-*, K′, D, D-K, K1, K1-a, `CurvBall`
or `Lem_weak_bckwds_pseudo` is used; the hypothesis-free theorems used are (K1-b), (SC-P),
(SC-R), `weakBckwdsDevDist_comm`, `exists_isHnCenter_of_regular` and the centre mass bound.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open RicciFlow.Geometry.ModelChange
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The child -/

variable (E) in
/-- **Child (E12): early charts at every kernel centre of the far points** (Bamler III,
lines 7244–7283; Bamler II Thm 9.31). For a row-maximal cone limit `L`, every `η₀, r₁ > 0` there
is `A₀` such that for `A ≥ A₀` and far points `x'ᵢ` (hypotheses as in (SC-E)), eventually along
`L`'s indices every `Hₙ`-centre `z` of `(x'ᵢ, Tᵢ)` at `tᵢ` carries a chart
`Φ : B(0, r₁) → M`, `Φ 0 = z`, which for every `s ∈ [Tᵢ - 131, tᵢ]` is `η₀`-controlled for `g_s`
with `|Rm|(g_s) ≤ η₀` on `Φ(B(0, r₁))`.

*Why true (route).* (CB, row level) Kantorovich–Rubinstein with the `1`-Lipschitz witness of
`WeakBckwdsDevKernelFar` and `∫ d_{tᵢ}(z, ·) dν_{x'ᵢ} ≤ √(2Hₙ)` give
`A - √(2Hₙ) ≤ ∫ d_{tᵢ}(z, ·) dν_{x, T; tᵢ}`; `W₁`-monotonicity of conjugate kernels
(Bamler I) gives `∫ d_{tᵢ}(z, ·) dν_{x, T; tᵢ} ≤ R + √(2Hₙ)`; the offset
`∫ yⱼ(tᵢ) dν_{x'ᵢ; tᵢ} = yⱼ(Tᵢ, x'ᵢ) + o(1) = o(1)` with Poincaré (`∫ yⱼ² dν ≤ 4`, line 7272)
and the variance bound at the centre give `|yⱼ(tᵢ, z)| ≤ C(n)` (along subsequences, through
the limit if no gradient bound is at hand). Then the far-point step (FP)
`WeakBckwdsDevStaticConeFarPointLimitStatement` at `(C(n), max r₁ 1)` with `s₀ = tᵢ`,
`D' = R + √(2Hₙ)` gives charts along a sub-subsequence; (FP) itself follows from the
hDevWA leaves (B2), (B3-a/b/c) through the proved glue `weakBckwdsDevSlabLimitGlue`,
`weakBckwdsDevSlabFarLimitFlatRegion_of_children` and
`weakBckwdsDevStaticConeFarPointLimit_of_slabLimit` (none of them guarded). The
sub-subsequence argument (bad centres along a subsequence contradict (FP)) turns this into
"eventually". For `η₀ ≥ 2` rescale the chart (`Φ v = Ψ(λ v)`, `λ = η₀`; FarChartSplit (RS)).

*Size.* 250–350: (CB) 120–180 (y-offset the main part), sub-subsequence glue over (FP)
80–120, rescaling 40–60.

*Refute note.* Static flat rows `ℝⁿ`: the centres are within `√(2nτ)` of `x'ᵢ`,
`Φ = z + ·`, `Rm ≡ 0`. -/
def WeakBckwdsDevFarCentreEarlyChartStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ η₀ : ℝ, 0 < η₀ → ∀ r₁ : ℝ, 0 < r₁ →
  ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) (t i) A (x' i) ∧ ∀ j, y i j (X i).time (x' i) = 0) →
    ∀ᶠ i in atTop, ∀ z : (X (L.subsequence i)).data.M,
      IsHnCenter (X (L.subsequence i)).data.S.base.metric (X (L.subsequence i)).kernel
        (x' (L.subsequence i)) (X (L.subsequence i)).time (t (L.subsequence i)) z →
      ∃ Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (𝓡 (Module.finrank ℝ E)) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (ModelChanged E (X (L.subsequence i)).data.M) ∞,
        Φ.source = Metric.ball 0 r₁ ∧
        Φ 0 = (z : ModelChanged E (X (L.subsequence i)).data.M) ∧
        ∀ s ∈ Icc ((X (L.subsequence i)).time - 131) (t (L.subsequence i)),
          WideSlabChartControlled (X (L.subsequence i)) s η₀ Φ ∧
          ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) r₁,
            Real.sqrt (normSq0S ((X (L.subsequence i)).data.S.base.metric s) (Φ v) 4
              ((X (L.subsequence i)).data.S.base.rm04 s (Φ v))) ≤ η₀

/-! ## (E3): the mass ball at a centre -/

/-- **Chebyshev at a centre.** For an `Hₙ`-centre `z` of `(x, T)` at a slice `s` of age
`≤ 2` in a regular kernel slab and `A' ≥ 160 Hₙ + 1`, the ball `B_s(z, A'/4)` carries mass
`≥ 4/5` of `ν_{x, T; s}`. -/
theorem weakBckwdsDevCentre_mass_ball (X : ClosedUnitRicciSource.{u} E) {s A' : ℝ}
    (hks : X.kernelStart ≤ s) (hsT : X.time - s ≤ 2)
    (hA' : 160 * Hn (Module.finrank ℝ E) + 1 ≤ A') {x z : X.data.M}
    (hz : IsHnCenter X.data.S.base.metric X.kernel x X.time s z) :
    4 / 5 ≤ (conjugateKernelMeasure X.data.S.base.metric X.kernel X.time x s).real
      {w | weakBckwdsDevDist X s z w < A' / 4} := by
  have hHn := Hn_pos (Module.finrank ℝ E)
  have hA'1 : 1 ≤ A' := by linarith
  have hr : 0 < A' / 4 := by linarith
  have hm := IsHnCenter.one_sub_variance_div_le_ball_mass X.isKernel hks le_rfl hz hr
  have hsub : riemannianBallOf (X.data.S.base.metric s) z (A' / 4) ⊆
      {w | weakBckwdsDevDist X s z w < A' / 4} := fun w hw =>
    ENNReal.toReal_lt_of_lt_ofReal hw
  have := X.isKernel.isProbabilityMeasure_conjugate hks hz.1 le_rfl x
  have hle := measureReal_mono (μ := conjugateKernelMeasure X.data.S.base.metric X.kernel
    X.time x s) hsub (measure_ne_top _ _)
  have hsq : 160 * Hn (Module.finrank ℝ E) ≤ A' ^ 2 := by nlinarith
  have h2 : Hn (Module.finrank ℝ E) * (X.time - s) ≤ Hn (Module.finrank ℝ E) * 2 :=
    mul_le_mul_of_nonneg_left hsT hHn.le
  have hfrac : Hn (Module.finrank ℝ E) * (X.time - s) / (A' / 4) ^ 2 ≤ 1 / 5 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  linarith

/-! ## The closure -/

/-- **(SC-E) over (E12).** `C₀ = A'/2`; the chart of the conclusion and the pseudolocality chart
are both read at one `Hₙ`-centre `z`; (SC-P), Chebyshev and (K1-b) give `d_{tᵢ}(z, x'ᵢ) < A'/2`. -/
theorem weakBckwdsDevNoExpansionFarEarlyChart_of_centreChart
    (hC : WeakBckwdsDevFarCentreEarlyChartStatement.{u} E) :
    WeakBckwdsDevNoExpansionFarEarlyChartStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ h t ht L hL
  have hn : 0 < Module.finrank ℝ E := by rw [hdim]; omega
  obtain ⟨A'₀, hB⟩ := weakBckwdsDevFarPStarContainment (E := E) hn
  set A' : ℝ := max A'₀ (160 * Hn (Module.finrank ℝ E) + 1) with hA'def
  have hA'₀ : A'₀ ≤ A' := le_max_left _ _
  have hA'H : 160 * Hn (Module.finrank ℝ E) + 1 ≤ A' := le_max_right _ _
  have hA'pos : 0 < A' := by linarith [Hn_pos (Module.finrank ℝ E)]
  refine ⟨A' / 2, fun η₀ hη₀ r₁ hr₁ => ?_⟩
  obtain ⟨rP, ηP, hrP, hηP, hP⟩ := weakBckwdsDevPseudolocalFlatBall (E := E) 1 one_pos A' hA'pos
  obtain ⟨A₁, hA₁⟩ := hC n hdim h2n Y X D ε y U ψ h t ht L hL η₀ hη₀ r₁ hr₁
  obtain ⟨A₂, hA₂⟩ := hC n hdim h2n Y X D ε y U ψ h t ht L hL ηP hηP rP hrP
  refine ⟨max A₁ A₂, fun A hA R x' hx' => ?_⟩
  have hσ : Tendsto L.subsequence atTop atTop := L.strictMono.tendsto_atTop
  filter_upwards [hA₁ A (le_trans (le_max_left _ _) hA) R x' hx',
    hA₂ A (le_trans (le_max_right _ _) hA) R x' hx',
    hσ.eventually (h.eventually_slice ht),
    hσ.eventually (h.window_tendsto.eventually_ge_atTop 131)] with i hi₁ hi₂ hsl hwin
  obtain ⟨z, hz⟩ := (X (L.subsequence i)).exists_isHnCenter_of_regular hn (h.regular _) hsl.1
    hsl.2 (x' (L.subsequence i))
  obtain ⟨Φ, hs, h0, hctl⟩ := hi₁ z hz
  obtain ⟨Φ₂, hs₂, h0₂, hctl₂⟩ := hi₂ z hz
  have hts := ht (L.subsequence i)
  have hreg : Icc ((X (L.subsequence i)).time - 131) (X (L.subsequence i)).time ⊆
      (X (L.subsequence i)).domain.regular := fun s hs' =>
    h.regular _ ⟨by linarith [h.kernel_start (L.subsequence i), hs'.1], hs'.2⟩
  have ht₀ : t (L.subsequence i) ∈
      Icc ((X (L.subsequence i)).time - 2) ((X (L.subsequence i)).time - 1) :=
    ⟨by linarith [hts.2], by linarith [hts.1]⟩
  have hcurv := hP (X (L.subsequence i)) hreg (t (L.subsequence i)) ht₀ z Φ₂ hs₂ h0₂ hctl₂
  have hcurv' : ∀ s' ∈ Icc (t (L.subsequence i)) (X (L.subsequence i)).time,
      ∀ w : (X (L.subsequence i)).data.M,
        weakBckwdsDevDist (X (L.subsequence i)) (t (L.subsequence i)) z w < A' →
        Real.sqrt (normSq0S ((X (L.subsequence i)).data.S.base.metric s') w 4
          ((X (L.subsequence i)).data.S.base.rm04 s' w)) ≤ 1 := fun s' hs' w hw =>
    hcurv s' ⟨by linarith [hs'.1, hts.2], hs'.2⟩ (t (L.subsequence i))
      ⟨by linarith [hts.2], by linarith [hts.1]⟩ w hw
  have hmass := weakBckwdsDevCentre_mass_ball (X (L.subsequence i)) hsl.1 hts.2 hA'H hz
  have hd := hB A' hA'₀ (X (L.subsequence i)) (h.regular _) (t (L.subsequence i)) hsl.1 hts
    (x' (L.subsequence i)) z hcurv' hmass
  refine ⟨z, Φ, hs, h0, hctl, ?_⟩
  rw [weakBckwdsDevDist_comm]
  exact hd.le

/-- **(IG-SC) over (E12) alone**, with the proved (SC-R) `weakBckwdsDevNoExpansionRowSliceChart`
and the proved (SC-P). -/
theorem weakBckwdsDevNoExpansionCurvBallSliceChart_of_centreChart
    (hC : WeakBckwdsDevFarCentreEarlyChartStatement.{u} E) :
    WeakBckwdsDevNoExpansionCurvBallSliceChartStatement.{u} E :=
  weakBckwdsDevNoExpansionCurvBallSliceChart_of_children
    (weakBckwdsDevNoExpansionFarEarlyChart_of_centreChart hC)
    weakBckwdsDevNoExpansionRowSliceChart

end RicciFlow.Bamler.Structure
