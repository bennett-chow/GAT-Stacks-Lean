/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevPoleHEControlProof

/-! # (FC-M) over an entropy child and a second-moment child, and (FC)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
lines 7244, 7270–7277; `Prop_properties_splitting_map` (l.3824). Bamler I (arXiv:2006.16227)
§5 (Nash entropy oscillation), §11 (Poincaré inequality for `ν`).

J190's (FC-M) `WeakBckwdsDevStaticConeFarPoleMomentStatement` is the conjunction of an entropy
lower bound at the far pole and a second-moment bound of the splitting map there. Following
J215's sketch, neither needs the Bamler II slab input (B2) nor the far flat region (B3); both are
row-level. They are split here:

* **(FC-M-E)** `WeakBckwdsDevFarPoleEntropyStatement`: rows satisfying (i)–(v) have `A'` with
  `𝒩_{x', T}(1) ≥ -A'` eventually, for every `R` and poles `x'` with `d_T(x, x') ≤ R`
  (row-level; no limit, no far-ness). PROVED here (`weakBckwdsDevFarPoleEntropy`).
* **(FC-M-Q)** `WeakBckwdsDevStaticConeFarPoleSecondMomentStatement`: the second-moment half of
  (FC-M), verbatim.

`weakBckwdsDevStaticConeFarPoleMoment_of_children` closes (FC-M) over them, and
`weakBckwdsDevStaticConeFarCoord_of_momentChildren` closes (FC) over them with J204's proved
(FC-H) `weakBckwdsDevPoleHEControl` and J190's closer. With (FC-M-E) proved,
`weakBckwdsDevStaticConeFarPoleMoment_of_secondMoment` and
`weakBckwdsDevStaticConeFarCoord_of_secondMoment` rest on (FC-M-Q) alone.

No proof here uses `LemWeakBckwdsPseudoStatement`, (WC1), (WC2), (PW-S/P/R/W), (K′), (D),
(D-K), (K1)/(K1-a), (SC) or (FX).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open RicciFlow.Geometry.ModelChange RicciFlow.Bamler.Transport
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The children of (FC-M) -/

variable (E) in
/-- **Child (FC-M-E): Nash entropy at poles a bounded distance from the basepoint** (Bamler
III, line 7244; Bamler I, §5). Rows satisfying (i)–(v) have `A'` such that for every
`R` and poles `x'ᵢ` with eventually `d_{Tᵢ}(xᵢ, x'ᵢ) ≤ R`, eventually `𝒩_{x', T}(1) ≥ -A'`.

*Why true.* Fix `τ = max 1 R²`; eventually `εᵢ τ ≤ 1` and `Dᵢ ≥ τ`. Almost selfsimilarity
(`IsAlmostSelfsimilar.pointedNashEntropy_ge`, anchor `𝒩_{x, T}(1) ≥ -Y`) gives
`𝒩_{x, T}(τ) ≥ -(Y + 1)`, and its scalar clause gives `R ≥ -εᵢ ≥ -1/τ` at `T - τ`. The
Wasserstein transport of the Nash entropy (`pointedNashEntropy_ge_of_wassersteinOne_le`, with
`r = T`, both kernels Dirac at `T`, `W₁ = d_T(x, x') ≤ R ≤ √τ`) gives
`𝒩_{x', T}(τ) ≥ -nashTransportLowerBudget n (-1) (Y + 1) 1 0`, a constant independent of `R`;
monotonicity in the scale (`pointedNashEntropy_ge_of_reference_le`) moves it to scale `1`.
Proved below (`weakBckwdsDevFarPoleEntropy`). *Refute note:* static flat `ℝⁿ`: `𝒩 ≡ 0`. -/
def WeakBckwdsDevFarPoleEntropyStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∃ A' : ℝ, ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R) →
    ∀ᶠ i in atTop,
      -A' ≤ pointedNashEntropy (X i).data.S.base.metric (X i).kernel ((X i).time - 1)
        (X i).time (x' i)

variable (E) in
/-- **Child (FC-M-Q): second moments of the splitting map at the far pole** (Bamler III, lines
7270–7277; `Prop_properties_splitting_map`, l.3824; Bamler I, §11). The second half of
(FC-M), verbatim: for a row-maximal cone limit `L` and every `D₀` there are `Cm, A₁` such that
for `A ≥ A₁`, `R` and far points `x'ᵢ` as in (S1), eventually along `L`,
`∫ yⱼ(s)² dν_{x', T; s} ≤ Cm` for `s ∈ [T - D₀, T]`.

*Why true.* `∫ yⱼ(s) dν_{x', T; s} = yⱼ(T, x') = 0`, so by the Poincaré inequality for the
conjugate heat kernel (`kernel_lp_poincare`)
`∫ yⱼ(s)² dν_{x'; s} ≤ 2 (T - s) ∫ |∇yⱼ(s)|² dν_{x'; s}`. `|∇yⱼ|²` is a subsolution, so
`s ↦ ∫ |∇yⱼ(s)|² dν_{x'; s}` is nonincreasing; at `T - τ`, `τ ≫ R²` (allowed once
`εₖ⁻¹, Dₖ ≫ R²`), the kernel comparison of `ν_{x'; T - τ}` with `ν_{x; T - τ}` has constants
depending only on `(n, Y)`, and the strong splitting bounds with hypercontractivity
give `∫ |∇yⱼ|⁴ dν_{x; T - τ} ≤ C(n)`. So `Cm = C(n, Y) max D₀ 0`. *Size:* 250–400 lines
(Poincaré for `ν`, subsolution monotonicity, kernel comparison); split further first.
*Refute note:* static flat `ℝⁿ`, linear `y` of slope one, `y(x') = 0`:
`∫ y² dN(x', 2(T - s)) = 2 (T - s) ≤ 2 D₀`. -/
def WeakBckwdsDevStaticConeFarPoleSecondMomentStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ D₀ : ℝ, ∃ Cm A₁ : ℝ, ∀ A : ℝ, A₁ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) (t i) A (x' i) ∧ ∀ j, y i j (X i).time (x' i) = 0) →
    ∀ᶠ k in atTop,
      ∀ j, ∀ s ∈ Icc ((X (L.subsequence k)).time - D₀) (X (L.subsequence k)).time,
        (∫ w, y (L.subsequence k) j s w ^ 2
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (x' (L.subsequence k)) s)) ≤ Cm

/-! ## (FC-M-E), proved -/

/-- **(FC-M-E) proved.** `A' = nashTransportLowerBudget n (-1) (Y + 1) 1 0`. For `R` put
`τ = R² + 2`; eventually `εᵢ < τ⁻¹`, `Dᵢ ≥ τ` and `d_T(x, x') ≤ R`. Almost selfsimilarity at
the larger tolerance `τ⁻¹` (band `[T - τ, T - τ⁻¹]`) gives `𝒩_{x, T}(τ) ≥ -(Y + 1)` and
`R ≥ -τ⁻¹` at `T - τ`; the Wasserstein transport with Dirac kernels at `T` and
`d_T(x, x') ≤ √τ` moves the bound to `x'`; monotonicity moves it to scale `1`. -/
theorem weakBckwdsDevFarPoleEntropy : WeakBckwdsDevFarPoleEntropyStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows
  have hn : 0 < Module.finrank ℝ E := by rw [hdim]; omega
  have : NeZero (Module.finrank ℝ E) := ⟨hn.ne'⟩
  refine ⟨nashTransportLowerBudget (Module.finrank ℝ E) (-1) (Y + 1) 1 0, fun R x' hx' => ?_⟩
  set τ : ℝ := R ^ 2 + 2 with hτ
  have hτ2 : 2 ≤ τ := by rw [hτ]; linarith [sq_nonneg R]
  have hτpos : 0 < τ := by linarith
  filter_upwards [hx', hrows.window_tendsto.eventually_ge_atTop τ,
    hrows.tolerance_tendsto.eventually (gt_mem_nhds (inv_pos.mpr hτpos))] with i hR hD hε
  have hreg := hrows.regular i
  have hK := (X i).isKernel
  have hg : MetricFamilyLocallySmoothOn (X i).data.S.base.metric (X i).kernelStart
      (X i).time := (X i).data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hreg
  have hflow : Ioo (X i).kernelStart (X i).time ⊆ (X i).domain.regular :=
    Ioo_subset_Icc_self.trans hreg
  have hcar : Icc (X i).kernelStart (X i).time ⊆ (X i).domain.carrier :=
    hreg.trans (X i).domain.regular_subset
  have has : (X i).kernelStart ≤ (X i).time - τ := by linarith [hrows.kernel_start i]
  have hsr : (X i).time - τ < (X i).time := by linarith
  have hτinv : τ⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hτinv' : τ⁻¹ ≤ τ := hτinv.le.trans (by linarith)
  have hss := (hrows.selfsimilar i).mono hε.le hτinv
  have hstart : splittingStart (X i).time τ⁻¹ 1 = (X i).time - τ := by
    simp only [splittingStart, one_pow, mul_one, inv_inv]
  have hband : (X i).time - τ ∈
      Icc (splittingStart (X i).time τ⁻¹ 1) (splittingEnd (X i).time τ⁻¹ 1) := by
    refine ⟨hstart.le, ?_⟩
    simp only [splittingEnd, one_pow, mul_one]
    linarith
  have hanchor : -Y ≤ pointedNashEntropy (X i).data.S.family.metric (X i).kernel
      ((X i).time - 1 ^ 2) (X i).time (X i).data.basepoint := by
    rw [one_pow]; exact hrows.entropy i
  have hNx := hss.pointedNashEntropy_ge (X i).data.isSolution hK hg (has.trans_eq hstart.symm)
    le_rfl hflow hcar hanchor hband
  rw [SolutionOn.family_metric] at hNx
  have hscal : ∀ z, (-1 : ℝ) / ((X i).time - ((X i).time - τ)) ≤
      metricScalarAt ((X i).data.S.base.metric ((X i).time - τ)) z := by
    intro z
    have h := hss.scalar_lower _ hband z
    simp only [inv_one, one_pow, mul_one, SolutionOn.family_metric] at h
    rw [sub_sub_cancel, neg_div, one_div]
    exact h
  have hNx' := pointedNashEntropy_ge_of_wassersteinOne_le (-1) (Y + 1) 1 0 (X i).data.S
    (X i).data.isSolution hK hg hflow hcar has hsr le_rfl le_rfl le_rfl le_rfl hn
    (X i).data.basepoint (x' i) hscal (by simp) ?_ (by linarith)
  · exact (pointedNashEntropy_ge_of_reference_le (X i).data.S (X i).data.isSolution hK hg le_rfl
      hflow hcar hn has (by linarith) (by linarith) (x' i) hNx')
  · rw [conjugateKernelProbability_self, conjugateKernelProbability_self,
      riemannianWassersteinOne_dirac_dirac, sub_sub_cancel, NNReal.coe_one, one_mul]
    refine hR.trans ((le_abs_self R).trans ?_)
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)

/-! ## (FC-M) and (FC) over the children -/

/-- **(FC-M) over (FC-M-E) and (FC-M-Q).** `A'` comes from (FC-M-E) (before `D₀`); the
entropy bound holds eventually on all rows, hence eventually along `L` (`L.subsequence` is
strictly monotone); `Cm, A₁` come from (FC-M-Q) at `D₀`. -/
theorem weakBckwdsDevStaticConeFarPoleMoment_of_children
    (hE : WeakBckwdsDevFarPoleEntropyStatement.{u} E)
    (hQ : WeakBckwdsDevStaticConeFarPoleSecondMomentStatement.{u} E) :
    WeakBckwdsDevStaticConeFarPoleMomentStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨A', hE'⟩ := hE n hdim h2n Y X D ε y U ψ hrows
  refine ⟨A', fun D₀ => ?_⟩
  obtain ⟨Cm, A₁, hQ'⟩ := hQ n hdim h2n Y X D ε y U ψ hrows t ht L hL D₀
  refine ⟨Cm, A₁, fun A hA R x' hx' => ?_⟩
  filter_upwards [L.strictMono.tendsto_atTop.eventually (hE' R x' (hx'.mono fun _ h => h.1)),
    hQ' A hA R x' hx'] with k hk₁ hk₂
  exact ⟨hk₁, hk₂⟩

/-- **(FC) over (FC-M-E) and (FC-M-Q).** J190's closer
`weakBckwdsDevStaticConeFarCoord_of_children` with J204's proved (FC-H)
`weakBckwdsDevPoleHEControl` and (FC-M) from its children. -/
theorem weakBckwdsDevStaticConeFarCoord_of_momentChildren
    (hE : WeakBckwdsDevFarPoleEntropyStatement.{u} E)
    (hQ : WeakBckwdsDevStaticConeFarPoleSecondMomentStatement.{u} E) :
    WeakBckwdsDevStaticConeFarCoordStatement.{u} E :=
  weakBckwdsDevStaticConeFarCoord_of_children weakBckwdsDevPoleHEControl
    (weakBckwdsDevStaticConeFarPoleMoment_of_children hE hQ)

/-- **(FC-M) over (FC-M-Q) alone**, (FC-M-E) being proved. -/
theorem weakBckwdsDevStaticConeFarPoleMoment_of_secondMoment
    (hQ : WeakBckwdsDevStaticConeFarPoleSecondMomentStatement.{u} E) :
    WeakBckwdsDevStaticConeFarPoleMomentStatement.{u} E :=
  weakBckwdsDevStaticConeFarPoleMoment_of_children weakBckwdsDevFarPoleEntropy hQ

/-- **(FC) over (FC-M-Q) alone**: (FC-H) (J204) and (FC-M-E) are proved. -/
theorem weakBckwdsDevStaticConeFarCoord_of_secondMoment
    (hQ : WeakBckwdsDevStaticConeFarPoleSecondMomentStatement.{u} E) :
    WeakBckwdsDevStaticConeFarCoordStatement.{u} E :=
  weakBckwdsDevStaticConeFarCoord_of_momentChildren weakBckwdsDevFarPoleEntropy hQ

end RicciFlow.Bamler.Structure
