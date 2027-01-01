/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevStaticConeFarKernelSplit

/-! # (KP-up) over a row-level `W₁` step and a pole-drift child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
lines 7186–7199 (static split cone limit), 7244 (`ν_{x'ᵢ} → μ`), 7270–7277.

Target: (KP-up) `WeakBckwdsDevStaticConeFarMomentUpperStatement`
(`WeakBckwdsDevStaticConeFarKernelSplit.lean`).

* **Row level (proved).** For `s₀ ≤ t ≤ T`, `W₁` monotonicity under Ricci flow applied to the
  terminal pair `(ν_{x', T; t}, δ_q)` at time `t` (the mixture of the first is `ν_{x', T; s₀}`
  by the reproduction formula, of the second `ν_{q, t; s₀}`) and the `W₁` triangle through
  `ν_{q, t; s₀}` give
  `∫ d_{s₀}(q, ·) dν_{x', T; s₀} ≤ ∫ d_{s₀}(q, ·) dν_{q, t; s₀} + ∫ d_t(q, ·) dν_{x', T; t}`
  (`integral_weakBckwdsDevDist_le_poleDrift_add`).
* **Child (PD)** `WeakBckwdsDevStaticConeFarPoleDriftStatement`: the conjugate heat kernel
  based at a row point `(q, t)` near `ν_{x', T; t}` stays within `B` of its pole `q` (first
  moment for `g_{s₀}`) at every slice `s₀ ∈ [T - 131, t]`. It removes the far kernel
  `ν_{x', T; s₀}` from (KP-up); `x'` only locates `q` far from the cone axis.

`weakBckwdsDevStaticConeFarMomentUpper_of_poleDrift` closes (KP-up) over (PD) with
`B_up = B_PD + C₀`. No proof here uses `LemWeakBckwdsPseudoStatement`, (FX), (SC), (WC1),
(WC2), (PW-*), (K′), (D), (D-K), (K1)/(K1-a), `hstar` or any spine box.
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

/-! ## The child -/

variable (E) in
/-- **Child (PD): kernels based near the far kernel stay near their poles** (Bamler III,
lines 7186–7199, 7244, 7270–7277). For a row-maximal cone limit `L` and every `C₀` there are
`B, A₁` such that for `A ≥ A₁`, `R` and far points `x'ᵢ` as in (S1), eventually along `L`,
every slice `s₀ ∈ [T - 131, t]` and every row point `q` with
`∫ d_t(q, ·) dν_{x', T; t} ≤ C₀` satisfy `∫ d_{s₀}(q, ·) dν_{q, t; s₀} ≤ B`.

*Why true.* By contradiction and a sub-subsequence: the rows `𝔽`-converge on `[-131, -1]`
to the static split cone `(C(S¹_θ) × ℝⁿ⁻²) × ℝ₋` (lines 7186–7199), `ν_{x'ₖ} → μ` (line 7244),
`tₖ → t∞`, `s₀ₖ → s∞`, `qₖ → q∞` with `∫ d(q∞, ·) dμ_{t∞} ≤ C₀`; since `μ` is `W₁`-far by `A`
from `ν_{x∞}` and `∫ y dμ_{t∞} = y(T, x') = 0`, `q∞` has cone radius `≥ A - C₀ - C(n, Y)`, so
for `A ≥ A₁` a parabolic ball of radius `≫ √131` about `(q∞, t∞)` lies in the flat static
regular part, where the rows converge smoothly (Bamler II Thm 9.31) and
`ν_{qₖ, tₖ} → ν_{q∞, t∞}` (point/kernel compactness). On the static cone
`ν_{q∞, t∞; s∞} = H_{t∞ - s∞}(q∞, ·)` and `Δ d²_{q∞} ≤ 2n` (`RCD(0, n)`, `θ ≤ 2π`) give
`∫ d(q∞, ·) dν_{q∞, t∞; s∞} ≤ √(2n · 131)`; uniform second moments (`H_n`-variance) pass the
first moment to the limit, so `B = √(262 n) + 1` contradicts. *Refute note:* static flat `ℝⁿ`:
`ν_{q, t; s₀} = N(q, 2(t - s₀))`, `∫ |q - ·| dν ≤ √(2n (t - s₀)) ≤ √(262 n)`.
*Row-level alternative:* a local Gaussian lower bound for `K(q, t; ·, s₀)` on a δ-flat static
parabolic ball (Perelman's reduced-distance Harnack) gives `ν_{q, t; s₀}(B(q, C√(t - s₀))) > 1/2`,
and an `H_n`-centre `z` has `ν(B(z, √(2 H_n (t - s₀)))) ≥ 1/2`, so `d(q, z) ≤ C'(n)`. -/
def WeakBckwdsDevStaticConeFarPoleDriftStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ C₀ : ℝ, ∃ B A₁ : ℝ, ∀ A : ℝ, A₁ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) (t i) A (x' i) ∧ ∀ j, y i j (X i).time (x' i) = 0) →
    ∀ᶠ k in atTop,
    ∀ s₀ ∈ Icc ((X (L.subsequence k)).time - 131) (t (L.subsequence k)),
    ∀ q : (X (L.subsequence k)).data.M,
      (∫ w, weakBckwdsDevDist (X (L.subsequence k)) (t (L.subsequence k)) q w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (x' (L.subsequence k)) (t (L.subsequence k)))) ≤ C₀ →
      (∫ w, weakBckwdsDevDist (X (L.subsequence k)) s₀ q w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (t (L.subsequence k)) q s₀)) ≤ B

/-! ## Row level -/

/-- **Row-level step.** For `kernelStart ≤ s₀ ≤ t ≤ T`, `W₁` monotonicity on the terminal pair
`(ν_{x', T; t}, δ_q)` and the `W₁` triangle through `ν_{q, t; s₀}`:
`∫ d_{s₀}(q, ·) dν_{x', T; s₀} ≤ ∫ d_{s₀}(q, ·) dν_{q, t; s₀} + ∫ d_t(q, ·) dν_{x', T; t}`. -/
theorem integral_weakBckwdsDevDist_le_poleDrift_add (X : ClosedUnitRicciSource.{u} E)
    (hreg : Icc X.kernelStart X.time ⊆ X.domain.regular) {s₀ t : ℝ}
    (has : X.kernelStart ≤ s₀) (hst : s₀ ≤ t) (htT : t ≤ X.time) (x' q : X.data.M) :
    ∫ w, weakBckwdsDevDist X s₀ q w
        ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time x' s₀) ≤
      (∫ w, weakBckwdsDevDist X s₀ q w
        ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel t q s₀)) +
      ∫ w, weakBckwdsDevDist X t q w
        ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time x' t) := by
  have hreg' : Ioo X.kernelStart X.time ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hreg
  have hg : MetricFamilyLocallySmoothOn X.data.S.base.metric X.kernelStart X.time :=
    X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hreg
  have hSR : ∀ v ∈ Ioo s₀ t, ∀ (p : X.data.M) (w : TangentSpace 𝓘(ℝ, E) p),
      -2 * ricciTensor (X.data.S.base.metric v) p w w ≤
        deriv (fun u => (X.data.S.base.metric u).inner p w w) v := by
    intro v hv p w
    have hh := (metricDerivAt X.data.S X.data.isSolution
      ⟨v, hreg' ⟨has.trans_lt hv.1, hv.2.trans_le htT⟩⟩ p w w).deriv
    simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using hh.symm.le
  have hm := X.isKernel.wassersteinOne_mixture_le hg has hst htT hSR
    (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel (has.trans hst) htT
      le_rfl x') (Measure.dirac q).toProbabilityMeasure
  rw [show conjugateKernelMixture X.data.S.base.metric X.kernel X.isKernel has hst htT
      (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel (has.trans hst) htT
        le_rfl x') =
      conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel has
        (hst.trans htT) le_rfl x' from
      X.isKernel.conjugateKernelMixture_conjugate has hst htT le_rfl x',
    conjugateKernelMixture_dirac, riemannianWassersteinOne_comm (X.data.S.base.metric s₀),
    riemannianWassersteinOne_comm (X.data.S.base.metric t)] at hm
  have hm' := ENNReal.toReal_mono (riemannianWassersteinOne_ne_top _ _ _) hm
  rw [riemannianWassersteinOne_dirac_toReal_eq_integral] at hm'
  have htri := riemannianWassersteinOne_toReal_triangle (X.data.S.base.metric s₀)
    (Measure.dirac q).toProbabilityMeasure
    (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel has hst htT q)
    (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel has (hst.trans htT)
      le_rfl x')
  rw [riemannianWassersteinOne_dirac_toReal_eq_integral,
    riemannianWassersteinOne_dirac_toReal_eq_integral] at htri
  exact htri.trans (add_le_add le_rfl hm')

/-! ## (KP-up) over (PD) -/

/-- **(KP-up) over (PD).** Given `C₀`, take `B, A₁` from (PD) at `C₀`; eventually
`Dᵢ ≥ 131`, so `kernelStart ≤ T - 131 ≤ s₀`, and the row-level step gives
`∫ d_{s₀}(q, ·) dν_{x', T; s₀} ≤ B + C₀`. -/
theorem weakBckwdsDevStaticConeFarMomentUpper_of_poleDrift
    (hPD : WeakBckwdsDevStaticConeFarPoleDriftStatement.{u} E) :
    WeakBckwdsDevStaticConeFarMomentUpperStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL C₀
  obtain ⟨B, A₁, hPD'⟩ := hPD n hdim h2n Y X D ε y U ψ hrows t ht L hL C₀
  refine ⟨B + C₀, A₁, fun A hA R x' hx' => ?_⟩
  filter_upwards [hPD' A hA R x' hx',
    L.strictMono.tendsto_atTop.eventually (hrows.window_tendsto.eventually_ge_atTop 131)]
    with k hk hwin s₀ hs₀ q hq
  have hts := ht (L.subsequence k)
  have has : (X (L.subsequence k)).kernelStart ≤ s₀ := by
    linarith [hrows.kernel_start (L.subsequence k), hs₀.1]
  have hrow := integral_weakBckwdsDevDist_le_poleDrift_add (X (L.subsequence k))
    (hrows.regular _) has hs₀.2 (by linarith [hts.1]) (x' (L.subsequence k)) q
  linarith [hk s₀ hs₀ q hq]

end RicciFlow.Bamler.Structure
