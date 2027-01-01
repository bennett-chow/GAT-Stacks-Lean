/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevStaticConeLimitSplit
import RicciFlow.Bamler.Structure.WeakBckwdsDevWideSlabRowDriftProof

/-! # (FX) `WeakBckwdsDevStaticConeFarKernelStatement` over two limit children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
lines 7244 (`ν_{x'ᵢ} → μ`) and 7262–7281 (Claim `Cl_x_pp_no_expansion`).

Target: `WeakBckwdsDevStaticConeFarKernelStatement` (`WeakBckwdsDevStaticConeLimitSplit.lean`).
Its three conclusions are treated separately.

* **Upper bound, row level (proved).** `W₁` monotonicity under Ricci flow
  (`IsEvolvingHeatKernel.wassersteinOne_mixture_le` on `δ_x, δ_{x'}`) gives
  `d_{W₁}^{g_s}(ν_{x', T; s}, ν_{x, T; s}) ≤ d_T(x, x') ≤ R`, and the `W₁` triangle gives
  `∫ d_s(z, ·) dν_{x, T; s} ≤ C + R` (`weakBckwdsDevDist_integral_le_add_dist`).
* **Lower bound over (KP).** The Kantorovich–Rubinstein witness of `WeakBckwdsDevKernelFar` at
  slice `s` and the `W₁` triangle give `A' ≤ ∫ d_s(z, ·) dν_{x'} + ∫ d_s(z, ·) dν_x`
  (`le_integral_add_of_weakBckwdsDevKernelFar`), so the lower bound follows from the persistence
  of the kernel separation from slice `t` back to every slice `s₀ ∈ [T - 131, t]`:
  (KP) `WeakBckwdsDevStaticConeFarKernelPersistStatement`. `W₁` monotonicity runs the other way
  (`W₁` at `s₀ ≤ t` is at most `W₁` at `t`), so (KP) is a genuine limit statement.
* **Coordinates over (FC).** `WeakBckwdsDevStaticConeFarCoordStatement`, the third conclusion of
  (FX) itself (no pointwise gradient bound is part of `IsStrongSplittingMap`).

`weakBckwdsDevStaticConeFarKernel_of_children` closes (FX) over (KP) and (FC) with
`B = max (B_KP + C) (max B_FC C)`.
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

/-! ## The two children -/

variable (E) in
/-- **Child (KP): far kernels stay `W₁`-separated back across the slab** (Bamler III,
lines 7244, 7262–7277). For a row-maximal cone limit `L` there are `B, A₁` such that for
`A ≥ A₁`, `R` and far points `x'ᵢ` as in (S1) (`d_T(x, x'ᵢ) ≤ R`, `W₁^{g_t}`-separation `A` of
`ν_{x'ᵢ, T}` from `ν_{x, T}` at the slice `t`, `y(T, x'ᵢ) = 0`), eventually along `L`, the
separation is at least `A/2 - B` at every slice `s₀ ∈ [T - 131, t]`.

*Why true.* (1) It follows from (FX) itself, so it is no stronger than the producer: for
`s₀ ∈ [T - 131, t]` take an `H_n`-centre `z` of `ν_{x', T; s₀}`, so
`∫ d_{s₀}(z, ·) dν_{x'} ≤ C₀ := √(131 H_n)`; (FX) with `C = C₀` gives
`∫ d_{s₀}(z, ·) dν_x ≥ A/2 - B_FX`, and the `1`-Lipschitz function `h = -d_{s₀}(z, ·)` witnesses
the separation `A/2 - B_FX - C₀`. (2) Source: along a further subsequence the rows
`𝔽`-converge to the static split cone `ℛ = (C(S¹_θ) × ℝⁿ⁻²) × ℝ₋` (lines 7186–7199, every
time time-wise) and `ν_{x'ᵢ} → μ` (line 7244); line 7275 gives `z'∞` with
`W₁(ν_{x∞; t*}, δ_{z'∞}) ≥ A/2` and `Var(μ_{t*}, δ_{z'∞}) ≤ C₀`, hence cone radius
`r(z'∞) ≥ A/2 - C₀'`. The static flow and `Δ d² ≤ 2n` on the cone keep `μ_s` within
`√(C₀ + 262 n)` of `z'∞` and `ν_{x∞; s}` within `C''(n)` of the axis for `s ∈ [-131, t*]`, so
the limit separation is `≥ A/2 - B` at every such `s`; the isometric embeddings of the
correspondence carry it back to the rows. -/
def WeakBckwdsDevStaticConeFarKernelPersistStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∃ B A₁ : ℝ, ∀ A : ℝ, A₁ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) (t i) A (x' i) ∧ ∀ j, y i j (X i).time (x' i) = 0) →
    ∀ᶠ k in atTop,
    ∀ s₀ ∈ Icc ((X (L.subsequence k)).time - 131) (t (L.subsequence k)),
      WeakBckwdsDevKernelFar (X (L.subsequence k)) s₀ (A / 2 - B) (x' (L.subsequence k))

variable (E) in
/-- **Child (FC): bounded splitting coordinates near far kernels** (Bamler III, lines
7270–7277). For a row-maximal cone limit `L` and every `C` there are `B, A₁` such that for
`A ≥ A₁`, `R` and far points `x'ᵢ` as in (S1), eventually along `L`, every row point `z` with
`∫ d_{s₀}(z, ·) dν_{x', T; s₀} ≤ C`, `s₀ ∈ [T - 131, t]`, has `|yⱼ(s₀, z)| ≤ B`.

*Why true.* It is the third conclusion of (FX). Row level: `yⱼ` solves the heat equation on
`[T - Dᵢ, T]`, so `∫ yⱼ(s₀, ·) dν_{x', T; s₀} = yⱼ(T, x') = 0`; the claim is a bound on the
oscillation of `yⱼ(s₀, ·)` over the `W₁`-ball of radius `C` about `ν_{x'; s₀}`. Limit: along a
further subsequence `ν_{x'ᵢ} → μ` (line 7244) with `|y∞(z'∞)|² ≤ C₀` and `Var(μ_s, δ_{z'∞})`
bounded for `s ∈ [-131, t*]` (line 7275); for `A ≥ A₁` the ball of radius
`C + √(C₀ + 262 n) + 1` about `z'∞` lies in the flat regular part, where `yⱼ` converges smoothly
(Bamler II Thm 9.31) to the `1`-Lipschitz coordinate `y∞,ⱼ`, so
`B = C + √(C₀ + 262 n) + √C₀ + 1` works. (Static flat rows `ℝⁿ`, `y` linear: `B = C + √(262 n)`.)
-/
def WeakBckwdsDevStaticConeFarCoordStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ C : ℝ, ∃ B A₁ : ℝ, ∀ A : ℝ, A₁ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) (t i) A (x' i) ∧ ∀ j, y i j (X i).time (x' i) = 0) →
    ∀ᶠ k in atTop,
    ∀ s₀ ∈ Icc ((X (L.subsequence k)).time - 131) (t (L.subsequence k)),
    ∀ z : (X (L.subsequence k)).data.M,
      (∫ w, weakBckwdsDevDist (X (L.subsequence k)) s₀ z w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (x' (L.subsequence k)) s₀)) ≤ C →
      ∀ j, |y (L.subsequence k) j s₀ z| ≤ B

/-! ## Row-level `W₁` facts -/

/-- **Upper bound, row level.** By `W₁` monotonicity under Ricci flow and the `W₁` triangle,
`∫ d_s(z, ·) dν_{x, T; s} ≤ ∫ d_s(z, ·) dν_{x', T; s} + d_T(x, x')`. -/
theorem weakBckwdsDevDist_integral_le_add_dist (X : ClosedUnitRicciSource.{u} E)
    (hreg : Icc X.kernelStart X.time ⊆ X.domain.regular) {s : ℝ}
    (has : X.kernelStart ≤ s) (hsT : s ≤ X.time) (x x' z : X.data.M) :
    ∫ w, weakBckwdsDevDist X s z w
        ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time x s) ≤
      (∫ w, weakBckwdsDevDist X s z w
        ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time x' s)) +
      weakBckwdsDevDist X X.time x x' := by
  have hreg' : Ioo X.kernelStart X.time ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hreg
  have hg : MetricFamilyLocallySmoothOn X.data.S.base.metric X.kernelStart X.time :=
    X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hreg
  have hSR : ∀ v ∈ Ioo s X.time, ∀ (q : X.data.M) (w : TangentSpace 𝓘(ℝ, E) q),
      -2 * ricciTensor (X.data.S.base.metric v) q w w ≤
        deriv (fun u => (X.data.S.base.metric u).inner q w w) v := by
    intro v hv q w
    have hh := (metricDerivAt X.data.S X.data.isSolution
      ⟨v, hreg' ⟨has.trans_lt hv.1, hv.2⟩⟩ q w w).deriv
    simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using hh.symm.le
  have hm := X.isKernel.wassersteinOne_mixture_le hg has hsT le_rfl hSR
    (Measure.dirac x).toProbabilityMeasure (Measure.dirac x').toProbabilityMeasure
  rw [conjugateKernelMixture_dirac, conjugateKernelMixture_dirac,
    riemannianWassersteinOne_dirac_dirac, riemannianWassersteinOne_comm] at hm
  have hm' := ENNReal.toReal_mono (riemannianEDistOf_ne_top _ _ _) hm
  have htri := riemannianWassersteinOne_toReal_triangle (X.data.S.base.metric s)
    (Measure.dirac z).toProbabilityMeasure
    (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel has hsT le_rfl x')
    (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel has hsT le_rfl x)
  rw [riemannianWassersteinOne_dirac_toReal_eq_integral,
    riemannianWassersteinOne_dirac_toReal_eq_integral] at htri
  exact htri.trans (add_le_add le_rfl hm')

/-- **Lower bound, row level.** A Kantorovich–Rubinstein separation `A` of `ν_{q, T; s}` from
`ν_{x, T; s}` and the `W₁` triangle through `δ_z`:
`A ≤ ∫ d_s(z, ·) dν_{q, T; s} + ∫ d_s(z, ·) dν_{x, T; s}`. -/
theorem le_integral_add_of_weakBckwdsDevKernelFar (X : ClosedUnitRicciSource.{u} E)
    {s A : ℝ} (has : X.kernelStart ≤ s) (hsT : s ≤ X.time) {q : X.data.M}
    (hfar : WeakBckwdsDevKernelFar X s A q) (z : X.data.M) :
    A ≤ (∫ w, weakBckwdsDevDist X s z w
        ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time q s)) +
      ∫ w, weakBckwdsDevDist X s z w
        ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time X.data.basepoint s) := by
  obtain ⟨h, hlip, hA⟩ := hfar
  set μq := conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel has hsT
    le_rfl q with hμq
  set μx := conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel has hsT
    le_rfl X.data.basepoint with hμx
  have hf : ∀ a b, edist (h a) (h b) ≤ riemannianEDistOf (X.data.S.base.metric s) a b := by
    intro a b
    rw [edist_dist, Real.dist_eq,
      ← ENNReal.ofReal_toReal (riemannianEDistOf_ne_top (X.data.S.base.metric s) a b)]
    exact ENNReal.ofReal_le_ofReal (hlip a b)
  have hW := (riemannianWassersteinOne_le_iff_lipschitz (X.data.S.base.metric s) μq μx
    (riemannianWassersteinOne (X.data.S.base.metric s) μq μx)).mp le_rfl h hf
  have hW' := (ENNReal.ofReal_le_iff_le_toReal (riemannianWassersteinOne_ne_top _ _ _)).mp hW
  have htri := riemannianWassersteinOne_toReal_triangle (X.data.S.base.metric s) μq
    (Measure.dirac z).toProbabilityMeasure μx
  rw [riemannianWassersteinOne_comm (X.data.S.base.metric s) μq
    (Measure.dirac z).toProbabilityMeasure,
    riemannianWassersteinOne_dirac_toReal_eq_integral,
    riemannianWassersteinOne_dirac_toReal_eq_integral] at htri
  exact hA.trans (hW'.trans htri)

/-! ## (FX) over (KP) and (FC) -/

/-- **(FX) over (KP) and (FC).** `B = max (B_KP + C) (max B_FC C)`, `A₁ = max A₁_KP A₁_FC`.
Lower bound: (KP) at `s₀` and `le_integral_add_of_weakBckwdsDevKernelFar`; upper bound:
`weakBckwdsDevDist_integral_le_add_dist` with `d_T(x, x') ≤ R`; coordinates: (FC). -/
theorem weakBckwdsDevStaticConeFarKernel_of_children
    (hP : WeakBckwdsDevStaticConeFarKernelPersistStatement.{u} E)
    (hY : WeakBckwdsDevStaticConeFarCoordStatement.{u} E) :
    WeakBckwdsDevStaticConeFarKernelStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL C
  obtain ⟨B₁, A₁, hP'⟩ := hP n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨B₂, A₂, hY'⟩ := hY n hdim h2n Y X D ε y U ψ hrows t ht L hL C
  refine ⟨max (B₁ + C) (max B₂ C), max A₁ A₂, fun A hA R x' hx' => ?_⟩
  have hB1 : B₁ + C ≤ max (B₁ + C) (max B₂ C) := le_max_left _ _
  have hB2 : B₂ ≤ max (B₁ + C) (max B₂ C) := (le_max_left _ _).trans (le_max_right _ _)
  have hB3 : C ≤ max (B₁ + C) (max B₂ C) := (le_max_right _ _).trans (le_max_right _ _)
  filter_upwards [hP' A (le_trans (le_max_left _ _) hA) R x' hx',
    hY' A (le_trans (le_max_right _ _) hA) R x' hx',
    L.strictMono.tendsto_atTop.eventually hx',
    L.strictMono.tendsto_atTop.eventually (hrows.window_tendsto.eventually_ge_atTop 131)]
    with k hfar hcoord hx'k hwin s₀ hs₀ z hz
  have hts := ht (L.subsequence k)
  have has : (X (L.subsequence k)).kernelStart ≤ s₀ := by
    linarith [hrows.kernel_start (L.subsequence k), hs₀.1, hwin]
  have hsT : s₀ ≤ (X (L.subsequence k)).time := by linarith [hs₀.2, hts.1]
  have hlo := le_integral_add_of_weakBckwdsDevKernelFar (X (L.subsequence k)) has hsT
    (hfar s₀ hs₀) z
  have hup := weakBckwdsDevDist_integral_le_add_dist (X (L.subsequence k))
    (hrows.regular _) has hsT (X (L.subsequence k)).data.basepoint (x' (L.subsequence k)) z
  exact ⟨by linarith, by linarith [hx'k.1], fun j => (hcoord s₀ hs₀ z hz j).trans hB2⟩

end RicciFlow.Bamler.Structure
