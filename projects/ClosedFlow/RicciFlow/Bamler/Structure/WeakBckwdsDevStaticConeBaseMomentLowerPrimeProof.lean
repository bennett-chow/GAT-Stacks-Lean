/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevStaticConeBaseMomentLowerProof

/-! # (KP-lo′) over a kernel-separation child and a pole-drift child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
lines 7186–7199 (static split cone limit), 7244–7277 (`ν_{x'ᵢ} → μ`, Claim
`Cl_x_pp_no_expansion`, bounds `eq_bounds_limit_mu`, ~l.7258).

Target: (KP-lo′) `WeakBckwdsDevStaticConeBaseMomentLowerStatement'`
(`WeakBckwdsDevStaticConeBaseMomentLowerProof.lean`).

**Truth check.** True as stated (believed; the proof needs Bamler II compactness). The
coordinate bound `|yⱼ(t, q)| ≤ C_y` together with `∫ d_t(q, ·) dν_{x; t} ≥ A₀` puts the
limit point `q∞` at cone radius `≥ √((A₀ - C)² - C_y²)`, so for `A₀ ≥ A₀(n, Y, C_y)` a large
parabolic ball about `q∞` is flat, static and regular. For `n = 2` the coordinate bound is
vacuous (`Fin 0`) and the axis is the vertex, kept away by `A₀`.

* **Row level (proved).** For `kernelStart ≤ s₀ ≤ t ≤ T` and `h` `1`-Lipschitz for `d_{s₀}`,
  Kantorovich–Rubinstein and the `W₁` triangle through `δ_q` give
  `∫ h dν_{q, t; s₀} - ∫ h dν_{x, T; s₀} ≤`
  `∫ d_{s₀}(q, ·) dν_{q, t; s₀} + ∫ d_{s₀}(q, ·) dν_{x, T; s₀}`
  (`integral_sub_le_poleDrift_add_of_lipschitz`).
* **Child (KS)** `WeakBckwdsDevStaticConeBaseKernelSeparationStatement`: the kernel
  `ν_{q, t; s₀}` stays `W₁`-separated (Kantorovich–Rubinstein form) from `ν_{x, T; s₀}` by
  `∫ d_t(q, ·) dν_{x; t} - B`.
* **Child (PD-b)** `WeakBckwdsDevStaticConeBasePoleDriftStatement`: the kernel `ν_{q, t; s₀}`
  stays within `B` (first moment for `g_{s₀}`) of its pole `q`. Same limit argument as J549's
  (PD) `WeakBckwdsDevStaticConeFarPoleDriftStatement`, with the off-axis condition given by
  `(A₀, C_y)` instead of the far kernel `ν_{x'}`.

`weakBckwdsDevStaticConeBaseMomentLower'_of_children` closes (KP-lo′) over (KS) and (PD-b)
with `B = B_KS + B_PD`, `A₀ = max A_KS A_PD`. No proof here uses `LemWeakBckwdsPseudoStatement`,
(SC), (FX), (WC1), (WC2), (PW-*), (K′), (D), (D-K), (K1)/(K1-a), `hstar` or any spine box.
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

/-! ## The children -/

variable (E) in
/-- **Child (KS): kernels based at far, off-axis points stay separated from the base kernel**
(Bamler III, lines 7186–7199, 7244–7277). For a row-maximal cone limit `L` and every `C_y`
there are `B, A₀` such that for every `D'`, eventually along `L`, every slice
`s₀ ∈ [T - 131, t]` and every row point `q` with `A₀ ≤ ∫ d_t(q, ·) dν_{x, T; t} ≤ D'` and
`|yⱼ(t, q)| ≤ C_y` admit a `1`-Lipschitz `h` for `d_{s₀}` with
`∫ d_t(q, ·) dν_{x, T; t} - B ≤ ∫ h dν_{q, t; s₀} - ∫ h dν_{x, T; s₀}`.

*Why true.* By contradiction and a sub-subsequence: the rows `𝔽`-converge on `[-131, -1]` to
the static split cone `(C(S¹_θ) × ℝⁿ⁻²) × ℝ₋`, `θ ∈ [2π e^{-Y}, 2π]` (lines 7186–7199; Bamler
II compactness), `tₖ → t∞`, `s₀ₖ → s∞`, and `qₖ → q∞` (point compactness, `D'`), with
`ν_{qₖ, tₖ} → ν_{q∞, t∞}` and `ν_{xₖ} → ν_{x∞}` in `W₁` at `s∞`; `q∞` has cone radius
`≥ √((A₀ - C)² - C_y²)`. On the static limit `ν_{x∞; s∞} = ∫ H_{t∞ - s∞}(w, ·) dν_{x∞; t∞}(w)`,
`ν_{q∞; s∞} = H_{t∞ - s∞}(q∞, ·)`, and `Δ d_w² ≤ 2n` (`∫ d(w, ·) dH_τ(w, ·) ≤ √(2nτ)`) gives
`d_{W₁}(ν_{q∞; s∞}, ν_{x∞; s∞}) ≥ ∫ d(q∞, ·) dν_{x∞; t∞} - 2 √(262 n)`; `W₁` passes to the
rows, so `B = 2 √(262 n) + 1` contradicts. Given (PD-b), (KS) is equivalent to (KP-lo′) up to
constants (`W₁` triangle both ways); it isolates the kernel–kernel part from the worldline.
*Size:* 250–400 lines over a Bamler II compactness Prop (reuse the slab-limit inputs of
(b-1)/(b-2-a)). *Refute note:* static flat
`ℝⁿ`: `ν_{q, t; s₀} = N(q, 2(t - s₀))`, `ν_{x, T; s₀} = N(x, 2(T - s₀))`, `h = ⟨·, e⟩` with
`e = (q - x)/|q - x|` separates by `|q - x| ≥ ∫ |q - ·| dν_{x; t} - √(4n)`. -/
def WeakBckwdsDevStaticConeBaseKernelSeparationStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ Cy : ℝ, ∃ B A₀ : ℝ, ∀ D' : ℝ, ∀ᶠ k in atTop,
    ∀ s₀ ∈ Icc ((X (L.subsequence k)).time - 131) (t (L.subsequence k)),
    ∀ q : (X (L.subsequence k)).data.M,
      A₀ ≤ (∫ w, weakBckwdsDevDist (X (L.subsequence k)) (t (L.subsequence k)) q w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (X (L.subsequence k)).data.basepoint (t (L.subsequence k)))) →
      (∫ w, weakBckwdsDevDist (X (L.subsequence k)) (t (L.subsequence k)) q w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (X (L.subsequence k)).data.basepoint (t (L.subsequence k)))) ≤ D' →
      (∀ j, |y (L.subsequence k) j (t (L.subsequence k)) q| ≤ Cy) →
      ∃ h : (X (L.subsequence k)).data.M → ℝ,
        (∀ a b, |h a - h b| ≤ weakBckwdsDevDist (X (L.subsequence k)) s₀ a b) ∧
        (∫ w, weakBckwdsDevDist (X (L.subsequence k)) (t (L.subsequence k)) q w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (X (L.subsequence k)).data.basepoint (t (L.subsequence k)))) - B ≤
          (∫ w, h w ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (t (L.subsequence k)) q s₀)) -
          ∫ w, h w ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (X (L.subsequence k)).data.basepoint s₀)

variable (E) in
/-- **Child (PD-b): kernels based at far, off-axis points stay near their poles** (Bamler III,
lines 7186–7199, 7270–7277). For a row-maximal cone limit `L` and every `C_y` there are
`B, A₀` such that for every `D'`, eventually along `L`, every slice `s₀ ∈ [T - 131, t]` and
every row point `q` with `A₀ ≤ ∫ d_t(q, ·) dν_{x, T; t} ≤ D'` and `|yⱼ(t, q)| ≤ C_y` satisfy
`∫ d_{s₀}(q, ·) dν_{q, t; s₀} ≤ B`.

*Why true.* As J549's (PD) `WeakBckwdsDevStaticConeFarPoleDriftStatement`: by contradiction,
`qₖ → q∞` at cone radius `≥ √((A₀ - C)² - C_y²)`, so for `A₀ ≥ A₀(n, Y, C_y)` a parabolic
ball of radius `≫ √131` about `(q∞, t∞)` lies in the flat static regular part, where the rows
converge smoothly (Bamler II Thm 9.31) and `ν_{qₖ, tₖ} → ν_{q∞, t∞}`; on the static cone
`∫ d(q∞, ·) dH_{t∞ - s∞}(q∞, ·) ≤ √(2n · 131)`, and uniform second moments pass the first
moment to the limit, so `B = √(262 n) + 1` contradicts. *Size:* 200–300 lines, shared with
(PD) (one off-axis pole-drift Prop would serve both). *Refute note:* static flat `ℝⁿ`:
`∫ |q - ·| dN(q, 2(t - s₀)) ≤ √(2n (t - s₀)) ≤ √(262 n)`. -/
def WeakBckwdsDevStaticConeBasePoleDriftStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ Cy : ℝ, ∃ B A₀ : ℝ, ∀ D' : ℝ, ∀ᶠ k in atTop,
    ∀ s₀ ∈ Icc ((X (L.subsequence k)).time - 131) (t (L.subsequence k)),
    ∀ q : (X (L.subsequence k)).data.M,
      A₀ ≤ (∫ w, weakBckwdsDevDist (X (L.subsequence k)) (t (L.subsequence k)) q w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (X (L.subsequence k)).data.basepoint (t (L.subsequence k)))) →
      (∫ w, weakBckwdsDevDist (X (L.subsequence k)) (t (L.subsequence k)) q w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (X (L.subsequence k)).data.basepoint (t (L.subsequence k)))) ≤ D' →
      (∀ j, |y (L.subsequence k) j (t (L.subsequence k)) q| ≤ Cy) →
      (∫ w, weakBckwdsDevDist (X (L.subsequence k)) s₀ q w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (t (L.subsequence k)) q s₀)) ≤ B

/-! ## Row level -/

/-- **Row-level step.** For `kernelStart ≤ s₀ ≤ t ≤ T` and `h` `1`-Lipschitz for `d_{s₀}`,
Kantorovich–Rubinstein and the `W₁` triangle through `δ_q`:
`∫ h dν_{q, t; s₀} - ∫ h dν_{x, T; s₀} ≤`
`∫ d_{s₀}(q, ·) dν_{q, t; s₀} + ∫ d_{s₀}(q, ·) dν_{x, T; s₀}`. -/
theorem integral_sub_le_poleDrift_add_of_lipschitz (X : ClosedUnitRicciSource.{u} E)
    {s₀ t : ℝ} (has : X.kernelStart ≤ s₀) (hst : s₀ ≤ t) (htT : t ≤ X.time) (q : X.data.M)
    (h : X.data.M → ℝ) (hlip : ∀ a b, |h a - h b| ≤ weakBckwdsDevDist X s₀ a b) :
    (∫ w, h w ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel t q s₀)) -
        ∫ w, h w ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time
          X.data.basepoint s₀) ≤
      (∫ w, weakBckwdsDevDist X s₀ q w
        ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel t q s₀)) +
      ∫ w, weakBckwdsDevDist X s₀ q w
        ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time X.data.basepoint s₀) := by
  set μq := conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel has hst htT q
    with hμq
  set μx := conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel has
    (hst.trans htT) le_rfl X.data.basepoint with hμx
  have hf : ∀ a b, edist (h a) (h b) ≤ riemannianEDistOf (X.data.S.base.metric s₀) a b := by
    intro a b
    rw [edist_dist, Real.dist_eq,
      ← ENNReal.ofReal_toReal (riemannianEDistOf_ne_top (X.data.S.base.metric s₀) a b)]
    exact ENNReal.ofReal_le_ofReal (hlip a b)
  have hW := (riemannianWassersteinOne_le_iff_lipschitz (X.data.S.base.metric s₀) μq μx
    (riemannianWassersteinOne (X.data.S.base.metric s₀) μq μx)).mp le_rfl h hf
  have hW' := (ENNReal.ofReal_le_iff_le_toReal (riemannianWassersteinOne_ne_top _ _ _)).mp hW
  have htri := riemannianWassersteinOne_toReal_triangle (X.data.S.base.metric s₀) μq
    (Measure.dirac q).toProbabilityMeasure μx
  rw [riemannianWassersteinOne_comm (X.data.S.base.metric s₀) μq
    (Measure.dirac q).toProbabilityMeasure,
    riemannianWassersteinOne_dirac_toReal_eq_integral,
    riemannianWassersteinOne_dirac_toReal_eq_integral] at htri
  exact hW'.trans htri

/-! ## (KP-lo′) over (KS) and (PD-b) -/

/-- **(KP-lo′) over (KS) and (PD-b).** Given `C_y`, take `B₁, A₁` from (KS) and `B₂, A₂` from
(PD-b) at `C_y`; eventually `Dᵢ ≥ 131`, so `kernelStart ≤ T - 131 ≤ s₀`, and the row-level step
with the (KS) witness `h` gives `∫ d_t(q, ·) dν_{x; t} - (B₁ + B₂) ≤ ∫ d_{s₀}(q, ·) dν_{x; s₀}`. -/
theorem weakBckwdsDevStaticConeBaseMomentLower'_of_children
    (hKS : WeakBckwdsDevStaticConeBaseKernelSeparationStatement.{u} E)
    (hPD : WeakBckwdsDevStaticConeBasePoleDriftStatement.{u} E) :
    WeakBckwdsDevStaticConeBaseMomentLowerStatement'.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL Cy
  obtain ⟨B₁, A₁, hKS'⟩ := hKS n hdim h2n Y X D ε y U ψ hrows t ht L hL Cy
  obtain ⟨B₂, A₂, hPD'⟩ := hPD n hdim h2n Y X D ε y U ψ hrows t ht L hL Cy
  refine ⟨B₁ + B₂, max A₁ A₂, fun D' => ?_⟩
  filter_upwards [hKS' D', hPD' D',
    L.strictMono.tendsto_atTop.eventually (hrows.window_tendsto.eventually_ge_atTop 131)]
    with k hk1 hk2 hwin s₀ hs₀ q hA hD hy
  have hts := ht (L.subsequence k)
  have has : (X (L.subsequence k)).kernelStart ≤ s₀ := by
    linarith [hrows.kernel_start (L.subsequence k), hs₀.1]
  obtain ⟨h, hlip, hsep⟩ := hk1 s₀ hs₀ q ((le_max_left _ _).trans hA) hD hy
  have hP := hk2 s₀ hs₀ q ((le_max_right _ _).trans hA) hD hy
  have hrow := integral_sub_le_poleDrift_add_of_lipschitz (X (L.subsequence k)) has hs₀.2
    (by linarith [hts.1]) q h hlip
  linarith

end RicciFlow.Bamler.Structure
