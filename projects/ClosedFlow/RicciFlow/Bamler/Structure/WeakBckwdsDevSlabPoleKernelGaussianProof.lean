/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabWorldlineKernelPersistsProof

/-! # (F2-a) the Gaussian form of the pole kernel on `ℛ`: the split (J603)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Thm_limit_from_almost_cone` with
`k = n - 2`: `eq_qi_def` at `i = ∞` (l.5748), `eq_q_infty_idenitities` (l.5753) and
`∂_𝔱 y∞_j = 0` (l.5830).

**The split.** The data `(W∞, q∞, y∞)` of `WeakBckwdsDevSlabPoleKernelGaussianStatement` are
read through the limit potential `f∞(z) = -log((4πτ)^{n/2} K(o; z))`, `τ = -𝔱(z)`
(`weakBckwdsDevLimitPotential`), and `q∞ := 4τ(f∞ - W∞) - Σⱼ y∞_j²` (`eq_qi_def` at `i = ∞`;
`weakBckwdsDevLimitRadial`). Then:

* **(G-a)** `WeakBckwdsDevSlabPoleKernelPosStatement`: `K(o; z) > 0` on `ℛ_{<0}`, so `f∞` is
  finite there (Bamler II Theorem 9.31: `K(o; ·) = lim Kᵢ(pᵢ; ·)` with `fᵢ` locally bounded).
* **(G-b)** `WeakBckwdsDevSlabPotentialSelfSimilarStatement`: there is `W∞` with
  `τ(f∞ - W∞)` constant along worldlines at negative times (`∂_𝔱 f∞ = (f∞ - W∞)/τ`, the
  self-similarity of the potential; this is `∂_𝔱 q∞ = 0` of `eq_q_infty_idenitities` once
  `∂_𝔱 y∞ = 0`).
* **(G-c)** the glue, proved: take `y∞ := 0` and `q∞ := 4τ(f∞ - W∞)`. The frozen statement asks
  only that `y∞` be static, so `0` is a witness and `q∞ + |y∞|² = 4τ(f∞ - W∞)` carries all the
  content; with `K > 0`, `(4πτ)^{-n/2} e^{-(W∞ + (q∞ + |y∞|²)/(4τ))} = (4πτ)^{-n/2} e^{-f∞} = K`
  (`weakBckwdsDev_gaussian_identity`).

(G-a) follows from (F2-a) (`weakBckwdsDevSlabPoleKernelPos_of_gaussian`, proved). (G-b) does
too on paper: at negative times the formula of (F2-a) gives `4τ(f∞ - W∞) = q∞ + |y∞|²`, static,
and survival times are open at negative times. So the split posits nothing beyond (F2-a).
(B-3) of (B) (J594, by name) is the row-band form of the same identities; it is not committed,
so no feed is stated.

No `hstar`, `NashRowOriginalRadius*`, `hessTensorAt`, `Lem_tdrrm` (g) constant, SC, SC-a, FX,
WC1, WC2, PW-*, K′, D, D-K, K1, K1-a, `LemWeakBckwdsPseudo`, `CurvBall` lemma,
`Box216BridgeTransport`, `hDevWA`, spine box, single-circle link, time-shift invariance or
structure theory at `Δ ≥ 3` is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The limit potential and the limit radial function -/

/-- **The limit potential** `f∞(z) = -log((4πτ)^{n/2} K(o; z))`, `τ = -𝔱(z)`, of the kernel
based at `o`, at a regular point `z`. -/
def weakBckwdsDevLimitPotential {Rl : MetricFlowPair.{u} (Iic (0 : ℝ))} (n : ℕ)
    (o : Rl.flow.SpaceTime) (z : Rl.flow.regularPart) : ℝ :=
  -Real.log ((4 * Real.pi * -((z : Rl.flow.SpaceTime).time : ℝ)) ^ ((n : ℝ) / 2) *
    Rl.flow.regularPartHeatKernel o z)

/-- **The limit radial function** `q∞ = 4τ(f∞ - W∞) - Σⱼ y∞_j²` (`eq_qi_def` at `i = ∞`,
l.5748), `τ = -𝔱(z)`. -/
def weakBckwdsDevLimitRadial {Rl : MetricFlowPair.{u} (Iic (0 : ℝ))} {k : ℕ} (n : ℕ)
    (o : Rl.flow.SpaceTime) (W : ℝ) (yv : Fin k → Rl.flow.regularPart → ℝ)
    (z : Rl.flow.regularPart) : ℝ :=
  4 * -((z : Rl.flow.SpaceTime).time : ℝ) * (weakBckwdsDevLimitPotential n o z - W) -
    ∑ j, yv j z ^ 2

/-! ## The children -/

variable (E) in
/-- **(G-a) The pole kernel is positive on `ℛ_{<0}`** (Bamler III, l.5748 at `i = ∞`; Bamler II
Theorem 9.31). In the setting of `WeakBckwdsDevSlabPoleKernelGaussianStatement`, for `o` at time
`0`, `K(o; z) > 0` at every `z ∈ ℛ` with `𝔱(z) < 0`.

*Why true.* On `ℛ` the row kernels `Kᵢ(pᵢ, Tᵢ; ·) = (4πτ)^{-n/2} e^{-fᵢ}` converge smoothly to
`K(o; ·)` (Bamler II Theorem 9.31; the slice at `0` is the limit of the poles), and `fᵢ` is
locally bounded above near `z` uniformly in `i` (almost self-similarity
`τ|∇fᵢ|² ≤ fᵢ - Wᵢ + o(1)` with the entropy floor `Wᵢ ≥ -Y`, so `√(fᵢ - Wᵢ)` is locally
Lipschitz with bounded value at the approximants of a fixed regular point). Hence
`K(o; z) = (4πτ)^{-n/2} e^{-f∞(z)} > 0`. It follows from (F2-a)
(`weakBckwdsDevSlabPoleKernelPos_of_gaussian`). In the model `ℝⁿ × ℝ₋` it is the positivity of
the Gaussian. Size: 120–200. -/
def WeakBckwdsDevSlabPoleKernelPosStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ (_hI : Rl.times.OrdConnected) (_hIn : Rl.times.Nontrivial)
    (_hcompat : ∀ φ χ : Rl.flow.RegularChart,
      φ.toRegularPartChart.Compatible χ.toRegularPartChart)
    (o : Rl.flow.SpaceTime), (o.time : ℝ) = 0 →
  ∀ z : Rl.flow.regularPart, ((z : Rl.flow.SpaceTime).time : ℝ) < 0 →
    0 < Rl.flow.regularPartHeatKernel o z

variable (E) in
/-- **(G-b) The potential is self-similar along worldlines** (Bamler III,
`eq_q_infty_idenitities`, l.5753, with l.5748 at `i = ∞` and l.5830, `k = n - 2`). In the
setting of `WeakBckwdsDevSlabPoleKernelGaussianStatement`, for `o` at time `0` there is
`W∞ ∈ ℝ` such that, with `f∞ = -log((4πτ)^{n/2} K(o; ·))` (`weakBckwdsDevLimitPotential`) and
`τ = -𝔱`, the function `τ(f∞ - W∞)` has time derivative `0` along every worldline at every
negative survival time.

*Why true.* `W∞ = lim Wᵢ` (Nash entropies `Wᵢ = 𝒩_{pᵢ,Tᵢ}(1) ∈ [-Y, 0]`, along a subsequence)
and `f∞ = lim fᵢ` on `ℛ` (Bamler II Theorem 9.31). The rows are `εᵢ`-static and
`εᵢ`-selfsimilar, so on `ℛ`: `Ric = 0`, `τ∇²f∞ = g/2`, `τ(2Δf∞ - |∇f∞|²) + f∞ - n = W∞`, hence
`Δf∞ = n/(2τ)`, `τ|∇f∞|² = f∞ - W∞`, and the conjugate heat equation
`∂_𝔱 f∞ = -Δf∞ + |∇f∞|² + n/(2τ) = |∇f∞|²`. So
`∂_𝔱(τ(f∞ - W∞)) = -(f∞ - W∞) + τ|∇f∞|² = 0`, pointwise on `ℛ` (no completeness, no splitting
of `ℛ`, no `y∞`). Survival times are open at negative times (flow box), so `HasDerivAt` is
two-sided. In the model `ℝⁿ × ℝ₋`: `W∞ = 0`, `τf∞ = |x|²/4`. It follows from (F2-a) on paper
(`4τ(f∞ - W∞) = q∞ + |y∞|²`). Size: 200–300, over the proved `limitRowSmoothConvergenceAlong'`
(split: `W∞ = lim Wᵢ`; `τ|∇f∞|² = f∞ - W∞` on `ℛ`; `∂_𝔱 f∞ = |∇f∞|²` on `ℛ`; the worldline
derivative). -/
def WeakBckwdsDevSlabPotentialSelfSimilarStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ (hI : Rl.times.OrdConnected) (hIn : Rl.times.Nontrivial)
    (hcompat : ∀ φ χ : Rl.flow.RegularChart,
      φ.toRegularPartChart.Compatible χ.toRegularPartChart)
    (o : Rl.flow.SpaceTime), (o.time : ℝ) = 0 →
  ∃ W : ℝ, ∀ z : Rl.flow.regularPart,
    ∀ s ∈ (Rl.flow.regularPartSpacetime hI hIn hcompat).survivalTimes z, s < 0 →
      HasDerivAt (fun σ =>
        -((((Rl.flow.regularPartSpacetime hI hIn hcompat).survivalPoint z σ :
            Rl.flow.regularPart) : Rl.flow.SpaceTime).time : ℝ) *
          (weakBckwdsDevLimitPotential n o
            ((Rl.flow.regularPartSpacetime hI hIn hcompat).survivalPoint z σ) - W)) 0 s

/-! ## (G-c): the glue -/

/-- **The Gaussian identity.** For `τ > 0` and `K > 0`, with `f = -log((4πτ)^{n/2} K)` and
`q = 4τ(f - W) - S`: `K = (4πτ)^{-n/2} e^{-(W + (q + S)/(4τ))}`. -/
theorem weakBckwdsDev_gaussian_identity {a K W S : ℝ} (n : ℕ) (ha : 0 < a) (hK : 0 < K) :
    K = (4 * Real.pi * a) ^ (-(n : ℝ) / 2) * Real.exp (-(W +
      (4 * a * (-Real.log ((4 * Real.pi * a) ^ ((n : ℝ) / 2) * K) - W) - S + S) /
        (4 * a))) := by
  have hb : 0 < 4 * Real.pi * a := by positivity
  have hbn : 0 < (4 * Real.pi * a) ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos hb _
  have hsimp : -(W + (4 * a * (-Real.log ((4 * Real.pi * a) ^ ((n : ℝ) / 2) * K) - W) - S + S) /
      (4 * a)) = Real.log ((4 * Real.pi * a) ^ ((n : ℝ) / 2) * K) := by
    field_simp
    ring
  rw [hsimp, Real.exp_log (mul_pos hbn hK), neg_div, Real.rpow_neg hb.le, ← mul_assoc,
    inv_mul_cancel₀ hbn.ne', one_mul]

/-- **(F2-a) over (G-a) and (G-b).** Take `W∞` from (G-b), `y∞ := 0` and
`q∞ := 4τ(f∞ - W∞)`. Then `q∞` is static by (G-b), `y∞` trivially, and the formula is
`weakBckwdsDev_gaussian_identity` with `K > 0` from (G-a). -/
theorem weakBckwdsDevSlabPoleKernelGaussian_of_children
    (hpos : WeakBckwdsDevSlabPoleKernelPosStatement.{u} E)
    (hst : WeakBckwdsDevSlabPotentialSelfSimilarStatement.{u} E) :
    WeakBckwdsDevSlabPoleKernelGaussianStatement.{u} E := by
  intro _ n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim hI hIn hcompat o ho
  obtain ⟨W, hder⟩ :=
    hst n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim hI hIn hcompat o ho
  let yv : Fin (n - 2) → Rl.flow.regularPart → ℝ := fun _ _ => 0
  refine ⟨W, weakBckwdsDevLimitRadial n o W yv, yv, fun z hz => ?_, fun z s hs hs0 => ?_⟩
  · exact weakBckwdsDev_gaussian_identity n (by linarith)
      (hpos n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim hI hIn hcompat o ho z hz)
  · refine ⟨?_, fun j => hasDerivAt_const s 0⟩
    have h4 := (hder z s hs hs0).const_mul 4
    rw [mul_zero] at h4
    convert h4 using 1
    funext σ
    simp only [weakBckwdsDevLimitRadial, yv]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
      sub_zero]
    ring

/-! ## Faithfulness: (G-a) follows from (F2-a) -/

/-- **(G-a) from (F2-a).** The Gaussian form is positive. -/
theorem weakBckwdsDevSlabPoleKernelPos_of_gaussian
    (hG : WeakBckwdsDevSlabPoleKernelGaussianStatement.{u} E) :
    WeakBckwdsDevSlabPoleKernelPosStatement.{u} E := by
  intro _ n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim hI hIn hcompat o ho z hz
  obtain ⟨W, q, yv, hform, -⟩ :=
    hG n hn h2 Y X D ε y U ψ h t ht L hL ξ hξ hD κ₀ Rl Cr hlim hI hIn hcompat o ho
  rw [hform z hz]
  have hτ : 0 < 4 * Real.pi * -((z : Rl.flow.SpaceTime).time : ℝ) := by
    have := Real.pi_pos
    have : 0 < -((z : Rl.flow.SpaceTime).time : ℝ) := by linarith
    positivity
  exact mul_pos (Real.rpow_pos_of_pos hτ _) (Real.exp_pos _)

end RicciFlow.Bamler.Structure
