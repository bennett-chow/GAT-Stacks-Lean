/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevNoExpansionFarCoordSplit
import RicciFlow.Bamler.Structure.WeakBckwdsDevStaticConeFarPoleSecondMomentProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevNoExpansionChildren

/-! # hFarCoord over a non-guarded route (job J560)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Claim `Cl_x_pp_no_expansion`,
lines 7240–7288. The frozen target is `WeakBckwdsDevNoExpansionFarCoordBoundStatement`
(`WeakBckwdsDevNoExpansionFarRowProof.lean:110`): `Σₐ yᵢₐ(x'ᵢ, tᵢ)² ≤ C₃` eventually along
`L`'s indices, `C₃` independent of `A` and `R`.

**Truth check.** True as stated. Along any subsequence the source (lines 7258–7288) gives a
further one on which `|Rm| ≤ ε'ᵢ → 0` on `P(x'ᵢ, Tᵢ; 10)` and `(x'ᵢ, t*)` lies within `A'/2` of
a point `z'ᵢ` with `|y(z'ᵢ)|² ≤ C`, `A'` universal; so `|y(x'ᵢ, tᵢ)| ≤ √C + A' + o(1)` and the
sub-subsequence argument gives the eventual bound. Static flat rows: `yₐ(x'ᵢ, tᵢ) = 0`.

**Guard check.** The only existing closer concluding the target is
`weakBckwdsDevNoExpansionFarCoordBound_of_children` (J428, `…FarCoordSplit.lean:204`) over
(conc) `WeakBckwdsDevNoExpansionFarKernelConcentrationStatement`, (mom) and (lip). Its own
proof uses no guarded lemma, but every existing proof of (conc) does: (conc) ⇔ (K1)
(`weakBckwdsDevNoExpansionFarKernelConcentration_iff_massBall`, J439), and the hDevWA closers
build it from `weakBckwdsDevFarKernelMassBall_of_children`
(`weakBckwdsDevFarKernelFlatBall_of_staticCone sc fx`), i.e. K1 ⇐ K1-a ⇐ SC + FX (guarded).
Here (conc) is instead derived from a worldline curvature child (WC-x′) and a generic one-row
kernel location child (KL), neither of which mentions K1, SC, FX, PW-*, D(-K), WC1/2, K′ or
`LemWeakBckwdsPseudo`. (mom) comes from the proved pole Poincaré (SM-1) and J558's (Q-E)
through the proved `weakBckwdsDevFarCoordPoleGradEnergy_of_age`.

**Route.** (i)+(ii) second moment `∫ yₐ² dν' ≤ 5`: (SM-1) ✓ + (Q-E). (iii) local Lipschitz
bound: the existing child (lip). (iv) Chebyshev: proved (J428). Concentration
`∫ d_{tᵢ}(x'ᵢ, ·) dν' ≤ C₁`: (WC-x′) `|Rm| ≤ K` on `B_{Tᵢ}(x'ᵢ, 1) × [tᵢ, Tᵢ]`, `K` before `A`,
then (KL), Bamler I's worldline kernel location (`kernel_worldline_wasserstein_le_on`).
`weakBckwdsDevFarWorldlineCurv_of_curv` shows (WC-x′) follows from child (a)
`WeakBckwdsDevNoExpansionCurvStatement` (at `η = 1`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The new children -/

variable (E) in
/-- **(WC-x′) Bounded curvature along the far worldlines over the slab `[tᵢ, Tᵢ]`** (Bamler III,
Claim `Cl_x_pp_no_expansion`, lines 7258–7288, the conclusion `|Rm| ≤ ε'ᵢ` on
`P(x'ᵢ, 0; 10)` in a weak form). For a row-maximal cone limit `L` there are `A₀` and `K` such
that for `A ≥ A₀`, `R` and far points `x'ᵢ` as in child (1) of the development, eventually along
`L`'s indices `|Rm| ≤ K` on `B_{Tᵢ}(x'ᵢ, 1) × [tᵢ, Tᵢ]`. `K` does not depend on `A` or `R`.

*Why true.* It is implied by child (a) (`WeakBckwdsDevNoExpansionCurvStatement`, `η = 1`, `K = 1`;
`weakBckwdsDevFarWorldlineCurv_of_curv`). Non-guarded route (the source's, copied, not through
K1-a/SC/FX): `ν_{x'ᵢ,Tᵢ}` subconverges to `μ` with `Var(μ_{t*}) ≤ 2Hₙ`,
`d_{W₁}(ν_{x∞; t*}, μ_{t*}) ≥ A` and `∫ y∞² dμ ≤ 4` (the second moment above); so a point
`z'∞` at distance `≳ A` from the cone axis with `|y∞(z'∞)|² ≤ C` exists, `B(z'∞, A')` is
Euclidean for `A ≥ A(A')`; Perelman's pseudolocality from `t*` bounds `|Rm|` on
`P(z'ᵢ, t*; A'/2, |t*|)`, which contains `B_{Tᵢ}(x'ᵢ, 1) × [tᵢ, Tᵢ]` by Bamler I's
`P*`-containment (proved here as `weakBckwdsDevFarPStarContainment`, hypothesis-free).

*Refute note.* Static flat rows: `Rm = 0`. Without the far hypothesis it fails (a far-from-flat
point of the rows at `Tᵢ`). Only the slab `[tᵢ, Tᵢ]` (length `≤ 2`) and radius `1` are claimed.
*Size.* 300–450 lines (flat limit ball, pseudolocality wrapper on rows, `P*`-containment). -/
def WeakBckwdsDevFarWorldlineCurvStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∃ A₀ K : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) (t i) A (x' i) ∧ ∀ j, y i j (X i).time (x' i) = 0) →
    ∀ᶠ i in atTop, ∀ σ ∈ Icc (t (L.subsequence i)) (X (L.subsequence i)).time,
      ∀ z : (X (L.subsequence i)).data.M,
        weakBckwdsDevDist (X (L.subsequence i)) (X (L.subsequence i)).time
          (x' (L.subsequence i)) z < 1 →
        Real.sqrt (normSq0S ((X (L.subsequence i)).data.S.base.metric σ) z 4
          ((X (L.subsequence i)).data.S.base.rm04 σ z)) ≤ K

variable (E) in
/-- **(KL) Kernel location under a worldline curvature bound, on one row** (Bamler I,
arXiv:2008.07093v3, `Prop_Var_location_Ric_bound`; the `W₁` form of Bamler II Lemma 9.19(a)).
For every `K` there is `C₁` such that on every row `X`, at every slice `s ≥ kernelStart` with
`T - s ∈ [1, 2]` and every `p` with `|Rm| ≤ K` on `B_T(p, 1) × [s, T]`:
`∫ h dν_{p,T; s} ≤ h(p) + C₁` for every `h` that is `1`-Lipschitz for `d_s`.

*Why true (route).* Kantorovich–Rubinstein: the left side minus `h(p)` is at most
`d_{W₁}^{g_s}(ν_{p,T; s}, δ_p)`. `kernel_worldline_wasserstein_le_on` (`IntervalKernelLocation`)
with `t₀ = T`, `r = √(T - s) ∈ [1, √2]`, `α = 1/2` (so `α r < 1`) and the Ricci cap
`|Ric| ≤ n² K ≤ 2n² max K 0 / r²` bounds it by
`localKernelLocationConstant n (1/2) (2n² max K 0) · √2`.
This is the computation of the proved `limitRowKernelW1OfCurvBound`
(`WeakBckwdsDevNoExpansionCurvPastWideKernelW1Proof.lean:178`) with the pole at `p` instead of
the base point, on a `ClosedUnitRicciSource` instead of a `LimitRow`.

*Refute note.* Static flat `ℝⁿ`: `∫ |p - w| dν ≤ √(2n(T - s)) ≤ 2√n`. `C₁` depends on `n` and `K`
only. *Size.* 80–120 lines (port of `limitRowKernelW1OfCurvBound`). -/
def WeakBckwdsDevRowWorldlineKernelLocationStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ K : ℝ, ∃ C₁ : ℝ,
    ∀ (X : ClosedUnitRicciSource.{u} E) (s : ℝ) (p : X.data.M),
    X.kernelStart ≤ s → X.time - s ∈ Icc (1 : ℝ) 2 →
    (∀ σ ∈ Icc s X.time, ∀ z : X.data.M, weakBckwdsDevDist X X.time p z < 1 →
      Real.sqrt (normSq0S (X.data.S.base.metric σ) z 4 (X.data.S.base.rm04 σ z)) ≤ K) →
    ∀ h : X.data.M → ℝ, (∀ a b, |h a - h b| ≤ weakBckwdsDevDist X s a b) →
      ∫ z, h z ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time p s) ≤ h p + C₁

/-! ## Bridges -/

/-- **(WC-x′) from child (a).** Child (a) at `η = 1` gives `|Rm| ≤ 1` on
`B_{Tᵢ}(x'ᵢ, 10) × [Tᵢ - 100, Tᵢ]`, which contains `B_{Tᵢ}(x'ᵢ, 1) × [tᵢ, Tᵢ]`. -/
theorem weakBckwdsDevFarWorldlineCurv_of_curv
    (hcurv : WeakBckwdsDevNoExpansionCurvStatement.{u} E) :
    WeakBckwdsDevFarWorldlineCurvStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨A₀, hA₀⟩ := hcurv n hdim h2n Y X D ε y U ψ hrows t ht L hL
  refine ⟨A₀, 1, fun A hA R x' hx' => ?_⟩
  filter_upwards [hA₀ A hA R x' hx' 1 one_pos] with i hi σ hσ z hz
  have h1 := (ht (L.subsequence i)).2
  exact hi σ ⟨by linarith [hσ.1], hσ.2⟩ z (hz.trans (by norm_num))

/-- **The concentration child from (WC-x′) and (KL).** `C₁` is (KL)'s constant at (WC-x′)'s `K`,
so it is fixed before `A` and `R`. -/
theorem weakBckwdsDevNoExpansionFarKernelConcentration_of_worldlineCurv
    (hcurv : WeakBckwdsDevFarWorldlineCurvStatement.{u} E)
    (hloc : WeakBckwdsDevRowWorldlineKernelLocationStatement.{u} E) :
    WeakBckwdsDevNoExpansionFarKernelConcentrationStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨A₀, K, hK⟩ := hcurv n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨C₁, hC₁⟩ := hloc K
  refine ⟨A₀, C₁, fun A hA R x' hx' => ?_⟩
  have hσ : Tendsto L.subsequence atTop atTop := L.strictMono.tendsto_atTop
  filter_upwards [hK A hA R x' hx',
    hσ.eventually (hrows.window_tendsto.eventually_ge_atTop 2)] with i hi hDi
  have h1 := (ht (L.subsequence i)).1
  have h2 := (ht (L.subsequence i)).2
  have h3 := hrows.kernel_start (L.subsequence i)
  exact hC₁ (X (L.subsequence i)) (t (L.subsequence i)) (x' (L.subsequence i))
    (by linarith) (ht (L.subsequence i)) hi

/-! ## The closure -/

/-- **`WeakBckwdsDevNoExpansionFarCoordBoundStatement` over a non-guarded route.** The
concentration from (WC-x′) + (KL), the second moment from the proved (SM-1) and (Q-E), and the
local Lipschitz child; assembled by J428's Chebyshev closer. -/
theorem weakBckwdsDevNoExpansionFarCoordBound_of_worldlineCurv
    (hcurv : WeakBckwdsDevFarWorldlineCurvStatement.{u} E)
    (hloc : WeakBckwdsDevRowWorldlineKernelLocationStatement.{u} E)
    (hQE : WeakBckwdsDevFarPoleGradEnergyAgeStatement.{u} E)
    (hlip : WeakBckwdsDevNoExpansionFarCoordLocalLipStatement.{u} E) :
    WeakBckwdsDevNoExpansionFarCoordBoundStatement.{u} E :=
  weakBckwdsDevNoExpansionFarCoordBound_of_children
    (weakBckwdsDevNoExpansionFarKernelConcentration_of_worldlineCurv hcurv hloc)
    (weakBckwdsDevNoExpansionFarCoordSecondMoment_of_children weakBckwdsDevFarCoordPolePoincare
      (weakBckwdsDevFarCoordPoleGradEnergy_of_age hQE))
    hlip

end RicciFlow.Bamler.Structure
