/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevStaticConeBaseMomentLowerPrimeProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevForwardSlabChildren

/-! # (KS) over a slab-limit child (job J593)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
lines 7186–7199 and 7244–7277.

Target: (KS) `WeakBckwdsDevStaticConeBaseKernelSeparationStatement`
(`WeakBckwdsDevStaticConeBaseMomentLowerPrimeProof.lean`), the kernel-separation child of
(KP-lo′).

**Truth check.** (KS) is a row-level statement: no limit object, cone or slice metric occurs
in it. It is true (believed): it is a consequence of the final structure of the tangent flow,
and in the static flat model `ℝⁿ` a linear `h` separates `N(q, 2(t - s₀))` from
`N(x, 2(T - s₀))` by `|q - x| ≥ ∫ |q - ·| dν_{x; t} - √(4n)`.

**Circularity check.** The statement is clean. Its docstring proof is *slice level*: it reads
the limit slice as one cone `C(S¹_θ) × ℝⁿ⁻²` with `d = ` cone distance, uses `Δ d_w² ≤ 2n` and
`∫ d(w, ·) dH_τ(w, ·) ≤ √(2nτ)` at every `w` of the slice, including near the axis, where
`ν_{x∞; t∞}` puts its mass. J571/J576 showed that this reading is not available at this point
(only the `ℛ`-level cone of Thm 15.80 per link component; no `d_s|ℛ = d_g`). So that route is
not used. Since the statement itself is row level, no primed sibling of (KS) is needed; the
`ℛ`-level content goes into the slab-limit child below.

**Split.**
* **Limit level, child (KS-L)** `WeakBckwdsDevStaticConeBaseKernelSeparationSlabStatement`:
  the same separation, eventually along every `𝔽`-limit `(κ₀, Rl, Cr)` of the slab rows
  (`IsLimitRowSlabLimit`), so that the `ℛ`-level structure of `Rl` is in scope.
* **Compactness (proved Bamler II input).** `limitRowSubseqSlabLimit` gives such a limit
  along a further subsequence of every subsequence.
* **Glue (proved).** `weakBckwdsDevStaticConeBaseKernelSeparation_of_slab`: index shift to
  windows `D > 1`, compactness, (KS-L), and the sub-subsequence principle
  `eventually_of_forall_strictMono_subseq`. With J559's glue,
  `weakBckwdsDevStaticConeBaseMomentLower'_of_slabSeparation` gives (KP-lo′) over (KS-L) and
  (PD-b).

No proof here uses `LemWeakBckwdsPseudoStatement`, (SC), (SC-a), (FX), (WC1), (WC2), (PW-*),
(K′), (D), (D-K), (K1)/(K1-a), CurvBall lemmas, `hstar`, `NashRowOriginalRadius*`, `hDevWA`,
hLim-Gen, CSR, Prop 17.1, Thm 2.5 or any spine box.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open RicciFlow.Geometry.ModelChange RicciFlow.Bamler.Transport
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- **The (KS) separation property of one row at one slice `t`**, with constants
`C_y, B, A₀, D'`: every `s₀ ∈ [T - 131, t]` and every point `q` with
`A₀ ≤ ∫ d_t(q, ·) dν_{x, T; t} ≤ D'` and `|yⱼ(t, q)| ≤ C_y` admit a `1`-Lipschitz `h` for
`d_{s₀}` with `∫ d_t(q, ·) dν_{x, T; t} - B ≤ ∫ h dν_{q, t; s₀} - ∫ h dν_{x, T; s₀}`. This is
the body of `WeakBckwdsDevStaticConeBaseKernelSeparationStatement` at one index. -/
def WeakBckwdsDevKernelSeparationAt (X : ClosedUnitRicciSource.{u} E) {m : ℕ}
    (y : Fin m → ℝ → X.data.M → ℝ) (t Cy B A₀ D' : ℝ) : Prop :=
  ∀ s₀ ∈ Icc (X.time - 131) t, ∀ q : X.data.M,
    A₀ ≤ (∫ w, weakBckwdsDevDist X t q w
        ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time X.data.basepoint t)) →
    (∫ w, weakBckwdsDevDist X t q w
        ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time X.data.basepoint t)) ≤
      D' →
    (∀ j, |y j t q| ≤ Cy) →
    ∃ h : X.data.M → ℝ,
      (∀ a b, |h a - h b| ≤ weakBckwdsDevDist X s₀ a b) ∧
      (∫ w, weakBckwdsDevDist X t q w
        ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time X.data.basepoint t)) -
          B ≤
        (∫ w, h w ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel t q s₀)) -
          ∫ w, h w ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time
            X.data.basepoint s₀)

variable (E) in
/-- **Child (KS-L): kernel separation along every slab limit** (Bamler III,
`Lem_weak_bckwds_pseudo`, lines 7186–7199, 7244–7277). For a row-maximal cone limit `L` and
every `C_y` there are `B, A₀` such that for every `D'`, every subsequence `ξ` with windows
`D > 1` and every `𝔽`-limit `(κ₀, Rl, Cr)` of the slab rows along `L.subsequence ∘ ξ`, the
(KS) separation `WeakBckwdsDevKernelSeparationAt` holds eventually along `κ₀`.

*Why true.* It follows from (KS) itself (eventual statements pass to subsequences), and (KS)
is true. The non-circular route works at the `ℛ` level of `Rl`. Argue by contradiction with
bad `(s₀ₖ, qₖ)`; capture the `qₖ` at the slice `tₖ` and the slices `s₀ₖ` (existing Bamler II
input (B3-c) `WeakBckwdsDevSlabFarPointCaptureStatement`, with `s₀ := t`), so `qₖ → q∞` and
`s₀ₖ - Tₖ → s∞ ∈ [-131, -1]`. By (b-1′) `WeakBckwdsDevSlabFarLimitRegularBallStatement'` at
`C = C_y`, `q∞` sits in a developed flat sector chart of `ℛ` with offset `r ≥ Λ`. Use a test
function `h` at the row slice `s₀ₖ` that is `1`-Lipschitz for `d_{s₀ₖ}` (the distance to an
`H_n`-centre of `ν_{x, T; s₀ₖ}`, whose `ν_x`-integral is `≤ √(133 H_n)` by the variance bound).
Then (KS) reduces to a lower bound `∫ d_{s₀ₖ}(z_x, ·) dν_{qₖ, tₖ; s₀ₖ} ≥ r(q∞) - C(n, L)`.
In the limit, `ν_{q∞; s∞}` lives on the static worldline sector of `q∞` (pole drift, as in
(PD-b)/(OA-G′)), and the `ℛ`-level mass identity `ν_{x∞; s}(𝒮_s) = 0` for every `s`, together
with the Gaussian cone measure (`cone_measure`, per link component), gives the bound.
The only lower bounds on `d_s` used come from `1`-Lipschitz functions; none uses
`d_s|ℛ = d_g`. The crux is a `1`-Lipschitz (for `d_{s∞}`) radial function on `𝒳_{s∞}` whose
heat flow stays near the cone radius. *Size:* 250–400; split next into (KS-L1) capture plus
`W₁` passage within `Cr` (Bamler II, as (B3-c)) and (KS-L2) the `ℛ`-level limit bound.

*Refute note.* Flat tori of growing size: `Rl` is the static `ℝⁿ`, `h` linear, `B = √(4n)`. -/
def WeakBckwdsDevStaticConeBaseKernelSeparationSlabStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ Cy : ℝ, ∃ B A₀ : ℝ, ∀ D' : ℝ,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
    ∀ᶠ k in atTop, WeakBckwdsDevKernelSeparationAt (X (L.subsequence (ξ (κ₀ k))))
      (y (L.subsequence (ξ (κ₀ k)))) (t (L.subsequence (ξ (κ₀ k)))) Cy B A₀ D'

/-- **(KS) over (KS-L).** Fix `C_y` and take `B, A₀` from (KS-L). For `D'` and a subsequence
`κ`, shift the index so that the windows exceed `1`, take a slab limit along a further
subsequence (`limitRowSubseqSlabLimit`), and apply (KS-L); the sub-subsequence principle
gives the eventual statement. -/
theorem weakBckwdsDevStaticConeBaseKernelSeparation_of_slab
    (hKL : WeakBckwdsDevStaticConeBaseKernelSeparationSlabStatement.{u} E) :
    WeakBckwdsDevStaticConeBaseKernelSeparationStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL Cy
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨B, A₀, hBA⟩ := hKL n hdim h2n Y X D ε y U ψ hrows t ht L hL Cy
  refine ⟨B, A₀, fun D' => ?_⟩
  refine eventually_of_forall_strictMono_subseq
    (P := fun j => WeakBckwdsDevKernelSeparationAt (X (L.subsequence j)) (y (L.subsequence j))
      (t (L.subsequence j)) Cy B A₀ D') (fun κ hκ => ?_)
  have hσ : Tendsto (fun j => L.subsequence (κ j)) atTop atTop :=
    (L.strictMono.comp hκ).tendsto_atTop
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1
    ((hrows.window_tendsto.comp hσ).eventually_gt_atTop 1)
  have hξ : StrictMono (fun j => κ (j + M)) := fun a b hab => hκ (by omega)
  have hD : ∀ j, 1 < D (L.subsequence ((fun j => κ (j + M)) j)) :=
    fun j => hM (j + M) (by omega)
  have htol := (hrows.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow_tolerance_tendsto hD
  obtain ⟨κ₀, hκ₀, Rl, Cr, hlim⟩ := limitRowSubseqSlabLimit Y
    (weakBckwdsDevSlabRows hrows L hξ hD) htol id strictMono_id
  refine ⟨fun k => κ₀ k + M, fun a b hab => by
    have := hκ₀ hab
    simp only
    omega, ?_⟩
  exact hBA D' (fun j => κ (j + M)) hξ hD (id ∘ κ₀) Rl Cr hlim

/-- **(KP-lo′) over (KS-L) and (PD-b)**, by J559's
`weakBckwdsDevStaticConeBaseMomentLower'_of_children`. -/
theorem weakBckwdsDevStaticConeBaseMomentLower'_of_slabSeparation
    (hKL : WeakBckwdsDevStaticConeBaseKernelSeparationSlabStatement.{u} E)
    (hPD : WeakBckwdsDevStaticConeBasePoleDriftStatement.{u} E) :
    WeakBckwdsDevStaticConeBaseMomentLowerStatement'.{u} E :=
  weakBckwdsDevStaticConeBaseMomentLower'_of_children
    (weakBckwdsDevStaticConeBaseKernelSeparation_of_slab hKL) hPD

end RicciFlow.Bamler.Structure
