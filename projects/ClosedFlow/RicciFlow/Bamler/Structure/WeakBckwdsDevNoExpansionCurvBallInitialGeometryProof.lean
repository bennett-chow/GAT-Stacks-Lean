/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevNoExpansionCurvBallPseudo
import RicciFlow.Bamler.Structure.RicciFlowPointwiseMetricDriftProof

/-! # Child (a2-IG) of `Cl_x_pp_no_expansion`: split into a slice chart and a wide past bound

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Claim `Cl_x_pp_no_expansion`,
lines 7258–7288.

The frozen target is `WeakBckwdsDevNoExpansionCurvBallInitialGeometryStatement`
(`WeakBckwdsDevNoExpansionCurvBallPseudo.lean`). It is closed here, by the pattern of
`weakBckwdsDevFinalWindowInitialGeometry_of_sliceChart_drift`, over two new children and two
proved generic lemmas:

* **(IG-SC)** `WeakBckwdsDevNoExpansionCurvBallSliceChartStatement`: `η`-controlled charts of
  `B(0, 3r)` at the convergence slice `tᵢ`, centred at the points `q` of the target, with image
  in the time-`Tᵢ` ball `B(x'ᵢ, 20)`.
* **(IG-PW)** `WeakBckwdsDevNoExpansionCurvPastWideStatement`: `WeakBckwdsDevNoExpansionCurvPast`
  with the radius `10` replaced by any radius `ϱ` (`A₀` after `ϱ`). Only `ϱ = 20` is used.
* proved: `ricciFlowPointwiseMetricDrift` (small `|Rm|` on a slab of length `≤ 2` keeps `g`
  pointwise `(1 ± λ)`-close and `R ≥ -λ`) and `initialGeometryOfControlledChart` (a controlled
  chart with scalar `≥ -1/r²` gives `InitialGeometry r δ`).

`weakBckwdsDevNoExpansionCurvBallInitialGeometry_of_children` is the closure. The slab
`[tᵢ, Tᵢ + t₂]` has length `≤ 2` (`Tᵢ - tᵢ ∈ [1, 2]`, `t₂ ∈ (-1, 0)`) and lies in
`[Tᵢ - 100, Tᵢ - (-t₂)]`, so (IG-PW) at `σ = -t₂` feeds the drift at each image point.

**Reuse for CurvPast's (a1-R).** (IG-PW) at `ϱ = 20` is the bound "`|Rm| → 0` on
`B_{Tᵢ}(x'ᵢ, 20) × [Tᵢ - 100, Tᵢ - σ]`" that the route of (a1-R) asks of the early-slice
pseudolocality; (IG-PW) at `ϱ = 10` is `WeakBckwdsDevNoExpansionCurvPastStatement` itself
(`weakBckwdsDevNoExpansionCurvPast_of_wide`).

**Refute notes.** Static flat rows: `Φ` an exact isometry at `tᵢ`, `|Rm| = 0`; both children
hold. Ordering: in (IG-SC) `A₀` after `η`, `r₀` after `x'`, `ρ` after `t₂`, as in the target.
(IG-SC) is not a pure slice statement: locating `q` (given at a late time `σ`) at the slice
`tᵢ` needs curvature control up to `Tᵢ` near `x'ᵢ`, which is the source's pseudolocality from
the slice `t*` on `P(z'ᵢ, t*; A'/2, |t*|)` (lines 7280–7288); it does not use (a2) or CurvBall.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Geometry.ModelChange
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

variable (E) in
/-- **Child (IG-SC): controlled charts at the convergence slice about the target's points**
(Bamler III, lines 7258–7288). For a row-maximal cone limit `L` and every `η ∈ (0, 1)` there is
`A₀` such that for `A ≥ A₀` and far points `x'ᵢ` there is `r₀ > 0` such that for `r ∈ (0, r₀]`
and `t₂ ∈ (-1, 0)` some `ρ > 0` has: eventually along `L`'s indices, for `d_{Tᵢ}(x'ᵢ, z) < 10`,
`σ ∈ [Tᵢ + t₂/2, Tᵢ]` and `d_{g(σ)}(z, q) ≤ ρ`, there is a partial diffeomorphism `Φ` of
`B(0, 3r)` with `Φ 0 = q`, image in the time-`Tᵢ` ball `B(x'ᵢ, 20)`, and pulled-back
time-`tᵢ` metric `η`-close to the Euclidean one.

*Why true (route).* The source's flat ball: `z'∞ ∈ ℛ_{t*}` at distance `≳ A` from the axis of the
static flat cone, so for `A ≥ A₀(A')` the ball `B(z'∞, A')` is Euclidean and relatively compact
in `ℛ`; pseudolocality from `t*` (lines 7280–7288) bounds `|Rm|` on `P(z'ᵢ, t*; A'/2, |t*|)`,
which contains `B_{Tᵢ}(x'ᵢ, 30) × [tᵢ, Tᵢ]` by the `P*`-containment; so time-`σ` distances near
`x'ᵢ` are comparable with time-`tᵢ` and time-`Tᵢ` distances, `q` lies within `10 + 2ρ` of `x'ᵢ` at
`Tᵢ` and near the approximations of the flat ball at `tᵢ`; the flat exponential charts of the
limit composed with the convergence maps at `tᵢ` (`exists_controlledChart_of_coeffGen`) give
`Φ`, with image in `B_{Tᵢ}(x'ᵢ, 20)` once `r₀, ρ ≤ 1`.

*Refute note.* Static flat rows: `Φ` the exponential chart, an isometry, for `r` below the
injectivity radius. The time-`Tᵢ` radius `20 > 10 + 3 r₀ + ρ` leaves room for the chart. The
argument is the source's own; it is the same early-slice geometry as (a1-R). -/
def WeakBckwdsDevNoExpansionCurvBallSliceChartStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ η : ℝ, 0 < η → η < 1 →
  ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) (t i) A (x' i) ∧ ∀ j, y i j (X i).time (x' i) = 0) →
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r ∈ Ioc (0 : ℝ) r₀, ∀ t₂ ∈ Ioo (-1 : ℝ) 0,
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in atTop,
      ∀ z : (X (L.subsequence i)).data.M,
        weakBckwdsDevDist (X (L.subsequence i)) (X (L.subsequence i)).time
          (x' (L.subsequence i)) z < 10 →
        ∀ σ ∈ Icc ((X (L.subsequence i)).time + t₂ / 2) (X (L.subsequence i)).time,
        ∀ q : (X (L.subsequence i)).data.M,
          riemannianEDistOf ((X (L.subsequence i)).data.S.base.metric σ) z q ≤
            ENNReal.ofReal ρ →
          ∃ Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
              (𝓡 (Module.finrank ℝ E)) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
              (ModelChanged E (X (L.subsequence i)).data.M) ∞,
            Φ.source = Metric.ball 0 (3 * r) ∧
            Φ 0 = (q : ModelChanged E (X (L.subsequence i)).data.M) ∧
            (∀ w ∈ Φ.source, ∃ w' : (X (L.subsequence i)).data.M,
              Φ w = (w' : ModelChanged E (X (L.subsequence i)).data.M) ∧
              weakBckwdsDevDist (X (L.subsequence i)) (X (L.subsequence i)).time
                (x' (L.subsequence i)) w' < 20) ∧
            ∀ w ∈ Φ.source, ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
              (1 - η) ^ 2 * ‖v‖ ^ 2 ≤
                (modelChangedMetric ((X (L.subsequence i)).data.S.base.metric
                  (t (L.subsequence i)))).inner (Φ w)
                  (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
                    (𝓡 (Module.finrank ℝ E)) Φ w v)
                  (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
                    (𝓡 (Module.finrank ℝ E)) Φ w v) ∧
              (modelChangedMetric ((X (L.subsequence i)).data.S.base.metric
                  (t (L.subsequence i)))).inner (Φ w)
                  (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
                    (𝓡 (Module.finrank ℝ E)) Φ w v)
                  (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
                    (𝓡 (Module.finrank ℝ E)) Φ w v) ≤ (1 + η) ^ 2 * ‖v‖ ^ 2

variable (E) in
/-- **Child (IG-PW): the past curvature smallness on a ball of any radius** (Bamler III,
Claim `Cl_x_pp_no_expansion`, lines 7280–7288, "after possibly increasing `A'`"). For a
row-maximal cone limit `L` and every radius `ϱ` there is `A₀` such that for `A ≥ A₀`, far
points `x'ᵢ`, `σ ∈ (0, 1)` and `η > 0`, eventually along `L`'s indices `|Rm| ≤ η` on
`B_{Tᵢ}(x'ᵢ, ϱ) × [Tᵢ - 100, Tᵢ - σ]`.

*Why true (route).* The source's argument for the claim, with the radius `10` replaced by `ϱ`:
pseudolocality from the flat ball `B(z'ᵢ, t*, A')`, `A' ≥ A'(ϱ)` and `A ≥ A₀(A')`, bounds `|Rm|`
on `P(z'ᵢ, t*; A'/2, |t*|) ⊇ B_{Tᵢ}(x'ᵢ, ϱ) × [Tᵢ - 101, Tᵢ]`, and smooth convergence to the
static flat limit on that compact part of `ℛ` makes it `o(1)` at the times `≤ Tᵢ - σ`. Along the
whole `L`-sequence (not a subsequence): `A₀` does not depend on the subsequence, so a failing
subsequence contradicts the source's claim on a further subsequence.

*Refute note.* `ϱ = 10` is `WeakBckwdsDevNoExpansionCurvPastStatement`
(`weakBckwdsDevNoExpansionCurvPast_of_wide`). Static flat rows: `|Rm| = 0`. The times stop at
`Tᵢ - σ`, so no final-time bound is asked. -/
def WeakBckwdsDevNoExpansionCurvPastWideStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ ϱ : ℝ,
  ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) (t i) A (x' i) ∧ ∀ j, y i j (X i).time (x' i) = 0) →
    ∀ σ : ℝ, σ ∈ Ioo (0 : ℝ) 1 → ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      ∀ s ∈ Icc ((X (L.subsequence i)).time - 100) ((X (L.subsequence i)).time - σ),
      ∀ z : (X (L.subsequence i)).data.M,
        weakBckwdsDevDist (X (L.subsequence i)) (X (L.subsequence i)).time
          (x' (L.subsequence i)) z < ϱ →
        weakBckwdsDevRmNorm (X (L.subsequence i)) s z ≤ η

/-- **(IG-PW) at `ϱ = 10` is CurvPast.** -/
theorem weakBckwdsDevNoExpansionCurvPast_of_wide
    (hW : WeakBckwdsDevNoExpansionCurvPastWideStatement.{u} E) :
    WeakBckwdsDevNoExpansionCurvPastStatement.{u} E :=
  fun n hdim h2n Y X D ε y U ψ h t ht L hL => hW n hdim h2n Y X D ε y U ψ h t ht L hL 10

/-! ## The closure -/

/-- Arithmetic for the lower metric bound: `(1 - η)² ≤ (1 - η/4)³`. -/
private theorem curvBallIG_lower {η lam N G0 G1 : ℝ} (hη : 0 < η) (hη1 : η < 1)
    (hlam : lam ≤ η / 4) (hN : 0 ≤ N) (hm : (1 - η / 4) ^ 2 * N ≤ G0)
    (hlo : (1 - lam) * G0 ≤ G1) : (1 - η) ^ 2 * N ≤ G1 := by
  have h1 : 0 < η * (1 - η) := mul_pos hη (by linarith)
  have h2 : 0 < η * η * (1 - η) := mul_pos (mul_pos hη hη) (by linarith)
  have e1 : (1 - η) ^ 2 ≤ (1 - η / 4) ^ 3 := by nlinarith
  have hG0 : 0 ≤ G0 := le_trans (by positivity) hm
  have e2 : (1 - η / 4) * G0 ≤ G1 :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith) hG0) hlo
  have e3 : (1 - η / 4) * ((1 - η / 4) ^ 2 * N) ≤ (1 - η / 4) * G0 :=
    mul_le_mul_of_nonneg_left hm (by linarith)
  have e4 : (1 - η) ^ 2 * N ≤ (1 - η / 4) ^ 3 * N := mul_le_mul_of_nonneg_right e1 hN
  nlinarith

/-- Arithmetic for the upper metric bound: `(1 + η/4)³ ≤ (1 + η)²`. -/
private theorem curvBallIG_upper {η lam N G0 G1 : ℝ} (hη : 0 < η) (hη1 : η < 1)
    (hlam : lam ≤ η / 4) (hN : 0 ≤ N) (hm1 : (1 - η / 4) ^ 2 * N ≤ G0)
    (hm : G0 ≤ (1 + η / 4) ^ 2 * N) (hhi : G1 ≤ (1 + lam) * G0) : G1 ≤ (1 + η) ^ 2 * N := by
  have h1 : 0 < η * η * (1 - η) := mul_pos (mul_pos hη hη) (by linarith)
  have e1 : (1 + η / 4) ^ 3 ≤ (1 + η) ^ 2 := by nlinarith [mul_pos hη hη]
  have hG0 : 0 ≤ G0 := le_trans (by positivity) hm1
  have e2 : G1 ≤ (1 + η / 4) * G0 :=
    le_trans hhi (mul_le_mul_of_nonneg_right (by linarith) hG0)
  have e3 : (1 + η / 4) * G0 ≤ (1 + η / 4) * ((1 + η / 4) ^ 2 * N) :=
    mul_le_mul_of_nonneg_left hm (by linarith)
  have e4 : (1 + η / 4) ^ 3 * N ≤ (1 + η) ^ 2 * N := mul_le_mul_of_nonneg_right e1 hN
  nlinarith

/-- **(a2-IG) over (IG-SC) and (IG-PW).** `initialGeometryOfControlledChart` at `δ` gives
`η ≤ 1/2`; (IG-SC) at `η / 4` gives `A₁`, (IG-PW) at `ϱ = 20` gives `A₂`, and `A₀ = max A₁ A₂`.
For `r` and `t₂`, the drift `ricciFlowPointwiseMetricDrift` at `λ = min (η / 4) (1 / r²)` gives
`κ`; (IG-PW) at `σ = -t₂` and `κ` bounds `|Rm|` at each chart image point on `[tᵢ, Tᵢ + t₂]`,
which is regular once `Dᵢ ≥ 2`; then `(1 - η)² ≤ (1 - η/4)³`, `(1 + η/4)³ ≤ (1 + η)²` and
`-1/r² ≤ -λ`. -/
theorem weakBckwdsDevNoExpansionCurvBallInitialGeometry_of_children
    (hSC : WeakBckwdsDevNoExpansionCurvBallSliceChartStatement.{u} E)
    (hPW : WeakBckwdsDevNoExpansionCurvPastWideStatement.{u} E) :
    WeakBckwdsDevNoExpansionCurvBallInitialGeometryStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ h t ht L hL δ hδ
  obtain ⟨η, hη, hη2, hconv⟩ := initialGeometryOfControlledChart (E := E) (hdim ▸ h2n) δ hδ
  have hη1 : η < 1 := by linarith
  obtain ⟨A₁, hA₁⟩ := hSC n hdim h2n Y X D ε y U ψ h t ht L hL (η / 4) (by positivity)
    (by linarith)
  obtain ⟨A₂, hA₂⟩ := hPW n hdim h2n Y X D ε y U ψ h t ht L hL 20
  refine ⟨max A₁ A₂, fun A hA R x' hx' => ?_⟩
  obtain ⟨r₀, hr₀, hch⟩ := hA₁ A (le_trans (le_max_left _ _) hA) R x' hx'
  refine ⟨r₀, hr₀, fun r hr t₂ ht₂ => ?_⟩
  obtain ⟨ρ, hρ, hev⟩ := hch r hr t₂ ht₂
  have hr0 : 0 < r := hr.1
  have hlam : 0 < min (η / 4) (1 / r ^ 2) := lt_min (by positivity) (by positivity)
  have hlam1 : min (η / 4) (1 / r ^ 2) ≤ η / 4 := min_le_left _ _
  have hlam2 : min (η / 4) (1 / r ^ 2) ≤ 1 / r ^ 2 := min_le_right _ _
  obtain ⟨κ, hκ, hdrift⟩ := ricciFlowPointwiseMetricDrift (E := E) (min (η / 4) (1 / r ^ 2)) hlam
  have hpast := hA₂ A (le_trans (le_max_right _ _) hA) R x' hx' (-t₂)
    ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩ κ hκ
  have hDt : Tendsto (fun i => D (L.subsequence i)) atTop atTop :=
    h.window_tendsto.comp L.strictMono.tendsto_atTop
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [hev, hpast, hDt.eventually_ge_atTop 2] with i hi hpi hDi z hz σ hσ q hq
  obtain ⟨Φ, hsrc, h0, himg, hmet⟩ := hi z hz σ hσ q hq
  have hT := ht (L.subsequence i)
  have hreg : Icc (t (L.subsequence i)) ((X (L.subsequence i)).time + t₂) ⊆
      (X (L.subsequence i)).domain.regular := by
    refine (Icc_subset_Icc ?_ ?_).trans (h.regular (L.subsequence i))
    · linarith [h.kernel_start (L.subsequence i), hT.2]
    · linarith [ht₂.2]
  have hab : t (L.subsequence i) ≤ (X (L.subsequence i)).time + t₂ := by
    linarith [hT.1, ht₂.1]
  have hba : (X (L.subsequence i)).time + t₂ - t (L.subsequence i) ≤ 2 := by
    linarith [hT.2, ht₂.2]
  have hRm : ∀ w' : (X (L.subsequence i)).data.M,
      weakBckwdsDevDist (X (L.subsequence i)) (X (L.subsequence i)).time
        (x' (L.subsequence i)) w' < 20 →
      ∀ s ∈ Icc (t (L.subsequence i)) ((X (L.subsequence i)).time + t₂),
        weakBckwdsDevRmNorm (X (L.subsequence i)) s w' ≤ κ := by
    intro w' hw' s hs
    exact hpi s ⟨by linarith [hs.1, hT.2], by linarith [hs.2]⟩ w' hw'
  refine hconv (X (L.subsequence i)) ((X (L.subsequence i)).time + t₂) r hr0 q Φ hsrc h0
    (fun w hw v => ?_) (fun w hw => ?_)
  · obtain ⟨w', hΦ, hw'⟩ := himg w hw
    have hd := (hdrift (X (L.subsequence i)) (t (L.subsequence i))
      ((X (L.subsequence i)).time + t₂) hab hba hreg w' (hRm w' hw')).1
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
        (𝓡 (Module.finrank ℝ E)) Φ w v)
    rw [← hΦ] at hd
    obtain ⟨hlo, hhi⟩ := hd
    obtain ⟨m1, m2⟩ := hmet w hw v
    exact ⟨curvBallIG_lower hη hη1 hlam1 (sq_nonneg _) m1 hlo,
      curvBallIG_upper hη hη1 hlam1 (sq_nonneg _) m1 m2 hhi⟩
  · obtain ⟨w', hΦ, hw'⟩ := himg w hw
    have hd := (hdrift (X (L.subsequence i)) (t (L.subsequence i))
      ((X (L.subsequence i)).time + t₂) hab hba hreg w' (hRm w' hw')).2
    rw [← hΦ] at hd
    have : -(1 / r ^ 2) ≤ -min (η / 4) (1 / r ^ 2) := by linarith
    linarith

/-- **CurvBall over (IG-SC) and (IG-PW)**, through
`weakBckwdsDevNoExpansionCurvBall_of_initialGeometry`. -/
theorem weakBckwdsDevNoExpansionCurvBall_of_sliceChart_pastWide
    (hSC : WeakBckwdsDevNoExpansionCurvBallSliceChartStatement.{u} E)
    (hPW : WeakBckwdsDevNoExpansionCurvPastWideStatement.{u} E) :
    WeakBckwdsDevNoExpansionCurvBallStatement.{u} E :=
  weakBckwdsDevNoExpansionCurvBall_of_initialGeometry
    (weakBckwdsDevNoExpansionCurvBallInitialGeometry_of_children hSC hPW)

end RicciFlow.Bamler.Structure
