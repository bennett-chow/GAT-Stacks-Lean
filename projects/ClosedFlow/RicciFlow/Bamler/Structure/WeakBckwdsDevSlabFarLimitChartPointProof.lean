/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabFarLimitConePolarChartProof
import RicciFlow.Bamler.Structure.RowSliceGoodLimitRegularGenBridge
import RicciFlow.Bamler.Structure.Thm1528FullSublevelCoverProof

/-! # (R-1) far-point limits are chart points: the split (job J612)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
Claim `Cl_x_pp_no_expansion`, lines 7240–7277; Bamler II (arXiv:2008.09298v2) Definition 9.30
and Theorem 9.31(a).

Target: J601's (R-1) `WeakBckwdsDevSlabFarLimitChartPointStatement`
(`WeakBckwdsDevSlabFarLimitConePolarChartProof.lean`). It is closed here
(`weakBckwdsDevSlabFarLimitChartPoint_of_rowFloor`) over one row-level child:

* **(R-1a)** `WeakBckwdsDevSlabFarRowRadiusFloorStatement`: along the subsequence of the slab
  limit, the far points `(zₖ, s₀ₖ)` eventually have a row curvature-radius floor `ρ > 0`.
  This is the pseudolocality half of `Cl_x_pp_no_expansion` (line 7274): `|Rm| ≤ ε'ᵢ` on a
  parabolic neighbourhood of fixed size about the far points.

The limit half, planned as (R-1b), is proved. It is the existing hypothesis-free
`limitRowRadiusFloorLimitRegular` (`RowSliceGoodLimitRegularGenBridge.lean`; Bamler II
Definition 9.30 and Theorem 9.31(a), with no potential floor, no `ℛ = ℛ*` and no `hstar`): a
within-`C` limit, at a negative time, of row points with a curvature-radius floor is regular.
The glue around it is as follows.

* The eventual floor is moved onto a tail `κ (· + N)` of the subsequence
  (`pointConvergesWithin_reindex_comp`).
* The source radius is at most the slab-row radius, by `curvatureRadius_le_of_carrier_subset`,
  because the slab row is the source restricted to its kernel slab.
* `q.time = s∞ ≤ -1 < 0`.
* A regular point lies in the image of a chart at its own time (Definition 9.11), and that
  time is `s∞`.

No lemma proved through `LemWeakBckwdsPseudo`, (WC1), (WC2), (PW-*), (K′), (D), (D-K), (K1),
(K1-a), (SC), (SC-a), (FX) or the `CurvBall` leaves is used. Neither (OA-C) nor (E12) is used.
There is no slice-level chain, no `hessTensorAt`, no `NashRow*` input and no `hstar`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open RicciFlow.Geometry.ModelChange
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## (R-1a) the row curvature-radius floor at the far points -/

variable (E) in
/-- **(R-1a) Bamler III obligation: far points have a row curvature-radius floor** (Bamler III,
`Lem_weak_bckwds_pseudo`, Claim `Cl_x_pp_no_expansion`, lines 7240–7277, line 7274). The
hypotheses and binders are those of (R-1) `WeakBckwdsDevSlabFarLimitChartPointStatement`. For
every `C` there is `A₁` with the following property. Let far points `(zₖ, s₀ₖ)`
(`A₁ ≤ ∫ d_{s₀ₖ}(zₖ, ·) dν ≤ D'`, `|y(s₀ₖ, zₖ)| ≤ C`) converge within the slab-limit
correspondence along `κ₀ ∘ κ` to `q` at `s∞ ∈ [-131, -1]`. Then for some `ρ > 0`, eventually
`r_Rm(zₖ, s₀ₖ) ≥ ρ` in the source row along `κ₀ ∘ κ`.

*Why true* (lines 7262–7277). The far points have `W₁`-distance `≥ A₁ - C(n)` from `ν_{x∞}`, and
their kernels have bounded variance and `|y| ≤ C + C(n)`. In the splitting
`ℛ = (M'∞ × ℝⁿ⁻²) × ℝ₋` (lines 7186–7199), `M'∞` is a flat cone whose link lengths are bounded
below by the entropy bound. So for `A₁ ≥ A₁(A')`, the time-`s∞` ball of radius `A'` about a
nearby point `z'∞` is relatively compact, flat and Euclidean. Points `z'ₖ → z'∞` of the rows then
have `|Rm| ≤ ε'ₖ → 0` on `P(z'ₖ, s₀ₖ; A'/2, 131)`, by pseudolocality (Perelman 10.3). The far
points lie in that neighbourhood (`P*`-containment, Bamler I Cor 9.6). Hence
`r_Rm(zₖ, s₀ₖ) ≥ 1` eventually.

Equivalently, by Bamler II Thm 9.31(c), the statement is (R-1) plus J544: a regular limit point
has an eventual floor at converging row points. So the split loses no truth.

*Route for the prover.* This copies the (SC-a)/(OA-C) argument and does not cite it. First take
an early chart about `zₖ` with `|Rm| ≤ η₀` for the times `[T - 132, s₀ₖ]`. Use 132, not 131:
the radius window `|s - s₀ₖ| ≤ ρ²` reaches below `T - 131` when `s₀ₖ` is near `T - 131`, and the
kernel slab starts at `T - D → -∞`. Then apply the (SC-P) pseudolocality argument
(`weakBckwdsDevPseudolocalFlatBall`, window shifted) up to `T`. Finally use
`isParabolicBoundRadius_of_forall_lt` or `IsParabolicBoundRadius.le_radius` with
`ρ ≤ min(1, η^{-1/2})`. Size: 150–250. Split it into the early chart and the
pseudolocality-to-radius conversion.

*Refute note.* Smoothed cone rows of angle `θ < 2π`: tip points have `r_Rm → 0`, but they have
`∫ d(zₖ, ·) dν ≤ C(n, Y)` and are excluded once `A₁` is large. On static flat rows,
`r_Rm = ∞`. -/
def WeakBckwdsDevSlabFarRowRadiusFloorStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ C : ℝ, ∃ A₁ : ℝ, ∀ D' : ℝ,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (s₀ : ℕ → ℝ) (z : ∀ k, (X (L.subsequence (ξ k))).data.M),
    (∀ k, s₀ k ∈ Icc ((X (L.subsequence (ξ k))).time - 131) (t (L.subsequence (ξ k)))) →
    (∀ k, A₁ ≤
        (∫ w, weakBckwdsDevDist (X (L.subsequence (ξ k))) (s₀ k) (z k) w
          ∂(conjugateKernelMeasure (X (L.subsequence (ξ k))).data.S.base.metric
            (X (L.subsequence (ξ k))).kernel (X (L.subsequence (ξ k))).time
            (X (L.subsequence (ξ k))).data.basepoint (s₀ k)))) →
    (∀ k, (∫ w, weakBckwdsDevDist (X (L.subsequence (ξ k))) (s₀ k) (z k) w
          ∂(conjugateKernelMeasure (X (L.subsequence (ξ k))).data.S.base.metric
            (X (L.subsequence (ξ k))).kernel (X (L.subsequence (ξ k))).time
            (X (L.subsequence (ξ k))).data.basepoint (s₀ k))) ≤ D') →
    (∀ k j, |y (L.subsequence (ξ k)) j (s₀ k) (z k)| ≤ C) →
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (slim : ℝ) (q : Rl.flow.SpaceTime),
    slim ∈ Icc (-131 : ℝ) (-1) → (q.time : ℝ) = slim →
    Tendsto (fun k => s₀ (κ₀ (κ k)) - (X (L.subsequence (ξ (κ₀ (κ k))))).time) atTop
      (𝓝 slim) →
    CentredLimitPointsConverge Cr κ
      (fun k => s₀ (κ₀ (κ k)) - (X (L.subsequence (ξ (κ₀ (κ k))))).time)
      (fun k => z (κ₀ (κ k))) q →
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ k in atTop, ENNReal.ofReal ρ ≤
      curvatureRadius (X (L.subsequence (ξ (κ₀ (κ k))))).data.S (z (κ₀ (κ k)))
        (s₀ (κ₀ (κ k)))

/-! ## The glue -/

/-- **(R-1) over (R-1a).** (R-1a) gives `A₁` and an eventual floor `ρ` along `κ₀ ∘ κ`. Pass to
the tail `κ (· + N)`, where the floor holds for every index. The slab-row radius dominates the
source radius. `limitRowRadiusFloorLimitRegular` (Theorem 9.31(a), proved) then makes `q`
regular, since `q.time = s∞ < 0`. A regular point is a chart point at its own time `s∞`. -/
theorem weakBckwdsDevSlabFarLimitChartPoint_of_rowFloor
    (hfloor : WeakBckwdsDevSlabFarRowRadiusFloorStatement.{u} E) :
    WeakBckwdsDevSlabFarLimitChartPointStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ hrows t ht L hL C
  obtain ⟨A₁, hA₁⟩ := hfloor n hdim h2n Y X D ε y U ψ hrows t ht L hL C
  refine ⟨A₁, fun D' ξ hξ hD s₀ z hs₀ hlo hup hy κ₀ Rl Cr hlim κ hκ slim q hsl hqt hst
    hconv => ?_⟩
  obtain ⟨ρ, hρ, hev⟩ := hA₁ D' ξ hξ hD s₀ z hs₀ hlo hup hy κ₀ Rl Cr hlim κ hκ slim q hsl hqt
    hst hconv
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hshift : StrictMono (fun k : ℕ => k + N) := fun a b hab => Nat.add_lt_add_right hab N
  have htol : Tendsto (fun i => (weakBckwdsDevSlabRows hrows L hξ hD i).tolerance) atTop
      (𝓝 0) :=
    (hrows.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow_tolerance_tendsto hD
  have hconv' : LimitRowAlongPointsConverge Cr (fun k => κ (k + N))
      (fun k => s₀ (κ₀ (κ (k + N))) - (X (L.subsequence (ξ (κ₀ (κ (k + N)))))).time)
      (fun k => z (κ₀ (κ (k + N)))) q := by
    obtain ⟨xs, hxs, hc⟩ := hconv
    exact ⟨fun k => xs (k + N), fun k => hxs (k + N),
      MetricFlow.SmoothConvergence.pointConvergesWithin_reindex_comp hshift hc⟩
  have hreg : q ∈ Rl.flow.regularPart := by
    refine limitRowRadiusFloorLimitRegular Y (weakBckwdsDevSlabRows hrows L hξ hD) htol κ₀ Rl
      Cr hlim ρ hρ (fun k => κ (k + N)) (hκ.comp hshift)
      (fun k => s₀ (κ₀ (κ (k + N))) - (X (L.subsequence (ξ (κ₀ (κ (k + N)))))).time)
      (fun k => z (κ₀ (κ (k + N)))) (fun k => ?_) q (by rw [hqt]; linarith [hsl.2]) hconv'
    refine (hN (k + N) (Nat.le_add_left N k)).trans ?_
    change _ ≤ curvatureRadius (weakBckwdsDevSlabRows hrows L hξ hD (κ₀ (κ (k + N)))).S _
      ((X (L.subsequence (ξ (κ₀ (κ (k + N)))))).time +
        (s₀ (κ₀ (κ (k + N))) - (X (L.subsequence (ξ (κ₀ (κ (k + N)))))).time))
    rw [add_sub_cancel]
    refine curvatureRadius_le_of_carrier_subset (X (L.subsequence (ξ (κ₀ (κ (k + N)))))).data.S
      (weakBckwdsDevSlabRows hrows L hξ hD (κ₀ (κ (k + N)))).S rfl ?_ _ _
    intro u hu
    exact (X (L.subsequence (ξ (κ₀ (κ (k + N)))))).domain.regular_subset
      (hrows.regular (L.subsequence (ξ (κ₀ (κ (k + N))))) hu)
  obtain ⟨c, -, ⟨⟨x, ⟨τ, hτ⟩⟩, hx⟩⟩ := hreg
  have hτs : τ = slim := by
    rw [← hqt, ← hx]
    rfl
  subst hτs
  exact ⟨c, hτ, x, hx⟩

end RicciFlow.Bamler.Structure
