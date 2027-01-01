/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabFarLimitFlatSliceSplit

/-! # (b-2) regular balls of the slab limit develop: the split (J545)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`, lines
7186–7199 (`ℛ = (M'∞ × ℝⁿ⁻²) × ℝ₋`, `M'∞` a flat 2-dimensional cone over a link of length
`θ = 2π e^{W∞}`, possibly minus its vertex).

**Truth check of (b-2).** `WeakBckwdsDevSlabLimitRegularBallFlatStatement` is true as stated.
The identification of the regular part of the slab limit as the flat product
`(C(S¹_θ) ∖ {o}) × ℝⁿ⁻²` is *not* supplied by the binders (`WeakBckwdsRowHyps` is row-level,
`IsLimitRowSlabLimit` is compactness data), nor by a proved theorem (the proved
`weakBckwdsDevSlabLimitRegularRicciFlat` gives `Ric = 0` only, which is not flatness for
`n ≥ 4`), nor through a guarded statement used here. It is the Bamler III content of the leaf
itself (lines 7186–7199, through `Thm_limit_from_almost_cone`, which precedes and does not use
`Lem_weak_bckwds_pseudo`). It is isolated below as the child (b-2-a).

* **(b-2-a) Bamler III obligation** `WeakBckwdsDevSlabLimitSectorChartStatement`: there is a
  half-angle floor `α₀ > 0` (uniform over the limits of the given rows) such that every point `q`
  of the slab limit at a time `s∞ ∈ [-131, -1]` whose slice ball `B(q, Λ)` (`Λ > 0`) is regular
  is `c(dev 0, s∞)` for a regular chart `c` and a map `dev` that is smooth, injective and
  Euclidean for `g'_{s∞}` on the shifted sector product
  `{v | |vⱼ| cos α < (vᵢ + r) sin α}`, with `r ≥ Λ` and `α₀ ≤ α ≤ π/2`.
* **(b-2-b) Euclidean sector lemma**, PROVED: `‖v‖ < r sin α` puts `v` in that sector
  (`mem_weakBckwdsDevSectorProduct_of_norm_lt`).

Glue (proved, `weakBckwdsDevSlabLimitRegularBallFlat_of_sectorChart`):
`Λ = (4R + 4) / sin (min α₀ (π/2))`; (b-2-a) at `Λ` gives `c`, `dev`, `r ≥ Λ`, `α ≥ α₀`; then
`r sin α ≥ 4R + 4`, so `B(0, 4R + 3)` lies in the sector by (b-2-b); `e = dev`, `w∞ = 0`.

No lemma proved through `LemWeakBckwdsPseudo`, (WC1), (WC2), (PW-S/P/R/W), (K′), (D), (D-K),
(K1), (K1-a), (SC) or (FX) is used.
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

/-! ## Vocabulary -/

/-- **The shifted sector product** `{v | |vⱼ| cos α < (vᵢ + r) sin α}`: for `0 < α ≤ π/2` the
open plane sector of half-angle `α` with vertex `-r eᵢ` about the direction `eᵢ` in the
`(eᵢ, eⱼ)`-plane, times the remaining coordinates. -/
def weakBckwdsDevSectorProduct {N : ℕ} (i j : Fin N) (r α : ℝ) :
    Set (EuclideanSpace ℝ (Fin N)) :=
  {v | |v j| * Real.cos α < (v i + r) * Real.sin α}

/-- **A flat slice region of a regular chart on a set.** `e : ℝᴺ → M'` is smooth and injective
on `S` and pulls back the chart metric `g'_s` to the Euclidean metric there. -/
def LimitChartFlatSliceOn {I : Set ℝ} {F : MetricFlow.{u} I} {N : ℕ}
    (c : F.RegularChart) (e : EuclideanSpace ℝ (Fin N) → c.Carrier)
    (S : Set (EuclideanSpace ℝ (Fin N))) (s : ℝ) : Prop :=
  ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (𝓡 c.dim) ∞ e S ∧ InjOn e S ∧
    ∀ v ∈ S, ∀ u : EuclideanSpace ℝ (Fin N),
      (c.metric s).inner (e v) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (𝓡 c.dim) e v u)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (𝓡 c.dim) e v u) = ‖u‖ ^ 2

/-! ## (b-2-b) the Euclidean sector lemma -/

/-- **(b-2-b) PROVED: a ball about `0` of radius `r sin α` lies in the shifted sector.** With
`a = vᵢ`, `b = vⱼ`: `(|b| cos α - a sin α)² ≤ a² + b² ≤ ‖v‖² < (r sin α)²`. -/
theorem mem_weakBckwdsDevSectorProduct_of_norm_lt {N : ℕ} {i j : Fin N} (hij : i ≠ j)
    {r α : ℝ} {v : EuclideanSpace ℝ (Fin N)} (hv : ‖v‖ < r * Real.sin α) :
    v ∈ weakBckwdsDevSectorProduct i j r α := by
  have hpair : v i ^ 2 + v j ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => ‖v k‖ ^ 2)
      (Finset.subset_univ {i, j}) (fun k _ _ => by positivity)
    rw [Finset.sum_pair hij] at h
    simpa only [Real.norm_eq_abs, sq_abs] using h
  have hcs : (|v j| * Real.cos α - v i * Real.sin α) ^ 2 ≤ v i ^ 2 + v j ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq α
    have h2 := sq_abs (v j)
    nlinarith [sq_nonneg (|v j| * Real.sin α + v i * Real.cos α)]
  have hb : 0 ≤ r * Real.sin α := (norm_nonneg v).trans hv.le
  have hsq : (|v j| * Real.cos α - v i * Real.sin α) ^ 2 < (r * Real.sin α) ^ 2 := by
    have := pow_lt_pow_left₀ hv (norm_nonneg v) two_ne_zero
    linarith
  have hlt := (abs_lt_of_sq_lt_sq' hsq hb).2
  change |v j| * Real.cos α < (v i + r) * Real.sin α
  linarith

/-! ## (b-2-a) Bamler III obligation -/

variable (E) in
/-- **(b-2-a) Bamler III obligation: regular balls of the slab limit sit in developed cone
sectors** (Bamler III, `Lem_weak_bckwds_pseudo`, lines 7186–7199). Hypotheses of (B3-b) on the
rows. There is `α₀ > 0` such that, along every `𝔽`-limit `(κ₀, Rl, Cr)` of the slab rows, every
point `q` at a time `s∞ ∈ [-131, -1]` whose slice ball `B(q, Λ)`, `Λ > 0`, lies in the regular
part is `c(dev 0, s∞)` for a regular chart `c` and a map `dev : ℝⁿ → M'` that is smooth,
injective and Euclidean for `g'_{s∞}` on the shifted sector product
`{v | |vⱼ| cos α < (vᵢ + r) sin α}` (`i ≠ j`), where `r ≥ Λ` and `α₀ ≤ α ≤ π/2`.

*Why true.* By lines 7186–7199 (`Thm_limit_from_almost_cone`) the regular part of the limit at
`s < 0` is `(M'∞ ∖ {o}) × ℝⁿ⁻²` with `M'∞ = C(S¹_θ)` flat, `θ = 2π e^{W∞} ∈ [2π e^{-Y}, 2π]`
(`W∞ = lim Wᵢ ≥ -Y`; the link is one circle: a component of length `θ₁ < θ` would carry points
whose Nash entropy tends to `log (θ₁/2π) < W∞`, against Bamler I Cor 5.11), and the slice is the
metric product. Axis points are singular when `θ < 2π` (no smooth metric is locally isometric
to a cone of angle `≠ 2π`), so `B(q, Λ) ⊆ ℛ` gives cone radius `r = r(q) ≥ Λ`; for `θ = 2π` the
slice is `ℝⁿ` and any `r ≥ Λ` works. Take `α = min (θ/2) (π/2) ≥ min (π e^{-Y}) (π/2) =: α₀`,
`(i, j) = (0, 1)` the cone plane: the polar development of the sector of half-angle `α` about
the ray through `q`, times `y - y(q)` on `ℝⁿ⁻²`, is an injective local isometry of the shifted
sector product into `ℛ_{s∞}` sending `0` to `q`; `c` is the flow-box chart of that open region
(J253's `RegularChart.flowBox`, with the survival of (a-2-ii)). Size: 250–400 (split next:
flat cone product identification of `ℛ_{s∞}`; cone radius `≥ Λ`; regular chart over the
developed region).

*Refute note.* Flat tori of growing size: the limit is the static `ℝⁿ`, `dev = q + ·` in the
identity chart, `r = Λ`, `α = π/2` (a half-space). Not vacuous: `c`, `dev`, `r`, `α` are
produced, and `0 < Λ` makes `q` itself regular. -/
def WeakBckwdsDevSlabLimitSectorChartStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∃ α₀ : ℝ, 0 < α₀ ∧
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ (slim : ℝ) (q : Rl.flow.SpaceTime),
    slim ∈ Icc (-131 : ℝ) (-1) → (q.time : ℝ) = slim →
  ∀ Λ : ℝ, 0 < Λ → LimitSliceBallRegular q Λ →
    ∃ (c : Rl.flow.RegularChart)
      (dev : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → c.Carrier)
      (hslim : slim ∈ c.times) (i j : Fin (Module.finrank ℝ E)) (r α : ℝ),
      i ≠ j ∧ Λ ≤ r ∧ α₀ ≤ α ∧ α ≤ Real.pi / 2 ∧
      LimitChartFlatSliceOn c dev (weakBckwdsDevSectorProduct i j r α) slim ∧
      c.toSpaceTime (dev 0, ⟨slim, hslim⟩) = q

/-! ## The glue -/

/-- **(b-2) over (b-2-a).** `α₁ = min α₀ (π/2)`, `Λ = (4R + 4) / sin α₁`; for `r ≥ Λ` and
`α₁ ≤ α ≤ π/2`, `r sin α ≥ Λ sin α₁ = 4R + 4`, so `B(0, 4R + 3)` lies in the shifted sector
(b-2-b), and `dev` restricts to the flat slice ball with `w∞ = 0`. -/
theorem weakBckwdsDevSlabLimitRegularBallFlat_of_sectorChart
    (hS : WeakBckwdsDevSlabLimitSectorChartStatement.{u} E) :
    WeakBckwdsDevSlabLimitRegularBallFlatStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ hrows t ht L hL R hR
  obtain ⟨α₀, hα₀, hS'⟩ := hS n hdim h2n Y X D ε y U ψ hrows t ht L hL
  have hpi := Real.pi_pos
  have hα₁ : 0 < min α₀ (Real.pi / 2) := lt_min hα₀ (by positivity)
  have hα₁le : min α₀ (Real.pi / 2) ≤ Real.pi / 2 := min_le_right _ _
  have hsin : 0 < Real.sin (min α₀ (Real.pi / 2)) :=
    Real.sin_pos_of_pos_of_lt_pi hα₁ (by linarith)
  refine ⟨(4 * R + 4) / Real.sin (min α₀ (Real.pi / 2)),
    fun ξ hξ hD κ₀ Rl Cr hlim slim q hsl hqt hreg => ?_⟩
  have hΛ : 0 < (4 * R + 4) / Real.sin (min α₀ (Real.pi / 2)) := by positivity
  obtain ⟨c, dev, hslim, i, j, r, α, hij, hr, hα, hαle, ⟨hsm, hinj, hiso⟩, hq⟩ :=
    hS' ξ hξ hD κ₀ Rl Cr hlim slim q hsl hqt _ hΛ hreg
  have hsinle : Real.sin (min α₀ (Real.pi / 2)) ≤ Real.sin α :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hαle
      ((min_le_left _ _).trans hα)
  have hkey : 4 * R + 4 ≤ r * Real.sin α := by
    have h1 : (4 * R + 4) / Real.sin (min α₀ (Real.pi / 2)) *
        Real.sin (min α₀ (Real.pi / 2)) = 4 * R + 4 := div_mul_cancel₀ _ hsin.ne'
    calc 4 * R + 4 = (4 * R + 4) / Real.sin (min α₀ (Real.pi / 2)) *
          Real.sin (min α₀ (Real.pi / 2)) := h1.symm
      _ ≤ r * Real.sin α := mul_le_mul hr hsinle hsin.le (hΛ.le.trans hr)
  have hball : Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (4 * R + 3) ⊆
      weakBckwdsDevSectorProduct i j r α := by
    intro v hv
    rw [Metric.mem_ball, dist_zero_right] at hv
    exact mem_weakBckwdsDevSectorProduct_of_norm_lt hij (by linarith)
  refine ⟨c, dev, 0, hslim, by simp, ⟨hsm.mono hball, hinj.mono hball, ?_⟩, hq⟩
  intro s hs v hv u
  obtain rfl : s = slim := le_antisymm hs.2 hs.1
  exact hiso v (hball hv) u

/-- **(B3-b) over (b-1) and (b-2-a)**, through J239's
`weakBckwdsDevSlabFarLimitFlatSlice_of_children`. -/
theorem weakBckwdsDevSlabFarLimitFlatSlice_of_sectorChart
    (hReg : WeakBckwdsDevSlabFarLimitRegularBallStatement.{u} E)
    (hS : WeakBckwdsDevSlabLimitSectorChartStatement.{u} E) :
    WeakBckwdsDevSlabFarLimitFlatSliceStatement.{u} E :=
  weakBckwdsDevSlabFarLimitFlatSlice_of_children hReg
    (weakBckwdsDevSlabLimitRegularBallFlat_of_sectorChart hS)

end RicciFlow.Bamler.Structure
