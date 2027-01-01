/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoBadRowRegularSliceNonemptyDenseConeData
import RicciFlow.Bamler.Structure.CodimTwoRegularSliceGradientFlowProof
import RicciFlow.Bamler.Structure.CodimTwoBadRowSliceConvergenceAlongProof
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowRatioAdapters
import RicciFlow.Bamler.Structure.CodimTwoTdrrmQBoundProof
import RicciFlow.Bamler.Structure.CodimTwoTdrrmBallCompactProof
import RicciFlow.Bamler.Structure.CodimTwoBadRowSliceLimitUniqueProof
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowRadiusProof

/-! # The regular slice cone data at one good age

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Thm_limit_from_almost_cone`
(lines 5742–5776) with `k = n - 1`, `Δ = 1`, its proof (lines 5778–5850), used in the proof
of `Prop_eps_reg_codim_2` (lines 5915–5935).

Add-only primed sibling of `CodimTwoRegularSliceConeDataAtAgeStatementGen E n`. The frozen
statement asks for the cone data at **every** age `a ∈ (1, 2)`; its nonemptiness clause
`ℛ_{-a} ≠ ∅` came from worldline survival (`CodimTwoWorldlineForwardReachStatementGen`), which
has no non-circular route at `Δ = 1`. Here the age is **one good age** `a₀ ∈ (1, 2)`, chosen
after the limit `R` (and before the subsequence `s`): `-a₀` is the time of a regular point of
`R` in `(-2, -1)` (`thm1560RegularTimesDense`, `Δ = 1`), so `ℛ_{-a₀} ≠ ∅` with no worldline
input (`codimTwoBadRowRegularSliceNonempty_goodAge`).

The other clauses (slice convergence, capture, the Claim, finite volume) use their existing
`∀ a` producers at `a = a₀`; nonemptiness was the only clause needing worldline survival.

* `CodimTwoRegularSliceTdrrmGoodAgeStatementGen`, `CodimTwoRegularSliceConeDataGoodAgeStatementGen`;
* `codimTwoRegularSliceTdrrmGoodAge_of_along`: the proof of
  `codimTwoRegularSliceTdrrmAtAge_of_alongStatic` at `a₀`;
* `codimTwoRegularSliceConeDataGoodAge_of_tdrrm`: the proof of
  `codimTwoRegularSliceConeDataAtAge_of_children` at `a₀`, with `gradientFlowCompleteOfBallBound`;
* `codimTwoRegularSliceConeDataGoodAge_of_along`: over the Along convergence and `RowSplitLarge`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Metric Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    MeasurableSpace X.M := borel _
private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    BorelSpace X.M := ⟨rfl⟩

/-! ## The good age -/

/-- **`ℛ_{-a₀} ≠ ∅` at one good age `a₀ ∈ (1, 2)`** (`Thm_SS_dimension_bound_limit`(b) at
`Δ = 1` for almost every time, l.4996, l.5017): regular times are dense below `0`
(`thm1560RegularTimesDense`), so some regular point has time `-a₀ ∈ (-2, -1)`; it lies in an
`n`-dimensional chart (`ℛ ⊆ ℛ*`, `limitRowStarDim`). No worldline survival is used. -/
theorem codimTwoBadRowRegularSliceNonempty_goodAge [NeZero (Module.finrank ℝ E)] {n : ℕ}
    (hdim : Module.finrank ℝ E = n) (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (htol : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0))
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
        (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ)))
    (hRC : IsBadRowSlabLimit X φ R C) :
    ∃ a₀ ∈ Ioo (1 : ℝ) 2, Nonempty (MetricFlow.SliceManifold R.flow (-a₀) n) := by
  have hZ := isLimitRowSlabLimit_of_isBadRowSlabLimit hRC
  obtain ⟨x, hx, hx1, hx2⟩ := thm1560RegularTimesDense (E := E) Y (fun i => (X i).toLimitRow)
    htol φ R C hZ (-2) (-1) (by norm_num) (by norm_num)
  refine ⟨-(x.time : ℝ), ⟨by linarith, by linarith⟩, ?_⟩
  have h := limitRowSliceManifold_nonempty_of_regular htol hZ (by linarith) x hx
    (neg_neg _).symm
  rw [hdim] at h
  exact h

/-! ## The statements -/

variable (E) in
/-- **The regular slice with the Claim at one good age** (sibling of
`CodimTwoRegularSliceTdrrmAtAgeStatementGen`): the same binders up to `IsBadRowSlabLimit`,
then one age `a₀ ∈ (1, 2)`, followed by the conclusion of the frozen statement at `a₀`.

Why true. Take `a₀` from `codimTwoBadRowRegularSliceNonempty_goodAge`; every other clause is
the frozen statement's at `a₀` (see `CodimTwoRegularSliceTdrrmAtAgeStatementGen`). -/
def CodimTwoRegularSliceTdrrmGoodAgeStatementGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (δ : ℕ → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    (∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    (∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C →
      ∃ a ∈ Ioo (1 : ℝ) 2, ∀ s : ℕ → ℕ, StrictMono s →
        ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        ∃ (N : Type u) (_ : TopologicalSpace N)
          (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N) (_ : IsManifold (𝓡 n) ∞ N)
          (_ : T2Space N) (_ : SigmaCompactSpace N) (g : SmoothRiemannianMetric (𝓡 n) N)
          (L : SliceConvergence (fun i => (X i).toLimitRow) (fun i => φ (s (ψ i))) (-a) g),
          Nonempty N ∧
          (∀ ρ : ℝ, 0 < ρ → ∃ K : Set N, IsCompact K ∧ ∀ᶠ i in atTop,
            {x | ENNReal.ofReal ρ ≤
                curvatureRadius (X (φ (s (ψ i)))).S x ((X (φ (s (ψ i)))).T - a) ∧
              (X (φ (s (ψ i)))).potential ((X (φ (s (ψ i)))).T - a) x ≤ ρ⁻¹} ⊆
              L.chart i '' K) ∧
          ∀ χ : ℕ → ℕ, StrictMono χ →
          ∀ (yinf : Fin (codimTwoSplitDim n) → N → ℝ) (q : N → ℝ),
            L.CoordinateLimit y χ yinf →
            L.FunctionLimit (fun i => (X i).toLimitRow.radial (y i) ((X i).T + -a)) χ q →
            (∃ c : ℝ, 0 < c ∧ ∀ z, 0 < q z →
              IsCompact (closure {w | riemannianEDistOf (I := 𝓡 n) g z w <
                ENNReal.ofReal (c * Real.sqrt (q z))})) ∧
            (∫⁻ z, ENNReal.ofReal (Real.exp (-((4 * a)⁻¹ * (q z + ∑ j, yinf j z ^ 2))))
              ∂DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (𝓡 n) N g) ≠ ⊤

variable (E) in
/-- **The regular slice cone data at one good age** (primed sibling of the frozen
`CodimTwoRegularSliceConeDataAtAgeStatementGen E n`; `Thm_limit_from_almost_cone`,
lines 5742–5776, `k = n - 1`, `Δ = 1`). The same binders up to `IsBadRowSlabLimit X φ R C`;
then there is one age `a₀ ∈ (1, 2)` (it may depend on `R`, but not on the subsequence `s`)
at which the conclusion of the frozen statement holds: along any subsequence `s`, after a
further subsequence `ψ`, a slice convergence at time `-a₀` onto a nonempty `n`-manifold with
the capture, completeness and finite-volume clauses.

**Deviation from the source.** The paper (proof of `Prop_eps_reg_codim_2`, l.5915–5935, via
`Thm_limit_from_almost_cone`) takes the cone slice at every `a`; we use one good `a₀`, chosen
per limit `R`. The consumer (`codimTwoConeRadialChartsGen_of_goodAge`) needs charts at one
age only; the age propagation, which takes an arbitrary `a₀ ∈ (1, 2)`, carries them to every
age. The frozen every-age form needs `ℛ_{-a} ≠ ∅` for every `a`, i.e. worldline survival,
which has no non-circular route at `Δ = 1`.

Why true. `ℛ_{-a₀} ≠ ∅` for a dense set of `a₀ ∈ (1, 2)`: regular times are dense below `0`
(`thm1560RegularTimesDense`, from the `Δ = 1` a.e. slice nullity), and a regular point at
time `-a₀` gives a point of the `n`-dimensional slice manifold
(`codimTwoBadRowRegularSliceNonempty_goodAge`). At that `a₀` every other clause is that of
`CodimTwoRegularSliceConeDataAtAgeStatementGen` (Paper II, Theorems 9.31, 9.58; the Claim
`eq_tdrrm_q_bound`; line 5838; Fatou for the volume), whose producers hold at every age. -/
def CodimTwoRegularSliceConeDataGoodAgeStatementGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (δ : ℕ → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    (∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    (∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C →
      ∃ a ∈ Ioo (1 : ℝ) 2, ∀ s : ℕ → ℕ, StrictMono s →
        ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        ∃ (N : Type u) (_ : TopologicalSpace N)
          (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N) (_ : IsManifold (𝓡 n) ∞ N)
          (_ : T2Space N) (_ : SigmaCompactSpace N) (g : SmoothRiemannianMetric (𝓡 n) N)
          (L : SliceConvergence (fun i => (X i).toLimitRow) (fun i => φ (s (ψ i))) (-a) g),
          Nonempty N ∧
          (∀ ρ : ℝ, 0 < ρ → ∃ K : Set N, IsCompact K ∧ ∀ᶠ i in atTop,
            {x | ENNReal.ofReal ρ ≤
                curvatureRadius (X (φ (s (ψ i)))).S x ((X (φ (s (ψ i)))).T - a) ∧
              (X (φ (s (ψ i)))).potential ((X (φ (s (ψ i)))).T - a) x ≤ ρ⁻¹} ⊆
              L.chart i '' K) ∧
          ∀ χ : ℕ → ℕ, StrictMono χ →
          ∀ (yinf : Fin (codimTwoSplitDim n) → N → ℝ) (q : N → ℝ),
            L.CoordinateLimit y χ yinf →
            L.FunctionLimit (fun i => (X i).toLimitRow.radial (y i) ((X i).T + -a)) χ q →
            (∀ z, 0 < q z →
              (∃ γ : ℝ → N, γ 0 = z ∧ IsMIntegralCurve γ (gradientFun g q)) ∧
              ∀ j, ∃ γ : ℝ → N, γ 0 = z ∧ IsMIntegralCurve γ (gradientFun g (yinf j))) ∧
            (∫⁻ z, ENNReal.ofReal (Real.exp (-((4 * a)⁻¹ * (q z + ∑ j, yinf j z ^ 2))))
              ∂DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (𝓡 n) N g) ≠ ⊤

/-! ## The proofs -/

/-- **The Claim target at one good age** over the subsequential bad-row slice convergence,
regular-scale compactness and the Claim; the age is the good age of
`codimTwoBadRowRegularSliceNonempty_goodAge` (the proof of
`codimTwoRegularSliceTdrrmAtAge_of_alongStatic`, with its nonemptiness input replaced). -/
theorem codimTwoRegularSliceTdrrmGoodAge_of_along {n : ℕ}
    (hconv : CodimTwoBadRowSliceConvergenceAlongStatement.{u} E n)
    (hcpt : CodimTwoBadRowRegularScaleCompactnessStatement.{u} E n)
    (hClaim : CodimTwoTdrrmQBoundStatementGen.{u} E n) :
    CodimTwoRegularSliceTdrrmGoodAgeStatementGen.{u} E n := by
  intro _ hdim Y X y δ htol hδ hsplit hst hss φ R C hRC
  obtain ⟨a, ha, hN⟩ := codimTwoBadRowRegularSliceNonempty_goodAge hdim Y X htol φ R C hRC
  refine ⟨a, ha, fun s hs => ?_⟩
  have hσ := sliceManifold_sigmaCompactSpace hRC.2.1 (-a) n
  obtain ⟨ψ, hψ, L, f, hf, hv, hfwd, hback⟩ := hconv hdim Y X htol φ R C hRC a ha s hs
  have hsψ : StrictMono (s ∘ ψ) := hs.comp hψ
  have hQ := codimTwoTdrrmQBound_of_workingAssumption hClaim workingAssumptionOne
  refine ⟨ψ, hψ, MetricFlow.SliceManifold R.flow (-a) n, inferInstance,
    inferInstance, inferInstance, inferInstance, hσ,
    MetricFlow.SliceManifold.metric R.flow (-a) n, L, hN, fun ρ hρ => ?_,
    fun χ hχ yinf q hy hq => ⟨?_, ?_⟩⟩
  · -- capture
    obtain ⟨K₀, hK₀, hK₀c⟩ := hcpt hdim Y X htol φ R C hRC a ha ρ hρ
    exact exists_compact_eventually_subset_image (M := fun i => (X (φ (s (ψ i)))).M)
      (fun i => {x | ENNReal.ofReal ρ ≤
          curvatureRadius (X (φ (s (ψ i)))).S x ((X (φ (s (ψ i)))).T - a) ∧
        (X (φ (s (ψ i)))).potential ((X (φ (s (ψ i)))).T - a) x ≤ ρ⁻¹}) L.chart
      (fun κ x z => LimitRowPointsConvergeWithin (Z := fun i => (X i).toLimitRow) C
        (s ∘ ψ ∘ κ) (fun _ => -a) x (sliceManifoldInclusion R.flow (-a) n z)) K₀ hK₀
      (fun κ hκ x hx => hK₀c (s ∘ ψ ∘ κ) (hsψ.comp hκ) x hx)
      (fun κ hκ x z h => by
        obtain ⟨zs, hzs, hev⟩ := hback κ hκ x z h
        exact ⟨zs, hzs, hev.mono fun _ h => h.2⟩)
  · -- the Claim
    exact hQ hdim Y X y δ htol hδ hsplit hst hss φ R C hRC a ha (s ∘ ψ) hsψ L
      (hfwd id strictMono_id) χ hχ yinf q hy hq
  · -- finite volume
    have ha0 : a ≠ 0 := (zero_lt_one.trans ha.1).ne'
    have hlimW : ∀ z, Tendsto (fun i => (X (φ (s (ψ (χ i))))).unitEntropy) atTop
        (𝓝 (f z - (q z + ∑ j, yinf j z ^ 2) / (4 * a))) := by
      intro z
      have h1 : Tendsto (fun i => (X (φ (s (ψ (χ i))))).potential
          ((X (φ (s (ψ (χ i))))).T - a) (L.chart (χ i) z)) atTop (𝓝 (f z)) :=
        (hf.tendsto_apply z).comp hχ.tendsto_atTop
      have h2 := hq.tendsto_apply z
      have h3 : ∀ j, Tendsto (fun i => y (φ (s (ψ (χ i)))) j ((X (φ (s (ψ (χ i))))).T + -a)
          (L.chart (χ i) z)) atTop (𝓝 (yinf j z)) := fun j =>
        (show L.FunctionLimit (fun i => y i j ((X i).T + -a)) χ (yinf j) from
          ⟨hy.1 j, hy.2 j⟩).tendsto_apply z
      have h5 : Tendsto (fun i => ∑ j, y (φ (s (ψ (χ i)))) j ((X (φ (s (ψ (χ i))))).T + -a)
          (L.chart (χ i) z) ^ 2) atTop (𝓝 (∑ j, yinf j z ^ 2)) :=
        tendsto_finsetSum _ fun j _ => (h3 j).pow 2
      have h4 := h1.sub ((h2.add h5).div_const (4 * a))
      have key : ∀ p r S W : ℝ, r = 4 * a * (p - W) - S → p - (r + S) / (4 * a) = W := by
        intro p r S W h
        rw [h]
        field_simp
        ring
      exact h4.congr fun i => key _ _ _ _ (CodimTwoBadRowGen.toLimitRow_radial_neg _ _ a _)
    obtain ⟨z₀⟩ := hN
    set w := f z₀ - (q z₀ + ∑ j, yinf j z₀ ^ 2) / (4 * a)
    have hw : ∀ z, f z - (q z + ∑ j, yinf j z ^ 2) / (4 * a) = w := fun z =>
      tendsto_nhds_unique (hlimW z) (hlimW z₀)
    have hP : 0 < (4 * Real.pi * a) ^ ((n : ℝ) / 2) :=
      Real.rpow_pos_of_pos (by have := ha.1; positivity) _
    have hpt : ∀ z, ENNReal.ofReal (Real.exp (-((4 * a)⁻¹ * (q z + ∑ j, yinf j z ^ 2)))) =
        ENNReal.ofReal (Real.exp w * (4 * Real.pi * a) ^ ((n : ℝ) / 2)) *
          badRowSliceDensity n a f z := by
      intro z
      rw [badRowSliceDensity, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have harg : -((4 * a)⁻¹ * (q z + ∑ j, yinf j z ^ 2)) = w + -f z := by
        rw [← hw z]
        field_simp
        ring
      rw [harg, Real.exp_add]
      field_simp [hP.ne']
    simp_rw [hpt]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv

/-- **The cone data at one good age over the Claim target at that age**: the gradient flows
are complete by `gradientFlowCompleteOfBallBound` (the proof of
`codimTwoRegularSliceConeDataAtAge_of_children` at the good age). -/
theorem codimTwoRegularSliceConeDataGoodAge_of_tdrrm {n : ℕ}
    (hA : CodimTwoRegularSliceTdrrmGoodAgeStatementGen.{u} E n) :
    CodimTwoRegularSliceConeDataGoodAgeStatementGen.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC
  obtain ⟨a, ha, hA'⟩ := hA hE Y X y δ htol hδ hsplit hst hss φ R C hRC
  refine ⟨a, ha, fun s hs => ?_⟩
  obtain ⟨ψ₁, hψ₁, N, _, _, _, _, _, g, L, hNe, hcap, hdata⟩ := hA' s hs
  refine ⟨ψ₁, hψ₁, N, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, g, L, hNe, hcap, fun χ hχ yinf q hy hq => ?_⟩
  obtain ⟨hball, hvol⟩ := hdata χ hχ yinf q hy hq
  refine ⟨?_, hvol⟩
  by_cases hn : n ≤ 1
  · exact ((X 0).not_finrank_le_one hE hn).elim
  have h2 : 2 ≤ n := by omega
  have hφ' : StrictMono fun i => φ (s (ψ₁ i)) := (hRC.1.comp hs).comp hψ₁
  have ht : -a < 0 := by linarith [ha.1]
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  obtain ⟨ψ₂, hψ₂, y₂, hy₂, hgram, hhess, -⟩ :=
    limitFromStrongSplitting (k := codimTwoSplitDim n) (by rw [hE]; exact h2) Y
      (fun i => (X i).toLimitRow) y htol hsplit _ (hφ'.comp hχ) (-a) ht n N g hE.symm
      (L.subseq hχ)
  have hy₂' : L.CoordinateLimit y (χ ∘ ψ₂) y₂ := hy₂
  have hyeq : yinf = y₂ := (hy.comp hψ₂).eq hy₂'
  subst hyeq
  obtain ⟨ψ₃, hψ₃, q₃, hq₃, henergy, hqhess⟩ :=
    codimTwoAlmostConeSliceAlong hE htol hδ hsplit hst hss hφ' ha L hχ hy
  have hqeq : q = q₃ := (hq.comp hψ₃).eq hq₃
  subst hqeq
  exact gradientFlowCompleteOfBallBound n N g yinf q hy.1 hq.1 hgram hhess henergy hqhess hball

/-- **The cone data at one good age over the Along convergence and `RowSplitLarge`** (the
counterpart of `codimTwoRegularSliceConeDataAtAge_of_alongForwardReach` without the forward
reach and the weak left identity). -/
theorem codimTwoRegularSliceConeDataGoodAge_of_along {n : ℕ}
    (hAlong : CodimTwoBadRowSliceConvergenceAlongStatement.{u} E n)
    (hlarge : CodimTwoTdrrmRowSplitLargeStatementGen.{u} E n) :
    CodimTwoRegularSliceConeDataGoodAgeStatementGen.{u} E n :=
  codimTwoRegularSliceConeDataGoodAge_of_tdrrm
    (codimTwoRegularSliceTdrrmGoodAge_of_along hAlong
      (codimTwoBadRowRegularScaleCompactness_of_children codimTwoBadRowRegularScaleSubconverge
        codimTwoBadRowRegularScaleLimitCompact)
      (codimTwoTdrrmQBoundGen_of_children
        (codimTwoTdrrmRowRadius_of_children codimTwoTdrrmRowEntropyFloor_ofRatio
          codimTwoTdrrmRowStatic_ofRatio (codimTwoTdrrmRowSplit_of_large hlarge))
        (codimTwoTdrrmBallCompact_of_children
          (codimTwoBadRowRegularScaleCompactness_of_children
            codimTwoBadRowRegularScaleSubconverge codimTwoBadRowRegularScaleLimitCompact)
          codimTwoBadRowSliceLimitUnique)))

end RicciFlow.Bamler.Structure
