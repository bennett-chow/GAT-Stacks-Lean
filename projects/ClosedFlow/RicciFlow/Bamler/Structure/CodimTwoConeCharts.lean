/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoConeFamily

/-! # The cone charts of Prop 16.1 over local cone charts

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_eps_reg_codim_2`,
lines 5915–5935, applying `Thm_limit_from_almost_cone` (lines 5742–5776) with `k = n - 1`,
`Δ = 1`. The frozen child `CodimTwoConeChartsStatementGen E n` of `CodimTwoConeFamily.lean`
is closed here (`codimTwoConeChartsGen_of_children`) over one named child:

* `CodimTwoConeLocalChartsStatementGen E n` (`Thm_limit_from_almost_cone` composed with the
  smooth convergence on `ℛ`): the same conclusion, except that each chart `ψᵢ` is only
  required, eventually on every compact subset `K` of the open half-space, to be smooth and
  jointly injective on an open neighbourhood of `K`. These are the maps "`ψᵢ` composed with
  the cone map" of the source, whose domains `Uᵢ` exhaust `ℛ` but need not contain the
  whole half-space.

Proved here: the source's "smooth compressions onto exhausting boxes". For each `m` a smooth
map `coneCompression k m` of `ℝ × ℝ^k` into a closed ball contained in `{s > 0}` is the
identity on a smaller open ball `coneBoxRadius m`; these balls eventually contain every
compact subset of `{s > 0}` (`exists_coneBox`). At row `i` and age `a` the chart is `ψᵢ`
composed with the compression of the largest level `m ≤ i` whose closed ball lies in a
domain of smoothness and joint injectivity (`CodimTwoConeLocalChartsGen.level`). On every
compact set the compressed charts eventually agree with `ψᵢ` near each point, which carries
over the injectivity, the `C^∞` convergences (`mapCPConvergenceOn_congr`) and the exhaustion.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## Congruence of `C^p` convergence -/

/-- `C^p` convergence on `K` only depends on the maps near the points of `K`, eventually. -/
theorem mapCPConvergenceOn_congr {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set V} {p : ℕ} {Φ Φ' : ℕ → V → F}
    {Φinf : V → F} (h : MapCPConvergenceOn K p Φ Φinf)
    (he : ∀ᶠ i in atTop, ∀ x ∈ K, Φ' i =ᶠ[𝓝 x] Φ i) :
    MapCPConvergenceOn K p Φ' Φinf := by
  intro ε hε
  obtain ⟨k0, hk0⟩ := h ε hε
  obtain ⟨k1, hk1⟩ := eventually_atTop.mp he
  refine ⟨max k0 k1, fun i hi r hr x hx => ?_⟩
  have hsub : (fun z => Φ' i z - Φinf z) =ᶠ[𝓝 x] fun z => Φ i z - Φinf z := by
    filter_upwards [hk1 i (le_of_max_le_right hi) x hx] with z hz
    rw [hz]
  have heq := (hsub.iteratedFDeriv ℝ r).eq_of_nhds
  unfold mapDerivNorm
  rw [heq]
  exact hk0 i (le_of_max_le_left hi) r hr x hx

/-! ## Compressions of the half-space -/

section Compression

variable {k : ℕ}

/-- The inner radius `m + 1` of the `m`-th box. -/
def coneBoxRadius (m : ℕ) : ℝ := m + 1

/-- The outer radius `r + 1/(4r)` of the `m`-th box, `r = coneBoxRadius m`. -/
def coneBoxOuter (m : ℕ) : ℝ := coneBoxRadius m + 1 / (4 * coneBoxRadius m)

/-- The centre `(r + 1/(2r), 0)` of the `m`-th box, `r = coneBoxRadius m`. -/
def coneBoxCentre (k m : ℕ) : ConeHalfModel k :=
  (coneBoxRadius m + 1 / (2 * coneBoxRadius m), 0)

theorem coneBoxRadius_pos (m : ℕ) : 0 < coneBoxRadius m := by
  unfold coneBoxRadius
  positivity

theorem coneBoxRadius_lt_outer (m : ℕ) : coneBoxRadius m < coneBoxOuter m := by
  have := coneBoxRadius_pos m
  unfold coneBoxOuter
  have : 0 < 1 / (4 * coneBoxRadius m) := by positivity
  linarith

/-- The closed outer ball of every box lies in the open half-space. -/
theorem coneBox_pos {m : ℕ} {z : ConeHalfModel k}
    (hz : z ∈ closedBall (coneBoxCentre k m) (coneBoxOuter m)) : 0 < z.1 := by
  have hr := coneBoxRadius_pos m
  have h0 := mem_closedBall.mp hz
  rw [Prod.dist_eq] at h0
  have h1 : dist z.1 (coneBoxCentre k m).1 ≤ coneBoxOuter m := (le_max_left _ _).trans h0
  rw [Real.dist_eq] at h1
  have h2 := (abs_le.mp h1).1
  simp only [coneBoxCentre, coneBoxOuter] at h2
  have h3 : 1 / (4 * coneBoxRadius m) < 1 / (2 * coneBoxRadius m) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have : 0 < 1 / (4 * coneBoxRadius m) := by positivity
  linarith

/-- Every compact subset of the open half-space lies in the inner balls of all late boxes. -/
theorem exists_coneBox {K : Set (ConeHalfModel k)} (hK : IsCompact K)
    (hKs : K ⊆ {z | 0 < z.1}) :
    ∃ M : ℕ, ∀ m, M ≤ m → K ⊆ ball (coneBoxCentre k m) (coneBoxRadius m) := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, fun _ _ => empty_subset _⟩
  obtain ⟨z0, hz0, hmin⟩ := hK.exists_isMinOn hne continuous_fst.continuousOn
  obtain ⟨B, hB⟩ := hK.isBounded.subset_closedBall 0
  have ha : 0 < z0.1 := hKs hz0
  refine ⟨⌈B + 1 / z0.1⌉₊, fun m hm z hz => ?_⟩
  have hBm : B + 1 / z0.1 ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast hm)
  have hzB : ‖z‖ ≤ B := by simpa using hB hz
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hzB
  have h1 : z.1 ≤ B := (le_abs_self _).trans ((norm_fst_le z).trans hzB)
  have h2 : ‖z.2‖ ≤ B := (norm_snd_le z).trans hzB
  have hza : z0.1 ≤ z.1 := hmin hz
  have hr := coneBoxRadius_pos m
  have hrm : coneBoxRadius m = m + 1 := rfl
  have hinv : 1 / z0.1 < coneBoxRadius m := by linarith
  have hinv' : 1 / coneBoxRadius m < z0.1 := by
    calc 1 / coneBoxRadius m < 1 / (1 / z0.1) :=
          one_div_lt_one_div_of_lt (by positivity) hinv
      _ = z0.1 := one_div_one_div _
  have hhalf : 1 / (2 * coneBoxRadius m) ≤ 1 / coneBoxRadius m :=
    one_div_le_one_div_of_le hr (by linarith)
  have hpos : 0 < 1 / (2 * coneBoxRadius m) := by positivity
  have hpos' : 0 < 1 / z0.1 := by positivity
  rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_sub_lt_iff]
  simp only [coneBoxCentre, dist_zero_right]
  refine ⟨⟨by linarith, by linarith⟩, by linarith⟩

/-- The bump function of the `m`-th box: `1` on the inner ball, supported in the outer one. -/
def coneBoxBump (k m : ℕ) : ContDiffBump (coneBoxCentre k m) where
  rIn := coneBoxRadius m
  rOut := coneBoxOuter m
  rIn_pos := coneBoxRadius_pos m
  rIn_lt_rOut := coneBoxRadius_lt_outer m

/-- The `m`-th compression `z ↦ c + θ(z) (z - c)` of `ℝ × ℝ^k` into the outer closed ball of
the `m`-th box, with `θ = coneBoxBump k m`. -/
def coneCompression (k m : ℕ) (z : ConeHalfModel k) : ConeHalfModel k :=
  coneBoxCentre k m + coneBoxBump k m z • (z - coneBoxCentre k m)

theorem coneCompression_contDiff (m : ℕ) : ContDiff ℝ ∞ (coneCompression k m) :=
  contDiff_const.add ((coneBoxBump k m).contDiff.smul (contDiff_id.sub contDiff_const))

theorem coneCompression_mem (m : ℕ) (z : ConeHalfModel k) :
    coneCompression k m z ∈ closedBall (coneBoxCentre k m) (coneBoxOuter m) := by
  rw [mem_closedBall, dist_eq_norm, coneCompression, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (coneBoxBump k m).nonneg]
  rcases lt_or_ge (dist z (coneBoxCentre k m)) (coneBoxOuter m) with h | h
  · rw [← dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg (coneBoxBump k m).le_one).trans h.le
  · rw [(coneBoxBump k m).zero_of_le_dist h, zero_mul]
    exact (coneBoxRadius_pos m).le.trans (coneBoxRadius_lt_outer m).le

theorem coneCompression_eq {m : ℕ} {z : ConeHalfModel k}
    (hz : z ∈ ball (coneBoxCentre k m) (coneBoxRadius m)) : coneCompression k m z = z := by
  rw [coneCompression, (coneBoxBump k m).one_of_mem_closedBall (ball_subset_closedBall hz),
    one_smul, add_sub_cancel]

theorem coneCompression_eventuallyEq {m : ℕ} {z : ConeHalfModel k}
    (hz : z ∈ ball (coneBoxCentre k m) (coneBoxRadius m)) :
    coneCompression k m =ᶠ[𝓝 z] id :=
  Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) fun _ hw => coneCompression_eq hw

/-- The metric coordinate expression only depends on the map near the base point. -/
theorem coneChartMetricCoord_eventuallyEq {E : Type uE} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {ψ ψ' : ConeHalfModel k → M} {q : ConeHalfModel k × ConeHalfModel k × ConeHalfModel k}
    (h : ψ =ᶠ[𝓝 q.1] ψ') : coneChartMetricCoord g ψ =ᶠ[𝓝 q] coneChartMetricCoord g ψ' := by
  have h3 := (continuous_fst.tendsto q).eventually h.eventuallyEq_nhds
  filter_upwards [h3] with q' hq'
  simp only [coneChartMetricCoord]
  rw [hq'.mfderiv_eq, hq'.eq_of_nhds]
  rfl

end Compression

/-! ## The local chart data -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Local cone charts along `σ ∘ subseq`**: the fields of `CodimTwoConeChartsGen`, except
that the charts are only required to be smooth and jointly injective, eventually, on an open
neighbourhood of each compact subset of the open half-space (`chart_local`). -/
structure CodimTwoConeLocalChartsGen {n : ℕ} {Y : ℝ} (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (σ : ℕ → ℕ) (W : ℝ) where
  /-- The further subsequence. -/
  subseq : ℕ → ℕ
  strictMono : StrictMono subseq
  /-- The `0`-dimensional link. -/
  Link : Type
  [fintype : Fintype Link]
  link_nonempty : Nonempty Link
  /-- The maps `ψᵢ ∘ cone` at age `a`. -/
  chart : ∀ i, ℝ → Link → ConeHalfModel (codimTwoSplitDim n) → (X (σ (subseq i))).M
  /-- Eventually smooth and jointly injective near every compact subset of `{s > 0}`. -/
  chart_local : ∀ a ∈ Ioo (1 : ℝ) 2,
    ∀ K : Set (ConeHalfModel (codimTwoSplitDim n)),
    IsCompact K → K ⊆ {z | 0 < z.1} → ∀ᶠ i in atTop,
      ∃ U : Set (ConeHalfModel (codimTwoSplitDim n)), IsOpen U ∧ K ⊆ U ∧
        (∀ b : Link, ContMDiffOn 𝓘(ℝ, ConeHalfModel (codimTwoSplitDim n)) 𝓘(ℝ, E) ∞
          (chart i a b) U) ∧
        InjOn (fun w : Link × ConeHalfModel (codimTwoSplitDim n) => chart i a w.1 w.2)
          (univ ×ˢ U)
  coordinate_converges : ∀ a ∈ Ioo (1 : ℝ) 2, ∀ (b : Link) (j : Fin (codimTwoSplitDim n)),
    MapCInfConvergenceOnCompacts {z | 0 < z.1}
      (fun i z => y (σ (subseq i)) j ((X (σ (subseq i))).T - a) (chart i a b z))
      (fun z => z.2 j)
  potential_converges : ∀ a ∈ Ioo (1 : ℝ) 2, ∀ b : Link,
    MapCInfConvergenceOnCompacts {z | 0 < z.1}
      (fun i z => (X (σ (subseq i))).potential ((X (σ (subseq i))).T - a) (chart i a b z))
      (fun z => W + (z.1 ^ 2 + ‖z.2‖ ^ 2) / (4 * a))
  metric_converges : ∀ a ∈ Ioo (1 : ℝ) 2, ∀ b : Link,
    ∀ K : Set (ConeHalfModel (codimTwoSplitDim n)), IsCompact K → K ⊆ {z | 0 < z.1} →
    ∀ p : ℕ, MapCPConvergenceOn
      (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)) p
      (fun i => coneChartMetricCoord
        ((X (σ (subseq i))).S.base.metric ((X (σ (subseq i))).T - a)) (chart i a b))
      (coneEuclideanMetricCoord (codimTwoSplitDim n))
  exhausts : ∀ a ∈ Ioo (1 : ℝ) 2, ∀ ρ : ℝ, 0 < ρ →
    ∃ K : Set (ConeHalfModel (codimTwoSplitDim n)),
      IsCompact K ∧ K ⊆ {z | 0 < z.1} ∧ ∀ᶠ i in atTop,
        (X (σ (subseq i))).coneGoodSet (y (σ (subseq i))) ((X (σ (subseq i))).T - a) ρ ⊆
          ⋃ b, chart i a b '' K

attribute [instance] CodimTwoConeLocalChartsGen.fintype

/-! ## The child -/

variable (E) in
/-- **Child (local cone charts; `Thm_limit_from_almost_cone`, lines 5742–5776, `k = n - 1`,
`Δ = 1`, used at lines 5915–5935).** The hypotheses of `CodimTwoConeChartsStatementGen`
give local cone charts along a further subsequence.

Mathematical content: along a subsequence of the `𝔽`-convergent bad rows, the potentials
`fᵢ`, the coordinates `yⁱ` and `qᵢ = 4τ(fᵢ - Wᵢ) - |yⁱ|²` converge locally smoothly on the
whole space-time regular part `ℛ` of the limit, through time-preserving diffeomorphisms
`ψᵢ : Uᵢ → Mᵢ × ℝ` from open sets `Uᵢ` exhausting `ℛ` (Paper II, Theorems 9.31 and 9.58;
`Thm_limit_from_almost_cone`, first assertion; one subsequence for all of `ℛ`, hence for
every age). The limit is the constant flow `(M'∞ × ℝ^{n-1}) × ℝ₋`, Ricci flat, with
`{q∞ > 0} ⊂ M'∞` a cone over a compact `0`-dimensional link `N` with
`g∞ = (d√q∞)² + q∞ g^N`, i.e. `N × ℝ₊` with `ds²`; `#N = 2 e^{W∞} > 0` (`eq_vol_link`), so
`N` is finite and nonempty. Selfsimilarity and staticity give
`f∞ = W∞ + (q∞ + |y∞|²)/(4a)` at time `-a` (the shrinker identity fixes the constant), and
`W∞ = lim Wᵢ`. The chart `chart i a b` is the slice `-a` of `ψᵢ` composed with the cone map
`(b, s, y) ↦ (b, s) ∈ N × ℝ₊ ≅ {q∞ > 0}`, `y∞ = y`; on a compact `K ⊂ {s > 0}` its image
is a compact subset of `ℛ_{-a}`, eventually inside `Uᵢ`, where `ψᵢ` is a smooth embedding.
Controlled row points (`r_Rm ≥ ρ`, `fᵢ ≤ ρ⁻¹`, `qᵢ ≥ ρ`) subconverge to points of `ℛ_{-a}`
with `r_Rm ≥ ρ`, `q∞ ≥ ρ`, `f∞ ≤ ρ⁻¹`, a compact subset of the cone part
(`s ≥ √ρ`, `s² + |y|² ≤ 4a(ρ⁻¹ - W∞)`), which gives the exhaustion by contradiction.

Refutation notes. Quantifiers: the subsequence precedes the age, as in the source ("after
passing to a subsequence … locally smoothly on `ℛ`"); the slice-wise
`LimitFromStrongSplittingStatement` does not supply this. The link is nonempty by
`eq_vol_link`. `exhausts` asks for one compact `K` per age and `ρ`, and `chart_local` for
injectivity only on compact sets: these are compatible. -/
def CodimTwoConeLocalChartsStatementGen (n : ℕ) : Prop :=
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
      ∀ s : ℕ → ℕ, StrictMono s → ∀ W : ℝ,
        Tendsto (fun i => (X (φ (s i))).unitEntropy) atTop (𝓝 W) →
        Nonempty (CodimTwoConeLocalChartsGen X y (fun i => φ (s i)) W)

/-! ## Compressing the local charts -/

namespace CodimTwoConeLocalChartsGen

variable {n : ℕ} {Y : ℝ} {X : ℕ → CodimTwoBadRowGen.{u} E n Y}
  {y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ} {σ : ℕ → ℕ} {W : ℝ}

/-- Row `i` at age `a` is good at level `m`: the charts are smooth and jointly injective on
an open neighbourhood of the outer closed ball of the `m`-th box. -/
def Good (G : CodimTwoConeLocalChartsGen X y σ W) (i : ℕ) (a : ℝ) (m : ℕ) : Prop :=
  ∃ U : Set (ConeHalfModel (codimTwoSplitDim n)), IsOpen U ∧
    closedBall (coneBoxCentre (codimTwoSplitDim n) m) (coneBoxOuter m) ⊆ U ∧
    (∀ b : G.Link, ContMDiffOn 𝓘(ℝ, ConeHalfModel (codimTwoSplitDim n)) 𝓘(ℝ, E) ∞
      (G.chart i a b) U) ∧
    InjOn (fun w : G.Link × ConeHalfModel (codimTwoSplitDim n) => G.chart i a w.1 w.2)
      (univ ×ˢ U)

open Classical in
/-- The largest good level `m ≤ i` of row `i` at age `a` (`0` if there is none). -/
def level (G : CodimTwoConeLocalChartsGen X y σ W) (i : ℕ) (a : ℝ) : ℕ :=
  Nat.findGreatest (G.Good i a) i

open Classical in
/-- The compressed chart: `ψᵢ` after the compression of the level of row `i`, or the
constant map at the pole if that level is not good. -/
def fullChart (G : CodimTwoConeLocalChartsGen X y σ W) (i : ℕ) (a : ℝ) (b : G.Link) :
    ConeHalfModel (codimTwoSplitDim n) → (X (σ (G.subseq i))).M :=
  if G.Good i a (G.level i a) then
    G.chart i a b ∘ coneCompression (codimTwoSplitDim n) (G.level i a)
  else fun _ => (X (σ (G.subseq i))).p

theorem eventually_good (G : CodimTwoConeLocalChartsGen X y σ W) {a : ℝ}
    (ha : a ∈ Ioo (1 : ℝ) 2) (M : ℕ) :
    ∀ᶠ i in atTop, M ≤ G.level i a ∧ G.Good i a (G.level i a) := by
  classical
  have hK : IsCompact (closedBall (coneBoxCentre (codimTwoSplitDim n) M) (coneBoxOuter M)) :=
    isCompact_closedBall _ _
  filter_upwards [G.chart_local a ha _ hK (fun z hz => coneBox_pos hz),
    eventually_ge_atTop M] with i hi hiM
  have hg : G.Good i a M := hi
  exact ⟨Nat.le_findGreatest hiM hg, Nat.findGreatest_spec hiM hg⟩

/-- On a compact subset of `{s > 0}` the compressed charts eventually agree with the
local charts near every point, and are jointly injective. -/
theorem eventually_fullChart_eq (G : CodimTwoConeLocalChartsGen X y σ W) {a : ℝ}
    (ha : a ∈ Ioo (1 : ℝ) 2) {K : Set (ConeHalfModel (codimTwoSplitDim n))}
    (hK : IsCompact K) (hKs : K ⊆ {z | 0 < z.1}) :
    ∀ᶠ i in atTop, (∀ b, ∀ z ∈ K, G.fullChart i a b =ᶠ[𝓝 z] G.chart i a b) ∧
      InjOn (fun w : G.Link × ConeHalfModel (codimTwoSplitDim n) => G.chart i a w.1 w.2)
        (univ ×ˢ K) := by
  obtain ⟨M, hM⟩ := exists_coneBox hK hKs
  filter_upwards [G.eventually_good ha M] with i hi
  obtain ⟨hMi, hgood⟩ := hi
  have hKm := hM _ hMi
  refine ⟨fun b z hz => ?_, ?_⟩
  · simp only [fullChart, hgood, ↓reduceIte]
    exact (coneCompression_eventuallyEq (hKm hz)).fun_comp (G.chart i a b)
  · obtain ⟨U, -, hU, -, hinj⟩ := hgood
    exact hinj.mono (prod_mono le_rfl (hKm.trans (ball_subset_closedBall.trans
      ((closedBall_subset_closedBall (coneBoxRadius_lt_outer _).le).trans hU))))

theorem fullChart_smooth (G : CodimTwoConeLocalChartsGen X y σ W) (i : ℕ) (a : ℝ)
    (b : G.Link) :
    ContMDiffOn 𝓘(ℝ, ConeHalfModel (codimTwoSplitDim n)) 𝓘(ℝ, E) ∞ (G.fullChart i a b)
      {z | 0 < z.1} := by
  unfold fullChart
  split_ifs with h
  · obtain ⟨U, -, hU, hsm, -⟩ := h
    exact ((hsm b).mono hU).comp (coneCompression_contDiff _).contMDiff.contMDiffOn
      fun z _ => coneCompression_mem _ z
  · exact contMDiffOn_const

/-- **The compressed charts are cone charts.** -/
def toChartsGen (G : CodimTwoConeLocalChartsGen X y σ W) : CodimTwoConeChartsGen X y σ W where
  subseq := G.subseq
  strictMono := G.strictMono
  Link := G.Link
  fintype := G.fintype
  link_nonempty := G.link_nonempty
  chart := G.fullChart
  chart_smooth := G.fullChart_smooth
  chart_injOn a ha K hK hKs := by
    filter_upwards [G.eventually_fullChart_eq ha hK hKs] with i hi
    exact hi.2.congr fun w hw => ((hi.1 w.1 w.2 hw.2).eq_of_nhds).symm
  coordinate_converges a ha b j K hK hKs p := by
    refine mapCPConvergenceOn_congr (G.coordinate_converges a ha b j K hK hKs p) ?_
    filter_upwards [G.eventually_fullChart_eq ha hK hKs] with i hi z hz
    exact (hi.1 b z hz).fun_comp _
  potential_converges a ha b K hK hKs p := by
    refine mapCPConvergenceOn_congr (G.potential_converges a ha b K hK hKs p) ?_
    filter_upwards [G.eventually_fullChart_eq ha hK hKs] with i hi z hz
    exact (hi.1 b z hz).fun_comp _
  metric_converges a ha b K hK hKs p := by
    refine mapCPConvergenceOn_congr (G.metric_converges a ha b K hK hKs p) ?_
    filter_upwards [G.eventually_fullChart_eq ha hK hKs] with i hi q hq
    exact coneChartMetricCoord_eventuallyEq _ (hi.1 b q.1 hq.1)
  exhausts a ha ρ hρ := by
    obtain ⟨K, hK, hKs, hev⟩ := G.exhausts a ha ρ hρ
    refine ⟨K, hK, hKs, ?_⟩
    filter_upwards [hev, G.eventually_fullChart_eq ha hK hKs] with i h1 h2
    exact h1.trans (iUnion_mono fun b =>
      (image_congr fun z hz => ((h2.1 b z hz).eq_of_nhds).symm).subset)

end CodimTwoConeLocalChartsGen

/-! ## The glue -/

/-- **The cone charts (lines 5915–5935) over the local cone charts.** -/
theorem codimTwoConeChartsGen_of_children {n : ℕ}
    (hLocal : CodimTwoConeLocalChartsStatementGen.{u} E n) :
    CodimTwoConeChartsStatementGen.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs W hW
  obtain ⟨G⟩ := hLocal hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs W hW
  exact ⟨G.toChartsGen⟩

end RicciFlow.Bamler.Structure
