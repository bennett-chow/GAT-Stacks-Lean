/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoConeCharts
import RicciFlow.Bamler.Entropy.NashBasepoint
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Bilinear

/-! # The local cone charts of Prop 16.1 over radial cone charts

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Thm_limit_from_almost_cone`
(lines 5742–5776, `eq_qi_def`) applied in the proof of `Prop_eps_reg_codim_2` with
`k = n - 1`, `Δ = 1` (lines 5915–5935, `eq_def_q_i_codim_2`).

The frozen child `CodimTwoConeLocalChartsStatementGen E n` of `CodimTwoConeCharts.lean` is
closed here (`codimTwoConeLocalChartsGen_of_radial`) over one named child:

* `CodimTwoConeRadialChartsStatementGen E n`: the same charts, but with the source's
  `qᵢ = 4τ(fᵢ - Wᵢ) - Σ (yʲᵢ)²` in place of the potential: `qᵢ ∘ ψᵢ → s²` in `C^∞` on
  compact subsets of `{s > 0}` (the cone coordinate is `s = √q∞`). It does not involve the
  entropy limit `W`.

Proved here: by the definition of `qᵢ`, `fᵢ = Wᵢ + (qᵢ + Σ (yʲᵢ)²)/(4a)` at time `Tᵢ - a`;
with `Wᵢ → W`, `yʲᵢ ∘ ψᵢ → yʲ` and `qᵢ ∘ ψᵢ → s²`, and the smoothness of `fᵢ`, `yᵢ` and
`ψᵢ` near each compact set, the potentials converge to `W + (s² + |y|²)/(4a)`
(`CodimTwoConeRadialChartsGen.potential_converges`). The algebra of `C^p` convergence is
proved for eventually locally smooth maps (`mapCPConvergenceOn_affine_sumSq`).

For `n ≤ 1` the statement holds outright: there are no bad rows
(`codimTwoConeLocalChartsGen_of_le_one`).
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

/-! ## Algebra of `C^p` convergence for locally smooth maps -/

section Algebra

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Set V} {p : ℕ}

/-- Convergent constants converge in `C^p`. -/
theorem mapCPConvergenceOn_const_seq {c : ℕ → ℝ} {c₀ : ℝ} (hc : Tendsto c atTop (𝓝 c₀)) :
    MapCPConvergenceOn K p (fun i (_ : V) => c i) (fun _ => c₀) := by
  intro ε hε
  obtain ⟨k0, hk0⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hc ε hε)
  refine ⟨k0, fun k hk r _ x _ => ?_⟩
  unfold mapDerivNorm
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [norm_iteratedFDeriv_zero, ← dist_eq_norm]
    exact (hk0 k hk).le
  · rw [iteratedFDeriv_const_of_ne hr.ne' (c k - c₀)]
    simp only [Pi.zero_apply, norm_zero]
    exact hε.le

/-- Sums of `C^p`-convergent maps, eventually `C^p` at the points of `K`, converge. -/
theorem mapCPConvergenceOn_add_of_contDiffAt {f g : ℕ → V → ℝ} {f₀ g₀ : V → ℝ}
    (hf : MapCPConvergenceOn K p f f₀) (hg : MapCPConvergenceOn K p g g₀)
    (hf₀ : ∀ x ∈ K, ContDiffAt ℝ p f₀ x) (hg₀ : ∀ x ∈ K, ContDiffAt ℝ p g₀ x)
    (hfg : ∀ᶠ i in atTop, ∀ x ∈ K, ContDiffAt ℝ p (f i) x ∧ ContDiffAt ℝ p (g i) x) :
    MapCPConvergenceOn K p (fun i x => f i x + g i x) (fun x => f₀ x + g₀ x) := by
  intro ε hε
  obtain ⟨k1, hk1⟩ := hf (ε / 2) (by positivity)
  obtain ⟨k2, hk2⟩ := hg (ε / 2) (by positivity)
  obtain ⟨k3, hk3⟩ := eventually_atTop.mp hfg
  refine ⟨max (max k1 k2) k3, fun k hk r hr x hx => ?_⟩
  have hk1' : k1 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
  have hk2' : k2 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
  have hk3' : k3 ≤ k := le_trans (le_max_right _ _) hk
  obtain ⟨hfk, hgk⟩ := hk3 k hk3' x hx
  have hrp : (r : WithTop ℕ∞) ≤ p := by exact_mod_cast hr
  have hsplit : (fun y => (f k y + g k y) - (f₀ y + g₀ y)) =
      (fun y => f k y - f₀ y) + (fun y => g k y - g₀ y) := by
    funext y
    simp only [Pi.add_apply]
    ring
  change ‖iteratedFDeriv ℝ r (fun y => (f k y + g k y) - (f₀ y + g₀ y)) x‖ ≤ ε
  rw [hsplit, iteratedFDeriv_add_apply ((hfk.sub (hf₀ x hx)).of_le hrp)
    ((hgk.sub (hg₀ x hx)).of_le hrp)]
  calc _ ≤ ‖iteratedFDeriv ℝ r (fun y => f k y - f₀ y) x‖ +
        ‖iteratedFDeriv ℝ r (fun y => g k y - g₀ y) x‖ := norm_add_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add (hk1 k hk1' r hr x hx) (hk2 k hk2' r hr x hx)
    _ = ε := by ring

/-- Finite sums of `C^p`-convergent maps, eventually `C^p` on `K`, converge. -/
theorem mapCPConvergenceOn_sum_of_contDiffAt {ι : Type*} (s : Finset ι)
    {f : ι → ℕ → V → ℝ} {f₀ : ι → V → ℝ}
    (hf : ∀ j, MapCPConvergenceOn K p (f j) (f₀ j))
    (hf₀ : ∀ j, ∀ x ∈ K, ContDiffAt ℝ p (f₀ j) x)
    (hfc : ∀ᶠ i in atTop, ∀ x ∈ K, ∀ j, ContDiffAt ℝ p (f j i) x) :
    MapCPConvergenceOn K p (fun i x => ∑ j ∈ s, f j i x) (fun x => ∑ j ∈ s, f₀ j x) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa using mapCPConvergenceOn_const_seq (V := V) (K := K) (p := p)
      (tendsto_const_nhds (x := (0 : ℝ)))
  | insert a t hat ih =>
    simp only [Finset.sum_insert hat]
    refine mapCPConvergenceOn_add_of_contDiffAt (hf a) ih (hf₀ a)
      (fun x hx => ContDiffAt.sum fun j _ => hf₀ j x hx) ?_
    filter_upwards [hfc] with i hi x hx
    exact ⟨hi x hx a, ContDiffAt.sum fun j _ => hi x hx j⟩

/-- Products of `C^p`-convergent maps, eventually `C^p` on compact `K`, converge. -/
theorem mapCPConvergenceOn_mul_of_contDiffAt (hK : IsCompact K) {f g : ℕ → V → ℝ}
    {f₀ g₀ : V → ℝ} (hf : MapCPConvergenceOn K p f f₀) (hg : MapCPConvergenceOn K p g g₀)
    (hf₀ : ∀ x ∈ K, ContDiffAt ℝ p f₀ x) (hg₀ : ∀ x ∈ K, ContDiffAt ℝ p g₀ x)
    (hfc : ∀ᶠ i in atTop, ∀ x ∈ K, ContDiffAt ℝ p (f i) x)
    (hgc : ∀ᶠ i in atTop, ∀ x ∈ K, ContDiffAt ℝ p (g i) x) :
    MapCPConvergenceOn K p (fun i x => f i x * g i x) (fun x => f₀ x * g₀ x) := by
  have h := MapCPConvergenceOn.bilinear (ContinuousLinearMap.mul ℝ ℝ) hK hf hg hf₀ hg₀ hfc hgc
  simpa only [ContinuousLinearMap.mul_apply'] using h

/-- `cᵢ + κ (Qᵢ + Σⱼ (Yʲᵢ)²) → c + κ (Q + Σⱼ (Yʲ)²)` in `C^p` on compact `K`, for eventually
locally `C^p` maps `Qᵢ`, `Yʲᵢ` converging in `C^p` to `C^p` limits, and `cᵢ → c`. -/
theorem mapCPConvergenceOn_affine_sumSq (hK : IsCompact K) {ι : Type*} [Fintype ι]
    {c : ℕ → ℝ} {c₀ κ : ℝ} (hc : Tendsto c atTop (𝓝 c₀))
    {Q : ℕ → V → ℝ} {Q₀ : V → ℝ} {Yf : ι → ℕ → V → ℝ} {Y₀ : ι → V → ℝ}
    (hQ : MapCPConvergenceOn K p Q Q₀) (hY : ∀ j, MapCPConvergenceOn K p (Yf j) (Y₀ j))
    (hQ₀ : ∀ x ∈ K, ContDiffAt ℝ p Q₀ x) (hY₀ : ∀ j, ∀ x ∈ K, ContDiffAt ℝ p (Y₀ j) x)
    (hsm : ∀ᶠ i in atTop, ∀ x ∈ K, ContDiffAt ℝ p (Q i) x ∧ ∀ j, ContDiffAt ℝ p (Yf j i) x) :
    MapCPConvergenceOn K p (fun i x => c i + κ * (Q i x + ∑ j, Yf j i x * Yf j i x))
      (fun x => c₀ + κ * (Q₀ x + ∑ j, Y₀ j x * Y₀ j x)) := by
  have hY2 : ∀ j, MapCPConvergenceOn K p (fun i x => Yf j i x * Yf j i x)
      (fun x => Y₀ j x * Y₀ j x) := fun j =>
    mapCPConvergenceOn_mul_of_contDiffAt hK (hY j) (hY j) (hY₀ j) (hY₀ j)
      (hsm.mono fun _ hi x hx => (hi x hx).2 j) (hsm.mono fun _ hi x hx => (hi x hx).2 j)
  have hY2₀ : ∀ j, ∀ x ∈ K, ContDiffAt ℝ p (fun x => Y₀ j x * Y₀ j x) x :=
    fun j x hx => (hY₀ j x hx).mul (hY₀ j x hx)
  have hS := mapCPConvergenceOn_sum_of_contDiffAt Finset.univ hY2 hY2₀
    (hsm.mono fun _ hi x hx j => ((hi x hx).2 j).mul ((hi x hx).2 j))
  have hS₀ : ∀ x ∈ K, ContDiffAt ℝ p (fun x => ∑ j, Y₀ j x * Y₀ j x) x :=
    fun x hx => ContDiffAt.sum fun j _ => hY2₀ j x hx
  have hSi : ∀ᶠ i in atTop, ∀ x ∈ K,
      ContDiffAt ℝ p (fun x => Q i x + ∑ j, Yf j i x * Yf j i x) x :=
    hsm.mono fun _ hi x hx => (hi x hx).1.add
      (ContDiffAt.sum fun j _ => ((hi x hx).2 j).mul ((hi x hx).2 j))
  have hQS := mapCPConvergenceOn_add_of_contDiffAt hQ hS hQ₀ hS₀
    (hsm.mono fun _ hi x hx => ⟨(hi x hx).1,
      ContDiffAt.sum fun j _ => ((hi x hx).2 j).mul ((hi x hx).2 j)⟩)
  have hQS₀ : ∀ x ∈ K, ContDiffAt ℝ p (fun x => Q₀ x + ∑ j, Y₀ j x * Y₀ j x) x :=
    fun x hx => (hQ₀ x hx).add (hS₀ x hx)
  have hκ := mapCPConvergenceOn_mul_of_contDiffAt hK
    (mapCPConvergenceOn_const_seq (V := V) (K := K) (p := p) (tendsto_const_nhds (x := κ)))
    hQS (fun _ _ => contDiffAt_const) hQS₀ (Eventually.of_forall fun _ _ _ => contDiffAt_const)
    hSi
  exact mapCPConvergenceOn_add_of_contDiffAt (mapCPConvergenceOn_const_seq hc) hκ
    (fun _ _ => contDiffAt_const) (fun x hx => contDiffAt_const.mul (hQS₀ x hx))
    (hSi.mono fun _ hi x hx => ⟨contDiffAt_const, contDiffAt_const.mul (hi x hx)⟩)

end Algebra

/-! ## The radial chart data and the child -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Radial cone charts along `σ ∘ subseq`**: the fields of `CodimTwoConeLocalChartsGen`,
with the convergence `qᵢ ∘ ψᵢ → s²` of the source's `qᵢ = 4τ(fᵢ - Wᵢ) - Σ (yʲᵢ)²`
(`CodimTwoBadRowGen.radial`) in place of the convergence of the potentials. -/
structure CodimTwoConeRadialChartsGen {n : ℕ} {Y : ℝ} (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (σ : ℕ → ℕ) where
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
  /-- `qᵢ ∘ ψᵢ → s²`: the cone coordinate is `s = √q∞`. -/
  radial_converges : ∀ a ∈ Ioo (1 : ℝ) 2, ∀ b : Link,
    MapCInfConvergenceOnCompacts {z | 0 < z.1}
      (fun i z => (X (σ (subseq i))).radial (y (σ (subseq i))) ((X (σ (subseq i))).T - a)
        (chart i a b z))
      (fun z => z.1 ^ 2)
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

attribute [instance] CodimTwoConeRadialChartsGen.fintype

variable (E) in
/-- **Child (radial cone charts; `Thm_limit_from_almost_cone`, lines 5742–5776, `k = n - 1`,
`Δ = 1`, used at lines 5915–5935).** The hypotheses of `CodimTwoConeLocalChartsStatementGen`,
without the entropy limit, give radial cone charts along a further subsequence.

Mathematical content: along a further subsequence `yⁱ → y∞`, `fᵢ → f∞` and
`qᵢ = 4τ(fᵢ - Wᵢ) - Σ (yʲᵢ)² → q∞` locally smoothly on the regular part `ℛ` through the
time-preserving diffeomorphisms `ψᵢ : Uᵢ → Mᵢ × ℝ` of Paper II, Theorems 9.31 and 9.58
(`Thm_limit_from_almost_cone`, first assertion; `Wᵢ ∈ [-Y, 0]` has a convergent
subsequence). The limit is `(M'∞ × ℝ^{n-1}) × ℝ₋` with `{q∞ > 0} ⊂ M'∞` the cone over a
compact `0`-dimensional link `N` and `g∞ = (d√q∞)² + q∞ g^N`, i.e. `N × ℝ₊` with `ds²`,
`s = √q∞`; `#N = 2e^{W∞} > 0` (`eq_vol_link`). The chart `chart i a b` is the slice `-a` of
`ψᵢ` composed with `(b, s, y) ↦ (b, s) ∈ N × ℝ₊ ≅ {q∞ > 0}`, `y∞ = y`, so `q∞ ∘ chart = s²`
by the definition of `s`; on a compact `K ⊂ {s > 0}` its image is a compact subset of
`ℛ_{-a}`, eventually inside `Uᵢ`. Controlled row points subconverge to points of `ℛ_{-a}`
with `q∞ ≥ ρ` and bounded `f∞`, a compact subset of the cone part.

Compared with `CodimTwoConeLocalChartsStatementGen`, the identity `f∞ = W∞ + (q∞ + |y∞|²)/(4a)`
is not asked for: it is the definition of `q∞` together with `Wᵢ → W∞`, and is proved in
`CodimTwoConeRadialChartsGen.potential_converges`. -/
def CodimTwoConeRadialChartsStatementGen (n : ℕ) : Prop :=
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
      ∀ s : ℕ → ℕ, StrictMono s →
        Nonempty (CodimTwoConeRadialChartsGen X y (fun i => φ (s i)))

/-! ## The potentials from the radial functions -/

namespace CodimTwoConeRadialChartsGen

variable {n : ℕ} {Y : ℝ} {X : ℕ → CodimTwoBadRowGen.{u} E n Y}
  {y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ} {σ : ℕ → ℕ}

/-- **The potentials converge**: `fᵢ ∘ ψᵢ → W + (s² + |y|²)/(4a)` from `qᵢ ∘ ψᵢ → s²`,
`yᵢ ∘ ψᵢ → y` and `Wᵢ → W`, since `fᵢ = Wᵢ + (qᵢ + Σ (yʲᵢ)²)/(4a)` at time `Tᵢ - a`. -/
theorem potential_converges (G : CodimTwoConeRadialChartsGen X y σ) (hσ : StrictMono σ)
    (htol : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0))
    (hsplit : ∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) {W : ℝ}
    (hW : Tendsto (fun i => (X (σ i)).unitEntropy) atTop (𝓝 W)) :
    ∀ a ∈ Ioo (1 : ℝ) 2, ∀ b : G.Link, MapCInfConvergenceOnCompacts {z | 0 < z.1}
      (fun i z => (X (σ (G.subseq i))).potential ((X (σ (G.subseq i))).T - a)
        (G.chart i a b z))
      (fun z => W + (z.1 ^ 2 + ‖z.2‖ ^ 2) / (4 * a)) := by
  intro a ha b K hK hKs p
  have hτm : StrictMono fun i => σ (G.subseq i) := hσ.comp G.strictMono
  have htolτ : Tendsto (fun i => (X (σ (G.subseq i))).tolerance) atTop (𝓝 0) :=
    htol.comp hτm.tendsto_atTop
  have hWτ : Tendsto (fun i => (X (σ (G.subseq i))).unitEntropy) atTop (𝓝 W) :=
    hW.comp G.strictMono.tendsto_atTop
  have h4a : (4 * a) ≠ 0 := by linarith [ha.1]
  have hid : (fun i z => (X (σ (G.subseq i))).potential ((X (σ (G.subseq i))).T - a)
        (G.chart i a b z)) =
      fun i z => (X (σ (G.subseq i))).unitEntropy + (1 / (4 * a)) *
        ((X (σ (G.subseq i))).radial (y (σ (G.subseq i))) ((X (σ (G.subseq i))).T - a)
          (G.chart i a b z) +
        ∑ j, y (σ (G.subseq i)) j ((X (σ (G.subseq i))).T - a) (G.chart i a b z) *
          y (σ (G.subseq i)) j ((X (σ (G.subseq i))).T - a) (G.chart i a b z)) := by
    funext i z
    simp only [CodimTwoBadRowGen.radial, sub_sub_cancel, sq]
    rw [sub_add_cancel, ← mul_assoc, one_div_mul_cancel h4a, one_mul, add_sub_cancel]
  have hlim : (fun z : ConeHalfModel (codimTwoSplitDim n) =>
        W + (z.1 ^ 2 + ‖z.2‖ ^ 2) / (4 * a)) =
      fun z => W + (1 / (4 * a)) * (z.1 ^ 2 + ∑ j, z.2 j * z.2 j) := by
    funext z
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [sq]
    ring
  rw [hid, hlim]
  refine mapCPConvergenceOn_affine_sumSq hK hWτ (κ := 1 / (4 * a))
    (Q := fun i z => (X (σ (G.subseq i))).radial (y (σ (G.subseq i)))
      ((X (σ (G.subseq i))).T - a) (G.chart i a b z))
    (Q₀ := fun z => z.1 ^ 2)
    (Yf := fun j i z => y (σ (G.subseq i)) j ((X (σ (G.subseq i))).T - a) (G.chart i a b z))
    (Y₀ := fun j z => z.2 j)
    (G.radial_converges a ha b K hK hKs p) (fun j => G.coordinate_converges a ha b j K hK hKs p)
    (fun _ _ => (contDiff_fst.pow 2).contDiffAt)
    (fun j _ _ => (show ContDiff ℝ p fun z : ConeHalfModel (codimTwoSplitDim n) => z.2 j from
      ContDiff.comp (contDiff_piLp_apply (p := 2)) contDiff_snd).contDiffAt) ?_
  have htolev : ∀ᶠ i in atTop, (X (σ (G.subseq i))).tolerance ≤ 1 / 2 :=
    htolτ.eventually (ge_mem_nhds (by norm_num))
  filter_upwards [G.chart_local a ha K hK hKs, htolev] with i hi hti
  obtain ⟨U, hU, hKU, hsm, -⟩ := hi
  intro x hx
  have hxU : U ∈ 𝓝 x := hU.mem_nhds (hKU hx)
  have htm := (X (σ (G.subseq i))).tolerance_mem
  have h2 : (2 : ℝ) ≤ (X (σ (G.subseq i))).tolerance⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) htm.1]
    linarith
  have hband : (X (σ (G.subseq i))).T - a ∈
      Icc (splittingStart (X (σ (G.subseq i))).T (X (σ (G.subseq i))).tolerance 1)
        (splittingEnd (X (σ (G.subseq i))).T (X (σ (G.subseq i))).tolerance 1) := by
    simp only [splittingStart, splittingEnd, one_pow, mul_one, mem_Icc]
    constructor <;> linarith [ha.1, ha.2, htm.2]
  have hp : ((p : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have hYsm : ∀ j, ContDiffAt ℝ p
      (fun z => y (σ (G.subseq i)) j ((X (σ (G.subseq i))).T - a) (G.chart i a b z)) x := by
    intro j
    have h1 := splitting_component_contMDiff ((hsplit (σ (G.subseq i))).smooth j) hband
    have h3 := h1.comp_contMDiffOn (hsm b)
    exact ((contMDiffOn_iff_contDiffOn.mp h3).contDiffAt hxU).of_le hp
  have hf : ContDiffAt ℝ p (fun z => (X (σ (G.subseq i))).potential
      ((X (σ (G.subseq i))).T - a) (G.chart i a b z)) x := by
    have h1 := kernelPotential_contMDiff (X (σ (G.subseq i))).toLimitRow.heatKernel hband.1
      (sub_lt_self _ (by linarith [ha.1] : (0 : ℝ) < a)) le_rfl (X (σ (G.subseq i))).p
    have h3 := h1.comp_contMDiffOn (hsm b)
    exact ((contMDiffOn_iff_contDiffOn.mp h3).contDiffAt hxU).of_le hp
  refine ⟨?_, hYsm⟩
  exact (contDiffAt_const.mul (hf.sub contDiffAt_const)).sub
    (ContDiffAt.sum fun j _ => (hYsm j).pow 2)

/-- **Radial charts are local cone charts**, for any limit `W` of the unit entropies. -/
def toLocalChartsGen (G : CodimTwoConeRadialChartsGen X y σ) (hσ : StrictMono σ)
    (htol : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0))
    (hsplit : ∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) {W : ℝ}
    (hW : Tendsto (fun i => (X (σ i)).unitEntropy) atTop (𝓝 W)) :
    CodimTwoConeLocalChartsGen X y σ W where
  subseq := G.subseq
  strictMono := G.strictMono
  Link := G.Link
  fintype := G.fintype
  link_nonempty := G.link_nonempty
  chart := G.chart
  chart_local := G.chart_local
  coordinate_converges := G.coordinate_converges
  potential_converges := G.potential_converges hσ htol hsplit hW
  metric_converges := G.metric_converges
  exhausts := G.exhausts

end CodimTwoConeRadialChartsGen

/-! ## The glue -/

/-- **The local cone charts (lines 5742–5776, 5915–5935) over the radial cone charts.** -/
theorem codimTwoConeLocalChartsGen_of_radial {n : ℕ}
    (hRad : CodimTwoConeRadialChartsStatementGen.{u} E n) :
    CodimTwoConeLocalChartsStatementGen.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs W hW
  obtain ⟨G⟩ := hRad hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs
  exact ⟨G.toLocalChartsGen (hRC.1.comp hs) htol hsplit hW⟩

/-- **Dimension at most one**: there are no bad rows, so the statement holds outright. -/
theorem codimTwoConeLocalChartsGen_of_le_one {n : ℕ} (hn : n ≤ 1) :
    CodimTwoConeLocalChartsStatementGen.{u} E n := by
  intro _ hE Y X
  exact ((X 0).not_finrank_le_one hE hn).elim

end RicciFlow.Bamler.Structure
