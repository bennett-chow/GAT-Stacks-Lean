/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabChartRadialBandProof

/-! # (Q2): the row radial functions converge along a further subsequence (J663)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `eq_qi_def` at `i = ∞`, l.5748; proof of
`Lem_weak_bckwds_pseudo`, l.7186–7199. Bamler II Theorem 9.31.

J655's (Q2) `WeakBckwdsDevSlabChartRadialSubseqLimitStatement` asks, below every subsequence `κ`,
for a further one `κ'` and a continuous `Q` on the chart carrier such that along every further
`κ ∘ κ' ∘ κ''` the row radial values `qᵢ = 4(Tᵢ - sᵢ)(fᵢ - Wᵢ) - Σⱼ yᵢⱼ²` at points converging
within `Cr` to `c(x, s∞)` converge to `Q x`. The three pieces of `qᵢ` behave differently:

* `Tᵢ - (Tᵢ + sₘ) = -sₘ → -s∞`: arithmetic.
* `Wᵢ = 𝒩_{pᵢ,Tᵢ}(1)` is the row's `ClosedUnitRicciSource.entropy` (definitionally: the row
  solution is a time restriction of the source solution), and converges to `L.entropy` along the
  whole sequence (`L.entropy_converges`). Proved here.
* (Q2c) `WeakBckwdsDevSlabChartPotentialLimitStatement`: the kernel potentials `fᵢ` converge, along
  every subsequence, to a continuous `F` of the chart point (Bamler II Theorem 9.31). Child.
* (Q2y) `WeakBckwdsDevSlabChartSplitSubseqLimitStatement`: each splitting coordinate `yᵢⱼ`
  converges, along a further subsequence `κ'` of `κ`, to a continuous `Yⱼ` of the chart point
  (Arzelà–Ascoli; this is where J655's torus counterexample forces a subsequence). Child.

Glue (Q2d) `weakBckwdsDevSlabChartRadialSubseqLimit_of_children`:
`Q x = 4(-s∞)(F x - W∞) - Σⱼ Yⱼ(x)²`.

Guard: no `hstar`, `NashRowOriginalRadius*`, `hessTensorAt`, `Lem_tdrrm` (g) statement, SC,
SC-a, FX, WC1, WC2, PW-*, K′, D, D-K, K1, K1-a, `LemWeakBckwdsPseudo` or `CurvBall` lemma,
`Box216BridgeTransport`, hDevWA, spine box, `d_s|ℛ = d_g`, single-circle link or time-shift
invariance is used.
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
open TopologicalSpace (Opens)
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

variable (E) in
/-- **(Q2c) The row kernel potentials converge at chart points, along every subsequence, to a
continuous limit** (Bamler II Theorem 9.31; Bamler III `eq_qi_def` at `i = ∞`, l.5748). In the
setting of (Q2), there is a continuous `F` on the chart carrier such that along every subsequence
`κ`, at points converging within `Cr` to `c(x, s∞)` at shifted times `sₘ → s∞`, the row kernel
potentials `fᵢ(pₘ, Tᵢ + sₘ)` converge to `F x`.

*Why true.* `c(x, s∞)` is a regular point of the limit and the exceptional time set of
`IsLimitRowSlabLimit` is `∅`; the row kernels based at `(pᵢ, Tᵢ)` converge (Bamler II Theorem
9.31, jointly in space-time on `ℛ`, through the proved `limitRowSmoothConvergenceAlong'`) to the
limit conjugate kernel `K∞` based at the singleton slice at time `0`, which is smooth and
positive on `ℛ` (`regularPartHeatKernel_pos`). So `fᵢ = -log((4π(-sₘ))^{n/2} Kᵢ)` converges to
`F x = -log((4π(-s∞))^{n/2} K∞(c(x, s∞)))`, continuous in `x`; the limit does not depend on the
subsequence. Pattern: J637/J644 `density_tendsto` / `density_joint`, the slab `C²` potential
convergence of J660, `thm1569ChartSlicePotentialC2_of_densityLimit`. Size: 100–180. -/
def WeakBckwdsDevSlabChartPotentialLimitStatement : Prop :=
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
  ∀ (c : Rl.flow.RegularChart) (slim : ℝ) (hslim : slim ∈ c.times),
    slim ∈ Icc (-131 : ℝ) (-1) →
  ∃ F : c.Carrier → ℝ, Continuous F ∧
    ∀ x : c.Carrier, ∀ (κ : ℕ → ℕ) (s : ℕ → ℝ)
      (p : ∀ m, (weakBckwdsDevSlabRows h L hξ hD (κ₀ (κ m))).M), StrictMono κ →
      Tendsto s atTop (𝓝 slim) →
      CentredLimitPointsConverge Cr κ s p (c.toSpaceTime (x, ⟨slim, hslim⟩)) →
      Tendsto (fun m =>
        kernelPotential (weakBckwdsDevSlabRows h L hξ hD (κ₀ (κ m))).S.base.metric
          (weakBckwdsDevSlabRows h L hξ hD (κ₀ (κ m))).K
          ((weakBckwdsDevSlabRows h L hξ hD (κ₀ (κ m))).T + s m)
          (weakBckwdsDevSlabRows h L hξ hD (κ₀ (κ m))).T
          (weakBckwdsDevSlabRows h L hξ hD (κ₀ (κ m))).p (p m)) atTop (𝓝 (F x))

variable (E) in
/-- **(Q2y) Below every subsequence, the splitting coordinates converge at chart points along a
further one, to continuous limits** (Bamler III, proof of `Lem_weak_bckwds_pseudo`,
l.7186–7199; Bamler II Theorem 9.31). In the setting of (Q2), for every subsequence `κ` there
are a further subsequence `κ'` and continuous `Yⱼ` on the chart carrier such that along every
further `κ ∘ κ' ∘ κ''`, at points converging within `Cr` to `c(x, s∞)` at shifted times
`sₘ → s∞`, the coordinates `yᵢⱼ(pₘ, Tᵢ + sₘ)` converge to `Yⱼ x`.

*Why true.* On `ℛ`, along the diffeomorphisms of Bamler II Theorem 9.31, the `yᵢⱼ` solve the
heat equation, have conjugate mean zero and conjugate `L²`-Gram error `→ 0`, so they are locally
bounded in `C^∞` on compacts of `ℛ` (local parabolic estimates where the limit kernel is
positive); Arzelà–Ascoli and a diagonal argument over a compact exhaustion of the chart
space-time give `κ'` and locally uniform convergence to smooth `Yⱼ`; points converging within
`Cr` to a regular point are eventually close to its image under the convergence maps. A
subsequence is needed (J655's torus counterexample). Next split: (Q2a) local uniform bounds and
equi-Lipschitz of `yᵢⱼ` read through the convergence maps on compacts of the chart (100–150);
(Q2b) generic diagonal Arzelà–Ascoli on a σ-compact space (`BoundedContinuousFunction.
arzela_ascoli`, 80–120); (Q2e) the point-capture step (60–100). -/
def WeakBckwdsDevSlabChartSplitSubseqLimitStatement : Prop :=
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
  ∀ (c : Rl.flow.RegularChart) (slim : ℝ) (hslim : slim ∈ c.times),
    slim ∈ Icc (-131 : ℝ) (-1) →
  ∀ κ : ℕ → ℕ, StrictMono κ →
    ∃ κ' : ℕ → ℕ, StrictMono κ' ∧ ∃ Yc : Fin (n - 2) → c.Carrier → ℝ,
    (∀ a, Continuous (Yc a)) ∧
    ∀ x : c.Carrier, ∀ (κ'' : ℕ → ℕ) (s : ℕ → ℝ)
      (p : ∀ m, (weakBckwdsDevSlabRows h L hξ hD (κ₀ (κ (κ' (κ'' m))))).M), StrictMono κ'' →
      Tendsto s atTop (𝓝 slim) →
      CentredLimitPointsConverge Cr ((κ ∘ κ') ∘ κ'') s p (c.toSpaceTime (x, ⟨slim, hslim⟩)) →
      ∀ a : Fin (n - 2),
      Tendsto (fun m => y (L.subsequence (ξ (κ₀ (κ (κ' (κ'' m)))))) a
        ((weakBckwdsDevSlabRows h L hξ hD (κ₀ (κ (κ' (κ'' m))))).T + s m) (p m))
        atTop (𝓝 (Yc a x))

/-! ## The glue -/

/-- **(Q2) over (Q2c) and (Q2y).** (Q2y) gives `κ'` and the `Yⱼ`, (Q2c) gives `F`, and the
row entropies converge to `L.entropy` along the whole sequence; then
`Q x = 4(-s∞)(F x - L.entropy) - Σⱼ Yⱼ(x)²` is continuous and is the limit of the radial
values, since `Tᵢ - (Tᵢ + sₘ) = -sₘ`. -/
theorem weakBckwdsDevSlabChartRadialSubseqLimit_of_children
    (hF : WeakBckwdsDevSlabChartPotentialLimitStatement.{u} E)
    (hY : WeakBckwdsDevSlabChartSplitSubseqLimitStatement.{u} E) :
    WeakBckwdsDevSlabChartRadialSubseqLimitStatement.{u} E := by
  intro _ n hn h2 Y X D ε y U ψ h t ht L hLm ξ hξ hD κ₀ Rl Cr hlim c slim hslim hslI κ hκ
  obtain ⟨F, hFc, hFconv⟩ :=
    hF n hn h2 Y X D ε y U ψ h t ht L hLm ξ hξ hD κ₀ Rl Cr hlim c slim hslim hslI
  obtain ⟨κ', hκ', Yc, hYc, hYconv⟩ :=
    hY n hn h2 Y X D ε y U ψ h t ht L hLm ξ hξ hD κ₀ Rl Cr hlim c slim hslim hslI κ hκ
  refine ⟨κ', hκ', fun x => 4 * (-slim) * (F x - L.entropy) - ∑ a, Yc a x ^ 2,
    (continuous_const.mul (hFc.sub continuous_const)).sub
      (continuous_finsetSum _ fun a _ => (hYc a).pow 2), ?_⟩
  intro x κ'' s p hκ'' hs hp
  have hidx : StrictMono (fun m => κ₀ (κ (κ' (κ'' m)))) :=
    hlim.1.comp ((hκ.comp hκ').comp hκ'')
  have hW : Tendsto (fun m => pointedNashEntropy
      (weakBckwdsDevSlabRows h L hξ hD (κ₀ (κ (κ' (κ'' m))))).S.base.metric
      (weakBckwdsDevSlabRows h L hξ hD (κ₀ (κ (κ' (κ'' m))))).K
      ((weakBckwdsDevSlabRows h L hξ hD (κ₀ (κ (κ' (κ'' m))))).T - 1)
      (weakBckwdsDevSlabRows h L hξ hD (κ₀ (κ (κ' (κ'' m))))).T
      (weakBckwdsDevSlabRows h L hξ hD (κ₀ (κ (κ' (κ'' m))))).p) atTop (𝓝 L.entropy) :=
    (L.entropy_converges.comp hξ.tendsto_atTop).comp hidx.tendsto_atTop
  have hf := hFconv x ((κ ∘ κ') ∘ κ'') s p ((hκ.comp hκ').comp hκ'') hs hp
  have hy := hYconv x κ'' s p hκ'' hs hp
  have hT : Tendsto (fun m => (weakBckwdsDevSlabRows h L hξ hD (κ₀ (κ (κ' (κ'' m))))).T -
      ((weakBckwdsDevSlabRows h L hξ hD (κ₀ (κ (κ' (κ'' m))))).T + s m)) atTop
      (𝓝 (-slim)) :=
    hs.neg.congr fun m => by ring
  exact ((hT.const_mul 4).mul (hf.sub hW)).sub
    (tendsto_finsetSum _ fun a _ => (hy a).pow 2)

end RicciFlow.Bamler.Structure
