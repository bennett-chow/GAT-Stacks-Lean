/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabChartRadialSubseqProof
import RicciFlow.Analysis.Sequences.PointwiseDiagonalArzelaAscoli

/-! # (Q2y): the splitting coordinates converge along a further subsequence (J668)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: proof of `Lem_weak_bckwds_pseudo`,
l.7186–7199. Bamler II Theorem 9.31.

J663's (Q2y) `WeakBckwdsDevSlabChartSplitSubseqLimitStatement` asks, below every subsequence `κ`,
for a further `κ'` and continuous `Yₐ` on the chart carrier such that along every `κ ∘ κ' ∘ κ''`
the splitting coordinates `yᵢₐ(pₘ, Tᵢ + sₘ)` at points converging within `Cr` to `c(x, s∞)`
converge to `Yₐ x`. Split:

* (Q2a) `WeakBckwdsDevSlabChartSplitReadStatement` (child, row-specific): a *reading*
  `g k a x` of the coordinates at chart points (through the Bamler II Theorem 9.31 maps at the
  slice `s∞`) that is eventually bounded and eventually equicontinuous at every chart point and
  captures the coordinates at every point sequence converging within `Cr` to `c(x, s∞)`.
* (Q2b) `exists_subseq_tendsto_continuous_of_eventually_equicontinuous`
  (`Analysis/Sequences/PointwiseDiagonalArzelaAscoli.lean`, PROVED): pointwise diagonal
  Arzelà–Ascoli on a separable space; applied on `Fin (n - 2) × c.Carrier`, so one `κ'` serves
  every coordinate.
* (Q2e) capture + pointwise limit ⇒ value convergence: the glue below (PROVED).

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

/-! ## The child -/

variable (E) in
/-- **(Q2a) A bounded, equicontinuous chart reading of the splitting coordinates that captures
them at converging points** (Bamler III, proof of `Lem_weak_bckwds_pseudo`, l.7186–7199;
Bamler II Theorem 9.31). In the setting of (Q2y) there are functions `g k a : c.Carrier → ℝ`
(row `κ₀ k`, coordinate `a`) such that
1. at every chart point `x`, `g k a x` is eventually bounded in `k`;
2. at every chart point `x`, the `g k a` are eventually equicontinuous;
3. for every subsequence `σ` and points `pₘ` at times `sₘ → s∞` converging within `Cr` (along
   `σ`) to `c(x, s∞)`, `yₐ(pₘ, T + sₘ) - g (σ m) a x → 0`.

*Why true.* Take `g k a x = yₐ(Φₖ x, Tₖ + s∞)` with `Φₖ` the Bamler II Theorem 9.31 maps of the
slice `s∞` (through the proved `limitRowSmoothConvergenceAlong'`; junk off their domains, which
exhaust `c.Carrier`). On `ℛ` the `yₐ` solve the heat equation, have conjugate mean zero and
conjugate `L²`-Gram error `→ 0`, so local parabolic estimates where the limit kernel is positive
bound `yₐ` and `∇yₐ`, `∂ₜyₐ` on space-time compacts of the chart image (1, and equi-Lipschitz
along the almost-isometric `Φₖ`, giving 2). Points converging within `Cr` to a regular point are
eventually `d_{g(Tₖ+s∞)}`-close to `Φₖ x` (Theorem 9.31, convergence of points), and the
space-time gradient bound gives 3. Next split: (Q2a-bd) the bounds and equi-Lipschitz of
`yₐ ∘ Φₖ` (100–150), (Q2a-cap) point capture for the `Φₖ` (80–120), both over one fixed choice of
`Φ`. Size: 200–300. -/
def WeakBckwdsDevSlabChartSplitReadStatement : Prop :=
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
  ∃ g : ℕ → Fin (n - 2) → c.Carrier → ℝ,
    (∀ a x, ∃ B : ℝ, ∀ᶠ k in atTop, |g k a x| ≤ B) ∧
    (∀ a x, ∀ η > 0, ∃ V ∈ 𝓝 x, ∃ N : ℕ, ∀ k ≥ N, ∀ z ∈ V, |g k a z - g k a x| < η) ∧
    ∀ x : c.Carrier, ∀ (σ : ℕ → ℕ) (s : ℕ → ℝ)
      (p : ∀ m, (weakBckwdsDevSlabRows h L hξ hD (κ₀ (σ m))).M), StrictMono σ →
      Tendsto s atTop (𝓝 slim) →
      CentredLimitPointsConverge Cr σ s p (c.toSpaceTime (x, ⟨slim, hslim⟩)) →
      ∀ a : Fin (n - 2),
      Tendsto (fun m => y (L.subsequence (ξ (κ₀ (σ m)))) a
        ((weakBckwdsDevSlabRows h L hξ hD (κ₀ (σ m))).T + s m) (p m) - g (σ m) a x)
        atTop (𝓝 0)

/-! ## The glue -/

/-- **(Q2y) over (Q2a).** (Q2a) gives the reading `g`; the pointwise diagonal Arzelà–Ascoli
(Q2b) on `Fin (n - 2) × c.Carrier` (separable: `c.Carrier` is a σ-compact manifold) gives one
further subsequence `κ'` and a continuous limit `G`; then `Yₐ x = G (a, x)`, and the capture
(Q2e) turns pointwise convergence of the reading into convergence of the coordinates at
converging points. -/
theorem weakBckwdsDevSlabChartSplitSubseqLimit_of_children
    (hR : WeakBckwdsDevSlabChartSplitReadStatement.{u} E) :
    WeakBckwdsDevSlabChartSplitSubseqLimitStatement.{u} E := by
  intro _ n hn h2 Y X D ε y U ψ h t ht L hLm ξ hξ hD κ₀ Rl Cr hlim c slim hslim hslI κ hκ
  obtain ⟨g, hgb, hge, hgc⟩ :=
    hR n hn h2 Y X D ε y U ψ h t ht L hLm ξ hξ hD κ₀ Rl Cr hlim c slim hslim hslI
  have : SecondCountableTopology c.Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin c.dim)) c.Carrier
  obtain ⟨κ', hκ', G, hGc, hGconv⟩ :=
    RicciFlow.Analysis.Sequences.exists_subseq_tendsto_continuous_of_eventually_equicontinuous
      (X := Fin (n - 2) × c.Carrier) (fun k q => g k q.1 q.2)
      (fun q => hgb q.1 q.2)
      (fun q η hη => by
        obtain ⟨V, hV, N, hN⟩ := hge q.1 q.2 η hη
        refine ⟨{q.1} ×ˢ V, prod_mem_nhds (mem_nhds_discrete.2 rfl) hV, N, ?_⟩
        rintro k hk ⟨a, z⟩ ⟨ha, hz⟩
        rw [mem_singleton_iff] at ha
        subst ha
        exact hN k hk z hz)
      κ hκ
  refine ⟨κ', hκ', fun a x => G (a, x), fun a => hGc.comp (continuous_const.prodMk
    continuous_id), ?_⟩
  intro x κ'' s p hκ'' hs hp a
  have hconv : Tendsto (fun m => g (κ (κ' (κ'' m))) a x) atTop (𝓝 (G (a, x))) :=
    (hGconv (a, x)).comp hκ''.tendsto_atTop
  have hcap := hgc x ((κ ∘ κ') ∘ κ'') s p ((hκ.comp hκ').comp hκ'') hs hp a
  simpa using hcap.add hconv

end RicciFlow.Bamler.Structure
