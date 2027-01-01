/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitSplitTieProof

/-! # Child 7a-1a, the diagonal pointwise limit, over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7127–7129 (`Lem_splitting_map_HE_control_beyond`, `Lem_conv_P_star`); Bamler II,
arXiv:2008.09298v2, Theorem 9.31. Units and pointing as in
`CentredLimitFiberSurvivalChildren.lean`: the centre `(pᵢ, zᵢ)` sits at shifted time `-1/2`.

`centredLimitSplitPointwise_of_children` proves the frozen
`CentredLimitSplitPointwiseStatement` (7a-1a, `CentredLimitSplitTieProof.lean`) over two named
children, at the binders of 7a-1a, following steps (1)–(3) of its route:

* `CentredLimitSplitDenseReachStatement` (separability, reach and the bound, steps (1), (3)):
  countably many row sequences `r k` along `κ` converge within `C` to points `xₖ` whose
  closure contains every regular chart point at `-1/2`, and the normalized coordinates along
  each `r k` are bounded;
* `CentredLimitSplitDenseExtendStatement` (extension, steps (1)–(3)): along any subsequence `σ`
  of `κ` on which the coordinates converge along every `r k`, every regular chart point at
  `-1/2` carries a tied value along `κ ∘ σ`.

The assembly is the diagonal extraction, done by compactness: the vectors
`(coordinates along r k at row n)ₖ` lie in the compact product `∏ₖ [-Mₖ, Mₖ]²`, which is first
countable (countable product), so `IsCompact.tendsto_subseq` gives one subsequence `σ` along
which all of them converge; the extension child then ties every chart point along `κ ∘ σ`.

No child takes `hCharts`, Prop 17.3, a Cor 17.2 frontier, `Unif`, `hOther`, `hBoot`, a Nash
transfer, `NoncollapsedRFLimit*`, `ℛ = ℛ*`, `Box210NullEvery`, fixed-time nullity,
`prop161_frontier`, `cor162_canonical_frontier`, a 15.80 Gen file, an all-`φ`/all-`Δ`
hypothesis, 7a or an assembly of it, 7a-3, 7a-4, 7a-5, P2, `CentredPastRadiusFloorStatement`,
`CentredPastWindowCurvatureBoundStatement`, `CentredPastEnlarged*` or
`CentredPastCurvatureDecayStatement`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

/-- **Child 7a-1a(i): a countable reached dense family with bounded coordinates** (Bamler III
lines 7127–7129, `Lem_splitting_map_HE_control_beyond`, `Lem_conv_P_star`; Bamler II Theorem
9.31). With all binders of 7a-1a, there are points `xₖ` of the limit and row sequences `r k`
along `κ` with `r k → xₖ` within `C` at shifted time `-1/2`, the normalized coordinates
`Bᵢ(yᵢ - yᵢ(pᵢ, zᵢ))` (row time `zᵢ`) bounded along each `r k`, and every point `c(q', -1/2)` of
every regular chart slice (dimension `4`, `-1/2` an interior chart time) in the closure of
`{xₖ}`.

*Why true (route).* (a) Separability: the regular slice `ℛ_{-1/2}` is separable in the
space-time topology. Parabolic balls form a neighbourhood basis
(`mem_nhds_iff_exists_parabolicBall`), so at one time the topology is induced by the past
kernels `x ↦ (ν_{x; -1/2 - 1/m})ₘ` into a countable product of `W₁`-spaces over the separable
`C.Space` (`IsLimitRowSlabLimit`); a subspace of a separable metrizable space is separable.
(b) Reach: each point `c(q', -1/2)` is the within-`C` limit along `κ` of the chart images
`Lc₀.chart(q')` of a slice convergence (Bamler II Theorem 9.31; the reach clause of
`CentredLimitTieSpaceTimeSliceStatement` with `κ' = id`). (c) Bound: these chart images stay
at bounded time-`zᵢ` distance from `pᵢ` in a regular region, where the normalized coordinates
vanish at `pᵢ` and have locally bounded gradient (`Lem_splitting_map_HE_control_beyond` and
interior estimates); an eventual bound is a bound for all `n` (finitely many junk rows).
Size: 200–350. Next split: (a) the separability; (b)+(c) the reached bounded family.

*Refute verdict (adversarial).* Not vacuous: static flat `ℝ⁴` rows with linear `y`, `xₖ` a
dense sequence of the slice, `r k` the constant points; the coordinates are constant in `n`.
Never empty: `c₀(q₀, -1/2)` is reached by the centres with coordinates `0`. The bound is not
stronger than subsequential compactness (a real sequence is bounded iff each subsequence has a
convergent subsequence). The closure is in the space-time topology, in which chart images are
open, so density is genuine density in each chart slice. -/
def CentredLimitSplitDenseReachStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times), c₀.dim = 4 → Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times →
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun n => p (φ (κ n)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∃ xk : ℕ → R.flow.SpaceTime, ∃ r : ℕ → ∀ n, (X (φ (κ n))).data.M,
      (∀ k, CentredLimitPointsConverge C κ (fun _ => -1 / 2) (r k) (xk k)) ∧
      (∀ k, ∃ M : ℝ, ∀ n a, |centredSplitCoord (B (φ (κ n))) (y (φ (κ n)))
        (z (φ (κ n))).time (p (φ (κ n))) a (r k n)| ≤ M) ∧
      ∀ (c : R.flow.RegularChart) (hc : (-1 / 2 : ℝ) ∈ c.times),
        (-1 / 2 : ℝ) ∈ interior c.times → c.dim = 4 → ∀ q' : c.Carrier,
        c.toSpaceTime (q', ⟨-1 / 2, hc⟩) ∈ closure (range xk)

/-- **Child 7a-1a(ii): convergence on a reached dense family extends to a tie** (Bamler III
lines 7127–7129, `Lem_splitting_map_HE_control_beyond`, `Lem_conv_P_star`; Bamler II Theorem
9.31(c)). With all binders of 7a-1a, let `r k → xₖ` within `C` along `κ` at shifted time `-1/2`
with every regular chart point `c(q', -1/2)` (dimension `4`, `-1/2` interior) in the closure of
`{xₖ}`. If along a subsequence `σ` the normalized coordinates converge along every `r k`, then
every such chart point carries a value tied along `κ ∘ σ` (`CentredLimitPointTie`).

*Why true (route).* Fix `x = c(q', -1/2)` and `xs → x` within `C` along `κ ∘ σ`. (1) Near the
regular point `x` the rows converge smoothly (Theorem 9.31), so the normalized coordinates have
a gradient bound `Λ` on time-`zᵢ` balls around row points converging to points near `x`
(`Lem_splitting_map_HE_control_beyond`, interior estimates). (2) For `xₖ` in a small chart
neighbourhood of `x` (density; chart images are open), the time-`zᵢ` distance of `xs n` and
`r k (σ n)` is eventually `≤ 2 d_{-1/2}(x, xₖ)` (row distances converge to limit distances at
regular points, Theorem 9.31). (3) Hence the coordinates along `xs` are eventually within
`2Λ d(x, xₖ)` of a convergent sequence, for `xₖ` arbitrarily close: they are Cauchy, so they
converge; two sequences with limit `x` have row distance `→ 0` (9.31(c)), so the limit does not
depend on `xs`. That limit is the tied value. Size: 300–400. Next split: (i) the local gradient
bound and the distance comparison at regular points; (ii) the Cauchy argument.

*Refute verdict (adversarial).* Not vacuous: static flat `ℝ⁴` rows, linear `y`, a dense `xₖ`;
the tie is the linear limit. Universal over families: the only inputs used are the reach and
the density, both hypotheses; a family whose closure missed a chart point would not satisfy
the hypothesis. Unreached chart points are trivially tied. Subsequence: the convergence along
`r k ∘ σ` is along the same `σ` as the tie. Junk: rows read at time `zᵢ` only. -/
def CentredLimitSplitDenseExtendStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times), c₀.dim = 4 → Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times →
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun n => p (φ (κ n)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∀ (xk : ℕ → R.flow.SpaceTime) (r : ℕ → ∀ n, (X (φ (κ n))).data.M),
      (∀ k, CentredLimitPointsConverge C κ (fun _ => -1 / 2) (r k) (xk k)) →
      (∀ (c : R.flow.RegularChart) (hc : (-1 / 2 : ℝ) ∈ c.times),
        (-1 / 2 : ℝ) ∈ interior c.times → c.dim = 4 → ∀ q' : c.Carrier,
        c.toSpaceTime (q', ⟨-1 / 2, hc⟩) ∈ closure (range xk)) →
    ∀ σ : ℕ → ℕ, StrictMono σ →
      (∀ k a, ∃ v : ℝ, Tendsto (fun n => centredSplitCoord (B (φ (κ (σ n))))
        (y (φ (κ (σ n)))) (z (φ (κ (σ n)))).time (p (φ (κ (σ n)))) a (r k (σ n)))
        atTop (𝓝 v)) →
    ∀ (c : R.flow.RegularChart) (hc : (-1 / 2 : ℝ) ∈ c.times),
      (-1 / 2 : ℝ) ∈ interior c.times → c.dim = 4 → ∀ q' : c.Carrier,
      ∃ v : Fin 2 → ℝ, CentredLimitPointTie C (κ ∘ σ) v (c.toSpaceTime (q', ⟨-1 / 2, hc⟩))

/-! ## Assembly -/

/-- **Child 7a-1a over its two children: the diagonal extraction by compactness.** The
coordinate vectors `n ↦ (coordinates along r k at row n)ₖ` lie in the compact, first countable
product `∏ₖ [-Mₖ, Mₖ]²`; one subsequence `σ` makes all of them converge, and the extension child
ties every chart point along `κ ∘ σ`. -/
theorem centredLimitSplitPointwise_of_children
    (hA : CentredLimitSplitDenseReachStatement.{u} E)
    (hB : CentredLimitSplitDenseExtendStatement.{u} E) :
    CentredLimitSplitPointwiseStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
  obtain ⟨xk, r, hr, hbd, hden⟩ :=
    hA hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
  choose M hM using hbd
  let u : ℕ → ℕ → Fin 2 → ℝ := fun n k a => centredSplitCoord (B (φ (κ n))) (y (φ (κ n)))
    (z (φ (κ n))).time (p (φ (κ n))) a (r k n)
  have hK : IsCompact (univ.pi fun k : ℕ => univ.pi fun _ : Fin 2 => Icc (-M k) (M k)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hmem : ∀ n, u n ∈ univ.pi fun k : ℕ => univ.pi fun _ : Fin 2 => Icc (-M k) (M k) :=
    fun n => mem_univ_pi.2 fun k => mem_univ_pi.2 fun a => abs_le.1 (hM k n a)
  obtain ⟨v, -, σ, hσ, hv⟩ := hK.tendsto_subseq hmem
  refine ⟨σ, hσ, hB hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d
    hc₀t hconv xk r hr hden σ hσ fun k a => ⟨v k a, ?_⟩⟩
  exact tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hv k) a

end RicciFlow.Bamler.Structure
