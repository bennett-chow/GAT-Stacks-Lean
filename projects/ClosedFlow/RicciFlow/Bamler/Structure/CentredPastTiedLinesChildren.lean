/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitSpacetimeSplittingSplitChildrenPrime
import RicciFlow.Bamler.Structure.CentredBaseEntropyProof
import RicciFlow.Bamler.Structure.LimitRowSubseqSlabLimitProof
import RicciFlow.Bamler.Structure.ClosedUnitSourceRegularPole

/-! # Children of (S2′) `CentredPastTiedLinesStatement'`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.50 (v)
(`Thm_limit_from_strong_splitting`, TeX lines 5390–5434, at `Δ = 2`) and line 7131; Bamler II,
arXiv:2008.09298v2, Theorem 6.40 (`Thm_change_basepoints`, change of basepoint).

The frozen (S2′) `CentredPastTiedLinesStatement'`
(`CentredLimitSpacetimeSplittingSplitChildrenPrime.lean`) is closed by
`centredPastTiedLines'_of_children` over three leaves:

* (a) `CentredPastBaseChangeTransportStatement`: the change of basepoint for the limit rows,
  **without a regular centre**. Given the forward limit `(φ, R, C)` (rows pointed at
  `(pᵢ, zᵢ + 1/2)`) and any `𝔽`-limit `(φ ∘ κ, R', C')` of the base rows (pointed at `(pᵢ, zᵢ)`,
  tolerance `δᵢ`), after a further subsequence `ξ` there are slice isometries
  `ι_t : R_t ≃ᵢ R'_{t + 1/2}` (`t < -1/2`) preserving regular parts and compatible with the
  correspondences: row points converging within `C` to `x` converge within `C'` to `ι x`.
* (b) `LimitRowTiedSplittingLinesStatement` (generic): Theorem 15.50 at `k = 2`, `Δ = 2` for any
  limit-row family carrying strong splitting maps at the poles, over the premises (iv) and (v):
  a limit `y∞`, tied to the correspondence at every regular point of negative time, whose
  gradients have complete calibrated slice lines.
* (c) `LimitRowRegularReachStatement` (generic): every regular point of negative time is reached
  within `C` along every subsequence whose rows live at its time.

Proved here: `CentredPastRows.baseRow_split` (the base rows carry `h.split` at their pole; the
regular-slab kernel agrees with the supplied one on the band) and the identification step of
the closer (the forward ties pin `y∞` to the base limit through `ι`, along a common
sub-subsequence; then lines are transported by `ι⁻¹`).

## Toy checks (by hand)

* **Flat `ℝ⁴`** (rows: large flat tori `T⁴_{Lᵢ}`, `Lᵢ → ∞`, static, `y` the first two linear
  coordinates up to heat-flow corrections, `B = 1`). `R = R' = ℝ⁴ × (-∞, 0]` with Gaussian
  measures; (a): `ι_t = id` (the flows are static; only the conjugate measure changes);
  (b): `y∞ = (x₁, x₂)`, tied, lines are the straight lines along `e₁, e₂`; (c): constant
  sequences. Every hypothesis is satisfiable, so no leaf is vacuous.
* **`ℝ × T³`** (rows `ℝ/Lᵢ × T³`). There is only one splitting direction, so no strong
  `(2, δᵢ, 1)`-splitting with `δᵢ → 0` exists at the poles: the hypotheses of (a) (through
  `CentredPastRows.split`) and of (b) are unsatisfiable, as they must be (the conclusion, two
  orthonormal parallel lines, fails on `ℝ × T³`). (c) has no splitting hypothesis and holds
  (constant sequences on the static limit).

## Forbidden inputs

No leaf or closer binds `Thm1550CompactnessStatement`, `Thm1550TimeInvariantStatement`,
`Thm1550ProductStatement`, `hCharts`, Prop 17.3, a Cor 17.2 frontier, `Unif`, `hOther`, a Nash
transfer, `prop161_frontier`, `cor162_canonical_frontier`, `NoncollapsedRFLimit*`, `ℛ = ℛ*`,
Box210 or fixed-time nullity, `hBoot`, a radius floor, a window curvature bound, `Enlarged*`,
curvature decay, or an all-`φ`/all-`Δ` hypothesis. The only premises are those of (S2′):
`Thm1550CompletenessStatement E 4 2 2` and `Thm1550KernelIdentityStatement E 2`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

attribute [local instance] neZero_finrank_euclidean_four

/-! ## The base rows carry the splitting maps (proved) -/

namespace CentredPastRows

variable {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4)}
  {y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ} {w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞}
  {T₀ : ℕ → ℝ} {L : ℕ → ℝ≥0∞}
  {z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
    (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
    (y i 0) (y i 1) (w i) (T₀ i) (L i)}
  {p : ∀ i, (X i).data.M} {B : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {δ D : ℕ → ℝ}

/-- **The base rows carry the strong splitting maps of `h.split`** at their pole `(pᵢ, zᵢ)`,
tolerance `δᵢ`, scale `1`: on the band `[zᵢ - δᵢ⁻¹, zᵢ - δᵢ]` every time is before the pole, so
the regular-slab kernel's conjugate measures agree with the supplied ones
(`atRegularPole_conjugateKernelMeasure_eq`); smoothness and the heat equation read the metric
only, which `timeRestrict` keeps. -/
theorem baseRow_split [NeZero (Module.finrank ℝ E)]
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.BaseEntropy Y) (i : ℕ) :
    IsStrongSplittingMap (h.baseRow Y hent i).S.base.metric (h.baseRow Y hent i).K
      (h.baseRow Y hent i).T (h.baseRow Y hent i).tolerance 1 (h.baseRow Y hent i).p
      (splittingLinearAction (B i) (poleShiftedCoordinates (y i) (z i).time (p i))) := by
  have hs := h.split i
  have hTX : (z i).time ≤ (X i).time := by linarith [h.time i]
  have hmeas : ∀ t ∈ Icc (splittingStart (z i).time (δ i) 1) (splittingEnd (z i).time (δ i) 1),
      conjugateKernelMeasure (X i).data.S.base.metric (h.basePole i).kernel (z i).time (p i) t =
        conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel (z i).time (p i) t := by
    intro t ht
    have hlt : t < (z i).time := by
      have h2 := ht.2
      simp only [splittingEnd, one_pow, mul_one] at h2
      linarith [h.pos i]
    exact (X i).atRegularPole_conjugateKernelMeasure_eq _ (z i).time (h.base_lt i)
      (h.base_slab i) (h.kernelStart i) hTX ht.1 hlt (p i)
  refine ⟨hs.smooth, hs.heat, fun a b => ?_, fun a t ht => ?_⟩
  · change splittingGramError (X i).data.S.base.metric (h.basePole i).kernel (z i).time (δ i) 1
      (p i) (splittingLinearAction (B i) (poleShiftedCoordinates (y i) (z i).time (p i))) a b ≤
      ENNReal.ofReal (δ i)
    have heq : splittingGramError (X i).data.S.base.metric (h.basePole i).kernel (z i).time
        (δ i) 1 (p i) (splittingLinearAction (B i) (poleShiftedCoordinates (y i) (z i).time
          (p i))) a b =
        splittingGramError (X i).data.S.base.metric (X i).kernel (z i).time (δ i) 1 (p i)
          (splittingLinearAction (B i) (poleShiftedCoordinates (y i) (z i).time (p i))) a b := by
      unfold splittingGramError
      congr 1
      refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
      simp only [hmeas t ht]
    rw [heq]
    exact hs.gram a b
  · change (∫ x, splittingLinearAction (B i) (poleShiftedCoordinates (y i) (z i).time (p i))
      a t x ∂conjugateKernelMeasure (X i).data.S.base.metric (h.basePole i).kernel (z i).time
        (p i) t) = 0
    rw [hmeas t ht]
    exact hs.mean a t ht

end CentredPastRows

/-! ## The leaves -/

/-- **Leaf (a): change of basepoint for the limit rows, without a regular centre** (Bamler III
lines 7123–7125, `SYNChangeBaseConv`; Bamler II Theorem 6.40, `Thm_change_basepoints`,
l.3925–3949, with uniqueness of `𝔽`-limits). Let `(φ, R, C)` be an `𝔽`-limit of the forward
rows `h.limitRow` (pole `(pᵢ, zᵢ + 1/2)`) and `(φ ∘ κ, R', C')` an `𝔽`-limit of the base rows
`h.baseRow` (pole `(pᵢ, zᵢ)`). Then along a further subsequence `ξ` there are slice isometries
`ι_t : R_t ≃ᵢ R'_{t'}`, `t' = t + 1/2`, `t < -1/2`, which preserve regular parts and carry
within-`C` convergence of row points to within-`C'` convergence (same row points, same row time
`zᵢ + 1/2 + t = zᵢ + t'`), along every further subsequence `ρ`.

*Route.* (1) The base slab pairs are the forward slab pairs restricted to times `≤ zᵢ`, with
the conjugate heat flow `ν_{pᵢ,zᵢ}` (the regular-slab kernels agree on the common band,
`atRegularPole_conjugateKernelMeasure_eq`). (2) The flows `ν_{pᵢ,zᵢ}` have bounded variance
against `ν_{pᵢ,zᵢ+1/2}` (`H_n`-concentration at scale `1/2`), so along a subsequence they
converge within `C` to a conjugate heat flow `μ` on `R_{< -1/2}`; **no regular centre is used**
(Theorem 6.40 needs only this convergence, not a limit point `x∞ ∈ ℛ`). Theorem 6.40 gives
`(𝒳ⁱ_{< zᵢ}, ν_{pᵢ,zᵢ}) → (R_{< -1/2}, μ)` within `C`; `μ_t` has full support on `R_t`
(reproduction formula from `ν_{x; t}`, `Prop_supp_XX`). (3) Uniqueness of `𝔽`-limits along the
common sequence: comparing the embeddings of `C` and `C'` slice by slice and extracting a further
subsequence gives the isometries as limits of the comparison maps; by construction they carry
`C`-convergence of points to `C'`-convergence; future continuity of both limits and the empty
exceptional set of `ConvergesWithinOnCompacts … ∅` give every time `t < -1/2`. (4) The regular
part is intrinsic (Bamler II Definition 9.11, Theorem 9.12), so the isometries preserve it.
Size: beyond 400 (the source's own three steps). Next split, at these binders: (a1) base slab
pairs as restrictions (≤ 200); (a2) Theorem 6.40 for the conjugate flows `ν_{pᵢ,zᵢ}` (300–400,
no repository support); (a3) compatible uniqueness of future-continuous `𝔽`-limits (300–400);
(a4) regular-part invariance under flow isometries over open windows (≤ 250, shared with K2).

*Refute note.* Generalizes K1 (`CentredBaseChangeFlowIsometryStatement`) by dropping the regular
Claim centre, at the price of a further subsequence `ξ` (the isometry is extracted along it) and
compatibility only at regular points. Not vacuous: flat `ℝ⁴` rows (module docstring), `ι = id`.
Times: `t < -1/2` open, so `R'_0` and `R_{-1/2}` (where the pairs differ) are excluded.
Quantifiers: `ξ`, `ι` after `R'`, `C'`; `ρ` arbitrary afterwards. Junk: the row points are in
`(X i).data.M` for both families, at the same row time. -/
def CentredPastBaseChangeTransportStatement (E : Type uE) [NormedAddCommGroup E]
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
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (Y' : ℝ) (hent' : h.BaseEntropy Y')
      (R' : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C' : MetricFlow.Correspondence.{u, u}
        (fun o => (limitRowFamily (h.baseRow Y' hent') (φ ∘ κ) R' o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.baseRow Y' hent') (φ ∘ κ) R' C' →
    ∃ ξ : ℕ → ℕ, StrictMono ξ ∧
      ∃ ι : ∀ (t : R.times) (t' : R'.times), (t' : ℝ) = t + 1 / 2 → (t : ℝ) < -1 / 2 →
          R.flow.Slice t ≃ᵢ R'.flow.Slice t',
        (∀ (t : R.times) (t' : R'.times) (ht : (t' : ℝ) = t + 1 / 2) (hlt : (t : ℝ) < -1 / 2)
          (x : R.flow.Slice t), (⟨t, x⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart ↔
            (⟨t', ι t t' ht hlt x⟩ : R'.flow.SpaceTime) ∈ R'.flow.regularPart) ∧
        ∀ (t : R.times) (t' : R'.times) (ht : (t' : ℝ) = t + 1 / 2) (hlt : (t : ℝ) < -1 / 2)
          (x : R.flow.Slice t), (⟨t, x⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart →
          ∀ ρ : ℕ → ℕ, StrictMono ρ → ∀ xs : ∀ n, (X (φ (κ (ξ (ρ n))))).data.M,
            CentredLimitPointsConverge C (κ ∘ ξ ∘ ρ) (fun _ => (t : ℝ)) xs ⟨t, x⟩ →
            CentredLimitPointsConverge C' (ξ ∘ ρ) (fun _ => (t' : ℝ)) xs
              ⟨t', ι t t' ht hlt x⟩

/-- **Leaf (b): the Theorem 15.50 instance with ties and lines** (Bamler III Theorem 15.50
(i)–(v) at `k = 2`, `Δ = 2`, TeX lines 5331–5434). Generic over limit-row families. Let
`Zᵢ` carry strong `(2, εᵢ, 1)`-splitting maps `yⁱ` at the poles, `εᵢ → 0`, and `(φ, R, C)` be an
`𝔽`-limit. Over the premises (v) `Thm1550CompletenessStatement E 4 2 2` and (iv)
`Thm1550KernelIdentityStatement E 2`: along every subsequence `ζ` there are a further `ξ` and
`y∞` on `R` such that
* (tie) at every regular `x` of negative time, along every further `ρ`, `yⁱ` read at row time
  `Tᵢ + 𝔱(x)` along row points converging within `C` to `x` converges to `y∞(x)`;
* (lines) through every regular point of negative time passes a `1`-Lipschitz curve in the
  regular part of its slice along which `y∞_l` increases at unit rate.

*Route.* For each window `(a, 0)`, `a = -m`: `IsLimitRowSlabLimit.exists_setting_restrict` gives
the window setting, `exists_limitRowSpacetimeMapsAlong'_of_glue` glued maps `D'` with the kernel
tie `thm1550KernelTie`; local smooth convergence `Thm1550Converges` of the splitting maps (interior
parabolic estimates from the Gaussian moment bounds, Arzelà–Ascoli; proved inside this leaf,
not bound), and the proved slice Gram/Hessian children give (i)–(ii); (iii) from the joint
convergence; the premise (iv) gives `Thm1550KernelIdentity`; the premise (v) with
`canonicalSplittingRegularity_two_proved` gives `Thm1550Complete` on `(a, 0)`. The glued maps are
tied to `C`, so the window limits are pinned by the correspondence (two within-`C` sequences to
the same regular point have row distance `→ 0`, and `|∇yⁱ|` is locally bounded), hence
independent of the window; a diagonal over `m` gives one `ξ`. Size: beyond 400 (the
compactness estimates dominate). Next split: (b1) window limit with tie (Arzelà–Ascoli and
(i)–(iii), 300–400); (b2) tie independence of the window and the diagonal (≤ 200); (b3)
assembly of (iv), (v) on each window (≤ 150).

*Refute note.* True (Theorem 15.50 with the pinning by `C`). Not vacuous: flat `ℝ⁴` (module
docstring). `ℝ × T³` limits are excluded by the splitting hypothesis. The tie is vacuous at
indices whose rows do not contain `𝔱(x)`, but it is an eventual statement, so this costs
nothing. Quantifiers: `ξ`, `y∞` after `ζ`; `ρ` and the row points afterwards. -/
def LimitRowTiedSplittingLinesStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Thm1550CompletenessStatement.{u} E 4 2 2 →
  Thm1550KernelIdentityStatement.{u} E 2 → Module.finrank ℝ E = 4 →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y) (y : ∀ i, Fin 2 → ℝ → (Z i).M → ℝ),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (Z i).S.base.metric (Z i).K (Z i).T (Z i).tolerance 1
      (Z i).p (y i)) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ ζ : ℕ → ℕ, StrictMono ζ →
      ∃ ξ : ℕ → ℕ, StrictMono ξ ∧ ∃ yinf : Fin 2 → R.flow.SpaceTime → ℝ,
        (∀ x ∈ R.flow.regularPart, (x.time : ℝ) < 0 → ∀ ρ : ℕ → ℕ, StrictMono ρ →
          ∀ xs : ∀ n, (Z (φ (ζ (ξ (ρ n))))).M,
          CentredLimitPointsConverge C (ζ ∘ ξ ∘ ρ) (fun _ => (x.time : ℝ)) xs x → ∀ a,
            Tendsto (fun n => y (φ (ζ (ξ (ρ n)))) a ((Z (φ (ζ (ξ (ρ n))))).T + x.time) (xs n))
              atTop (𝓝 (yinf a x))) ∧
        ∀ x ∈ R.flow.regularPart, (x.time : ℝ) < 0 → ∀ l : Fin 2,
          ∃ γ : ℝ → R.flow.Slice x.time, γ 0 = x.point ∧
            (∀ σ, (⟨x.time, γ σ⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart) ∧
            LipschitzWith 1 γ ∧ ∀ σ, yinf l ⟨x.time, γ σ⟩ = yinf l x + σ

/-- **Leaf (c): regular points are reached within the correspondence** (Bamler II Theorem 9.31,
smooth convergence on the regular part). Generic over limit-row families. For an `𝔽`-limit
`(φ, R, C)`, a subsequence `κ`, and a regular point `x` of negative time such that every row
`Z (φ (κ n))` lives at `𝔱(x)` (`shiftStart ≤ 𝔱(x)`), there are row points at shifted time `𝔱(x)`
converging within `C` to `x` along `κ`.

*Route.* Theorem 9.31 (the glued maps of `LimitRowSpacetimeMaps'`, or `exists_local_capture`)
gives diffeomorphisms `ψᵢ` onto neighbourhoods of `x` in the rows along `φ`, with `ψᵢ(x)` converging
within `C` to `x`; restrict along `κ` (`pointConvergesWithin_reindex_comp`) and fill the finitely
many indices before the maps are defined by any row point at time `𝔱(x)` (it exists, since
`𝔱(x) ∈ [shiftStart, 0]`). Size: 150–300.

*Refute note.* True; the hypothesis `shiftStart ≤ 𝔱(x)` for **every** `n` is needed (the
row slab pair has no slice at `𝔱(x)` otherwise, and `CentredLimitPointsConverge` asks for a point
at every index). Not vacuous (flat `ℝ⁴` and `ℝ × T³` static rows: constant sequences). -/
def LimitRowRegularReachStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ)
    (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit Z φ R C → ∀ κ : ℕ → ℕ, StrictMono κ →
    ∀ x ∈ R.flow.regularPart, (x.time : ℝ) < 0 →
      (∀ n, (Z (φ (κ n))).shiftStart ≤ (x.time : ℝ)) →
      ∃ xs : ∀ n, (Z (φ (κ n))).M, CentredLimitPointsConverge C κ (fun _ => (x.time : ℝ)) xs x

/-! ## The closer -/

/-- **(S2′) over the leaves (a), (b), (c).** Take the base rows with the entropy bound
`centredBaseEntropy`, an `𝔽`-limit `(φ ∘ κ₁ ∘ κc, R', C')` of them (`limitRowSubseqSlabLimit`),
the base change `ι` along `ξa` (leaf (a)) and the Theorem 15.50 limit `y'` along `ξa ∘ ξb`
(leaf (b), with `baseRow_split`). At `x ∈ ℛ_{<-1/2}` with tail `M`, a reach along the tail
`κ₁ ∘ (· + M)` (leaf (c)) restricted to the common sub-subsequence `κ₁ ∘ κc ∘ ξa ∘ ξb ∘ (· + M)`
converges within `C` to `x`, within `C'` to `ι x`; the two ties give the same real sequence, so
`y∞(x) = y'(ι x)`. Lines of `y'` through `ι x` pulled back by `ι⁻¹` are the claimed lines. -/
theorem centredPastTiedLines'_of_children
    (ha : CentredPastBaseChangeTransportStatement.{u} E)
    (hb : LimitRowTiedSplittingLinesStatement.{u} E)
    (hc : LimitRowRegularReachStatement.{u} E) :
    CentredPastTiedLinesStatement'.{u} E := by
  intro _ hComp hKer hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ₁ hκ₁ yinf htie _ _
  have hent' : h.BaseEntropy A := centredBaseEntropy hdim A X e y w T₀ L z p B δ D h
  obtain ⟨κc, hκc, R', C', hlim'⟩ := limitRowSubseqSlabLimit A (h.baseRow A hent')
    (h.baseRow_tolerance_tendsto A hent') (φ ∘ κ₁) (hlim.1.comp hκ₁)
  obtain ⟨ξa, hξa, ι, hιreg, hιconv⟩ := ha hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim
    (κ₁ ∘ κc) (hκ₁.comp hκc) A hent' R' C' hlim'
  obtain ⟨ξb, hξb, y', hy'tie, hy'lines⟩ := hb hComp hKer hdim A (h.baseRow A hent')
    (fun i => splittingLinearAction (B i) (poleShiftedCoordinates (y i) (z i).time (p i)))
    (h.baseRow_tolerance_tendsto A hent') (fun i => h.baseRow_split A hent' i)
    (φ ∘ κ₁ ∘ κc) R' C' hlim' ξa hξa
  have hR' : R'.times = Iic 0 := hlim'.2.1
  -- the identification `y∞ = y' ∘ ι` on `ℛ_{<-1/2}`
  have hid : ∀ (t : R.times) (t' : R'.times) (ht : (t' : ℝ) = t + 1 / 2)
      (hlt : (t : ℝ) < -1 / 2) (x : R.flow.Slice t),
      (⟨t, x⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart → ∀ a,
        yinf a ⟨t, x⟩ = y' a ⟨t', ι t t' ht hlt x⟩ := by
    intro t t' ht hlt x hx a
    obtain ⟨M, hlive, hM⟩ := htie ⟨t, x⟩ ⟨hx, hlt⟩
    have hMm : StrictMono (· + M : ℕ → ℕ) := fun _ _ hmn => Nat.add_lt_add_right hmn M
    obtain ⟨xs₀, hxs₀⟩ := hc Y (h.limitRow Y hent) φ R C hlim (κ₁ ∘ (· + M)) (hκ₁.comp hMm)
      ⟨t, x⟩ hx (by change (t : ℝ) < 0; linarith) hlive
    have hθ : StrictMono (κc ∘ ξa ∘ ξb) := hκc.comp (hξa.comp hξb)
    have hθge : ∀ n, M ≤ κc (ξa (ξb (n + M))) :=
      fun n => (Nat.le_add_left M n).trans (hθ.id_le (n + M))
    obtain ⟨ψ, hψdef⟩ : ∃ ψ : ℕ → ℕ, ∀ n, ψ n + M = κc (ξa (ξb (n + M))) :=
      ⟨fun n => κc (ξa (ξb (n + M))) - M, fun n => Nat.sub_add_cancel (hθge n)⟩
    have hψ : StrictMono ψ := by
      intro m n hmn
      have h1 : κc (ξa (ξb (m + M))) < κc (ξa (ξb (n + M))) :=
        hθ (Nat.add_lt_add_right hmn M)
      have h2 := hψdef m
      have h3 := hψdef n
      omega
    have hψeq : (κ₁ ∘ (· + M)) ∘ ψ = κ₁ ∘ κc ∘ ξa ∘ ξb ∘ (· + M) := by
      funext n
      change κ₁ (ψ n + M) = κ₁ (κc (ξa (ξb (n + M))))
      rw [hψdef]
    have hQ : ∀ ρ' : ℕ → ℕ, (κ₁ ∘ (· + M)) ∘ ψ = ρ' → ∃ xs : ∀ n, (X (φ (ρ' n))).data.M,
        CentredLimitPointsConverge C ρ' (fun _ => (t : ℝ)) xs ⟨t, x⟩ ∧
        Tendsto (fun n => centredPoleCoords B y (fun i => (z i).time) p (φ (ρ' n)) a
          ((z (φ (ρ' n))).time + 1 / 2 + t) (xs n)) atTop (𝓝 (yinf a ⟨t, x⟩)) := by
      rintro ρ' rfl
      refine ⟨fun n => xs₀ (ψ n), ?_, (hM xs₀ hxs₀ a).comp hψ.tendsto_atTop⟩
      obtain ⟨xs₁, hxs₁, hcv⟩ := hxs₀
      exact ⟨fun k => xs₁ (ψ k), fun k => hxs₁ (ψ k),
        MetricFlow.SmoothConvergence.pointConvergesWithin_reindex_comp hψ hcv⟩
    obtain ⟨xs, hxs, hT₁⟩ := hQ _ hψeq
    have hcv' := hιconv t t' ht hlt x hx (ξb ∘ (· + M)) (hξb.comp hMm) xs hxs
    have hT₂ := hy'tie ⟨t', ι t t' ht hlt x⟩ ((hιreg t t' ht hlt x).1 hx)
      (by change (t' : ℝ) < 0; rw [ht]; linarith) (· + M) hMm xs hcv' a
    refine tendsto_nhds_unique (hT₁.congr fun n => ?_) hT₂
    have htime : ∀ j : ℕ, (z j).time + 1 / 2 + (t : ℝ) = (z j).time + (t' : ℝ) :=
      fun j => by rw [ht]; ring
    change centredPoleCoords B y (fun i => (z i).time) p _ a ((z _).time + 1 / 2 + (t : ℝ))
      (xs n) = _
    rw [htime]
    rfl
  -- the lines, pulled back by `ι⁻¹`
  intro t ht x hx l
  have hlt : (t : ℝ) < -1 / 2 := ht
  let t' : R'.times := ⟨(t : ℝ) + 1 / 2, by rw [hR']; exact mem_Iic.2 (by linarith)⟩
  have htt : (t' : ℝ) = t + 1 / 2 := rfl
  have hx' : (⟨t', ι t t' htt hlt x⟩ : R'.flow.SpaceTime) ∈ R'.flow.regularPart :=
    (hιreg t t' htt hlt x).1 hx
  obtain ⟨γ', hγ0, hγreg, hγlip, hγcal⟩ :=
    hy'lines ⟨t', ι t t' htt hlt x⟩ hx' (by change (t : ℝ) + 1 / 2 < 0; linarith) l
  have hreg : ∀ σ, (⟨t, (ι t t' htt hlt).symm (γ' σ)⟩ : R.flow.SpaceTime) ∈
      R.flow.regularPart := fun σ =>
    (hιreg t t' htt hlt _).2 (by rw [IsometryEquiv.apply_symm_apply]; exact hγreg σ)
  refine ⟨fun σ => (ι t t' htt hlt).symm (γ' σ), ?_, hreg, ?_, fun σ => ?_⟩
  · change (ι t t' htt hlt).symm (γ' 0) = x
    rw [hγ0]
    exact IsometryEquiv.symm_apply_apply _ x
  · refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [IsometryEquiv.dist_eq]
    exact hγlip.dist_le_mul a b
  · change yinf l ⟨t, (ι t t' htt hlt).symm (γ' σ)⟩ = yinf l ⟨t, x⟩ + σ
    rw [hid t t' htt hlt _ (hreg σ) l, hid t t' htt hlt x hx l, IsometryEquiv.apply_symm_apply]
    exact hγcal σ

end RicciFlow.Bamler.Structure
