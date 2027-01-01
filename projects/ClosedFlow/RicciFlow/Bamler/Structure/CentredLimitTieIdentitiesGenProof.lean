/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredWindowRowPoleKernelBoundGenProof
import RicciFlow.Bamler.Structure.CentredBaseKernelChartSliceIdentificationGenProof
import RicciFlow.Bamler.Structure.CentredLimitWindowCoordinateGenProof
import RicciFlow.Bamler.Structure.ChartSliceIdentitiesLimitProof
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingGramProof
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingFrontier

/-! # Child (a2) of the fiber survival in dimension `n`, the identities of the tied limit

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7127–7131 and 7138 (`Lem_conv_P_star`, `Thm_limit_from_strong_splitting`,
`eq_y_infty_identities`). Target: `CentredLimitTieIdentitiesStatementGen E n`
(`CentredLimitFiberSurvivalGenProof.lean:140`). Units and pointing as there: the rows
`CentredSplitRowsGen.pastLimitRow` are pointed at `(pᵢ, sᵢ + 1/2)`, shifted time `t` is row
time `sᵢ + 1/2 + t`, and the centre `(pᵢ, sᵢ)` sits at `t = -1/2`.

## Classification of the `n = 4` tree

At `n = 4` the target is `centredLimitTieIdentities` (`Prop171FourFrontierV12.lean:35`)
`= centredLimitTieIdentities_of_children` (`CentredLimitTieIdentitiesProof.lean:181`) over

* 7a-2(i) `CentredLimitTieSpaceTimeStatement` (`CentredLimitTieIdentitiesProof.lean:101`), on
  `CentredPastRows`: **port**, `CentredLimitTieSpaceTimeStatementGen` below. Its `n = 4` proof
  `centredLimitTieSpaceTime_of_prime` (`CentredLimitPastSplittingPrime.lean:424`) reads
  the slice child (Gen: `centredLimitTieSpaceTimeSliceGen`, proved, J205), the point-tie pinning
  (Gen: `CentredLimitPointTieGen.eq_of_coordinateLimit`) and the primed past splitting
  (`centredLimitPastSplitting'_of_kernelFloor`, `:211`), whose Gen ingredients are all proved:
  the kernel floor `centredBaseKernelFloorGen`, the split rows `pastSplitRow`,
  `pastSplitRow_split`, `pastBaseSlice`, `coordinateLimit_pastBaseSlice_iff` (J-window Gen port)
  and the bare-`LimitRow`, any-`k` Gram and Hessian children `strongSplittingSliceGram`,
  `strongSplittingSliceHessian_of_two_le` (**reused unchanged**, `2 ≤ n`).
* 7a-2(ii) `ChartSliceIdentitiesLimitStatement` (`CentredLimitTieIdentitiesProof.lean:158`):
  generic (any `d`, any `k`), **reused unchanged**, proved (`chartSliceIdentitiesLimit`).

So the target is proved here with no open children. Port dictionary: `h.limitRow ↦
h.pastLimitRow`, `Fin 2 ↦ Fin (n - 2)`, `c.dim = 4 ↦ c.dim = n`,
`centredPoleCoords B y (fun i => (z i).time) p ↦ centredPoleCoordsGen B y s p`, the slice-time
binder `s` renamed `t`.

Also: (a1) `centredLimitSplitTieGen_of_pointwise` over (a1-P) alone, and
`centredLimitFiberSurvivalGen_of_pointwise_tube` over (a1-P) and (a3).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection (hessTensorAt)
open DifferentialGeometry.Geometry.Operator (gradientFun)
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

/-! ## The space-time extension of the tied limit -/

/-- **7a-2(i) in dimension `n`: the space-time extension of the tied limit** (port of
`CentredLimitTieSpaceTimeStatement`, `CentredLimitTieIdentitiesProof.lean:101`; Bamler III lines
7127–7131). With all binders of (a2): for every tied `y∞` along `κ ∘ κ'` and every regular
chart `c` of dimension `n` with `-1/2` an interior chart time, there are `ε > 0` with
`[-1/2 - ε, -1/2 + ε] ⊆ c.times` and `Ψ : Fin (n - 2) → c.Carrier → ℝ → ℝ`, jointly smooth on
`c.Carrier × (-1/2 - ε, -1/2 + ε)`, equal to `y∞ ∘ c(·, -1/2)` at time `-1/2`, whose slices at
every `t ∈ (-1/2 - ε, -1/2)` have orthonormal gradients and vanishing Hessians for `g'_t`.
*Paper check.* `n = 2`: `Fin 0`, only `ε` and the (empty) `Ψ` remain. `n = 3`: one coordinate. -/
def CentredLimitTieSpaceTimeStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times), c₀.dim = n → Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times →
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun j => p (φ (κ j)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∀ κ' : ℕ → ℕ, StrictMono κ' → ∀ yfun : Fin (n - 2) → R.flow.SpaceTime → ℝ,
    CentredLimitSplitTieGen C (κ ∘ κ') yfun →
    ∀ (c : R.flow.RegularChart) (hc : (-1 / 2 : ℝ) ∈ c.times),
      (-1 / 2 : ℝ) ∈ interior c.times → c.dim = n →
      ∀ [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim)))],
      ∃ Ψ : Fin (n - 2) → c.Carrier → ℝ → ℝ, ∃ ε : ℝ, 0 < ε ∧
        Icc (-1 / 2 - ε) (-1 / 2 + ε) ⊆ c.times ∧
        (∀ a, ContMDiffOn ((𝓡 c.dim).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (Ψ a))
          (univ ×ˢ Ioo (-1 / 2 - ε) (-1 / 2 + ε))) ∧
        (∀ a q', Ψ a q' (-1 / 2) = yfun a (c.toSpaceTime (q', ⟨-1 / 2, hc⟩))) ∧
        ∀ t ∈ Ioo (-1 / 2 - ε) (-1 / 2),
          (∀ a b q', (c.metric t).inner q'
            (gradientFun (c.metric t) (fun q'' => Ψ a q'' t) q')
            (gradientFun (c.metric t) (fun q'' => Ψ b q'' t) q') = if a = b then 1 else 0) ∧
          ∀ a q', hessTensorAt (c.metric t) (fun q'' => Ψ a q'' t) q' = 0

/-- **7a-2(i) in dimension `n`, proved** (port of `centredLimitTieSpaceTime_of_prime`,
`CentredLimitPastSplittingPrime.lean:424`, with the primed past splitting inlined). The slice
child gives `Ψ`, the reach and the slice coordinate limits; the tie pins `Ψ(·, -1/2)`; at
`t < -1/2` the kernel floor turns the slice convergence into one of the split rows, where the
Gram and Hessian children of Theorem 15.50 apply to every coordinate limit. -/
theorem centredLimitTieSpaceTimeGen {n : ℕ} : CentredLimitTieSpaceTimeStatementGen.{u} E n := by
  intro _ hdim hn A X y s p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀ hc₀t hconv
    κ' hκ' yfun htie c hc hci hcd _
  obtain ⟨Ψ, ε, hε, hsub, hsm, ⟨Lc₀, hreach, κ'', hκ'', hL₀⟩, hsl⟩ :=
    centredLimitTieSpaceTimeSliceGen hdim hn A X y s p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀
      hc₀ hc₀t hconv κ' hκ' c hc hci hcd
  refine ⟨Ψ, ε, hε, hsub, hsm, fun a q' => ?_, fun t ht => ?_⟩
  · have hpt : CentredLimitPointTieGen C (κ ∘ κ')
        (fun a => yfun a (c.toSpaceTime (q', ⟨-1 / 2, hc⟩)))
        (c.toSpaceTime (q', ⟨-1 / 2, hc⟩)) :=
      fun xs hxs a => (htie c hc hci hcd).2 q' xs hxs a
    exact (congrFun (hpt.eq_of_coordinateLimit hκ'' Lc₀ q' (hreach q') hL₀) a).symm
  · obtain ⟨Lc, ψ, hψ, hL⟩ := hsl t ht
    have htc : t ∈ c.times := hsub ⟨ht.1.le, by linarith [ht.2]⟩
    have hden := centredBaseKernelFloorGen hdim hn A X y s p B δ D h Y hent φ R C hlim c t htc
      ht.2 Lc
    have hL1 := (h.coordinateLimit_pastBaseSlice_iff Lc hden ψ _).2 hL
    exact ⟨strongSplittingSliceGram (E := E) (n - 2) A (h.pastSplitRow Y hent)
        (centredPoleCoordsGen B y s p) h.tol_tendsto (h.pastSplitRow_split Y hent) φ hlim.1
        (t + 1 / 2) (by linarith [ht.2]) c.dim c.Carrier (c.metric t) (by omega)
        (h.pastBaseSlice Lc hden) ψ hψ _ hL1,
      strongSplittingSliceHessian_of_two_le (E := E) (k := n - 2) (by omega) A
        (h.pastSplitRow Y hent) (centredPoleCoordsGen B y s p) h.tol_tendsto
        (h.pastSplitRow_split Y hent) φ hlim.1 (t + 1 / 2) (by linarith [ht.2]) c.dim
        c.Carrier (c.metric t) (by omega) (h.pastBaseSlice Lc hden) ψ hψ _ hL1⟩

/-! ## The assembly -/

/-- **(a2) over 7a-2(i)** (port of `centredLimitTieIdentities_of_children`,
`CentredLimitTieIdentitiesProof.lean:181`, with the generic 7a-2(ii) `chartSliceIdentitiesLimit`
plugged in). -/
theorem centredLimitTieIdentitiesGen_of_spaceTime {n : ℕ}
    (hS : CentredLimitTieSpaceTimeStatementGen.{u} E n) :
    CentredLimitTieIdentitiesStatementGen.{u} E n := by
  intro _ hdim hn A X y s p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀ hc₀t hconv
    κ' hκ' yfun htie c hc hci hcd _
  obtain ⟨Ψ, ε, hε, hsub, hsm, heq, hid⟩ := hS hdim hn A X y s p B δ D h Y hent φ R C
    hlim κ hκ c₀ q₀ hq₀ hc₀ hc₀t hconv κ' hκ' yfun htie c hc hci hcd
  have hfun : ∀ a, (fun q'' => yfun a (c.toSpaceTime (q'', ⟨-1 / 2, hc⟩))) =
      fun q'' => Ψ a q'' (-1 / 2) := fun a => funext fun q'' => (heq a q'').symm
  obtain ⟨hG, hH⟩ := chartSliceIdentitiesLimit c.dim c.Carrier c.metric c.times c.isRicciFlowOn
    (n - 2) Ψ (-1 / 2) ε hε hsub hsm hid
  refine ⟨fun a b q' => ?_, fun a q' => ?_⟩
  · rw [hfun a, hfun b]
    exact hG a b q'
  · rw [hfun a]
    exact hH a q'

/-- **Child (a2), 7a-2 in dimension `n`, with no open children.** -/
theorem centredLimitTieIdentitiesGen {n : ℕ} : CentredLimitTieIdentitiesStatementGen.{u} E n :=
  centredLimitTieIdentitiesGen_of_spaceTime centredLimitTieSpaceTimeGen

/-! ## Corollaries -/

/-- **Child (a1) over (a1-P) alone** ((a1-S) `centredLimitSplitSmoothGen` is proved). -/
theorem centredLimitSplitTieGen_of_pointwise {n : ℕ}
    (hpt : CentredLimitSplitPointwiseStatementGen.{u} E n) :
    CentredLimitSplitTieStatementGen.{u} E n :=
  centredLimitSplitTieGen_of_children hpt centredLimitSplitSmoothGen

/-- **The fiber survival (a) in dimension `n` over (a1-P) and (a3).** -/
theorem centredLimitFiberSurvivalGen_of_pointwise_tube {n : ℕ}
    (hpt : CentredLimitSplitPointwiseStatementGen.{u} E n)
    (htube : CentredLimitFiberTubeSurvivalStatementGen.{u} E n) :
    CentredLimitFiberSurvivalStatementGen.{u} E n :=
  centredLimitFiberSurvivalGen_of_children (centredLimitSplitTieGen_of_pointwise hpt)
    centredLimitTieIdentitiesGen htube

end RicciFlow.Bamler.Structure
