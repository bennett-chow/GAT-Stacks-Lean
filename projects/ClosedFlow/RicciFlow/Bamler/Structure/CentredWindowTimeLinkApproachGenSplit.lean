/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredWindowTimeLinkGenSplit
import RicciFlow.Bamler.Structure.RepointedKernelDensityPointLimitChildren
import RicciFlow.Bamler.Structure.RegularChartWorldlineUniqueProof
import RicciFlow.Bamler.Structure.Thm1560RegularKernelApproxProof
import RicciFlow.Bamler.Structure.Thm1560RowCentreVaryingProof
import RicciFlow.Bamler.Structure.CentredBaseKernelChartSliceIdentification
import RicciFlow.Bamler.Structure.CentredBaseKernelChartTimeShiftForward

/-! # (TL-b-Gen) the approach of `u'` to `yinf(q')` at `-1/2`, split into row worldline and
row time-Lipschitz bound

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, line 7131 (`∂_t y_∞ = 0` on
`ℛ_{<-1/2}`); Bamler II Theorem 9.31(b),(c). Target: the frozen (TL-b-Gen)
`CentredWindowTimeLinkApproachStatementGen` (`CentredWindowTimeLinkGenSplit.lean:163`, J371), job
J383. `centredWindowTimeLinkApproachGen_of_children` proves it over the two children below;
(TL-b1-Gen) is PROVED here (`centredWindowTimeLinkWorldlineRowsGen`), so
`centredWindowTimeLinkApproachGen_of_rowLipschitz` closes (TL-b-Gen) over (TL-b2-Gen) alone.

* (TL-b1-Gen) `CentredWindowTimeLinkWorldlineRowsStatementGen`: one row sequence `xⱼ` (along
  `κ ∘ κ'`) converges within `C` at shifted time `-1/2` to `c(q', -1/2)` and at every shifted time
  `τ ∈ (τ₀, -1/2)` to `c''(b, τ)`, for some `τ₀ ∈ (t, -1/2)`;
* (TL-b2-Gen) `CentredWindowTimeLinkWorldlineRowLipschitzStatementGen`: along
  `σ = κ ∘ κ' ∘ ψ ∘ ξ`, for every row sequence with the convergence of (TL-b1), the row
  coordinates read at `sᵢ + 1/2 + τ` and at `sᵢ = sᵢ + 1/2 - 1/2` differ by at most
  `K (-1/2 - τ)` eventually, with `K` uniform in `τ ∈ (τ₀, -1/2)`.

The glue (proved here, no analysis): pass `xⱼ` to the subsequence `ψ ∘ ξ`
(`centredLimitPointsConverge_comp`); `c''(b, τ)` is a regular point at a time `< -1/2`, so the
tie `htie'` gives `u'(c''(b, τ))` as the limit of the coordinates at `sᵢ + 1/2 + τ`; the tie
`htie` (along `κ ∘ κ'`, then along `ψ ∘ ξ`) gives `yinf(q')` as the limit at `sᵢ`; (TL-b2) and
closedness give `|u'(c''(b, τ)) - yinf(q')| ≤ K (-1/2 - τ)`, which is `< ε` for `τ` near `-1/2`.

Note: `u'` itself is constant along the worldline at open times `< -1/2` (`hS.timeConst`), so a
time-Lipschitz bound on `u'` is vacuous; the content is the link between the two ties, carried by
the rows (TL-b2).

## Refutation pass

* `n = 2` (`Fin 0`): both children are trivial in their coordinate content ((TL-b2) is over
  `a : Fin 0`; (TL-b1) is the existence of converging rows, Bamler II 9.31).
* Static flat `ℝⁿ`, rows equal to the limit, `y` the last `n - 2` coordinates: the constant
  sequence `xⱼ = b` converges at every time, and the coordinates do not depend on time (`K = 0`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection (hessTensorAt)
open DifferentialGeometry.Geometry.Operator (gradientFun)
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

/-! ## The children (binders of (TL-b-Gen) before its conclusion) -/

/-- **Child (TL-b1-Gen): a row sequence converging along the link worldline near `-1/2`**
(Bamler II Theorem 9.31(b),(c), smooth convergence on `ℛ` and its time vector field; Bamler III
line 7131).

*TeX.* There are `τ₀ ∈ (t, -1/2)` and `xⱼ ∈ M_{φ(κ(κ'(j)))}` with `(xⱼ, -1/2) → c(q', -1/2)` and
`(xⱼ, τ) → c''(b, τ)` within `C` for every `τ ∈ (τ₀, -1/2)`.

*Why true.* `c''(b, -1/2) = c(q', -1/2)` is regular (`-1/2` is an interior time of `c`) and the
worldline `c''(b, [τ₀, -1/2])` is a compact subset of `ℛ` for `τ₀ ∈ (t, -1/2)` (open chart times).
On a neighbourhood of it the rows converge smoothly through time-preserving maps pulling `∂_t` back
to approximately `∂_𝔱` (Bamler II 9.31); take `xⱼ` the row point over `c(q', -1/2)`; its row
worldline follows the integral curve of `∂_𝔱`, which is the chart worldline `c''(b, ·)` (regular
chart, worldline uniqueness), uniformly on `[τ₀, -1/2]` once `τ₀` is close to `-1/2`.
*Size.* 120–180 (point convergence transported along `∂_𝔱`; compare the proved
`centredLimitWindowLinkTransportGen` at `-5/8`). -/
def CentredWindowTimeLinkWorldlineRowsStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], EpsRegCodimTwoDomainStatement.{u} E →
  Module.finrank ℝ E = n → 2 ≤ n →
  ∀ [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))]
    (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C →
    (∀ (c : R.flow.RegularChart) (t : ℝ), t ∈ c.times → t < -1 / 2 → c.dim = n →
      ∀ q, metricRm04At (c.metric t) q = 0) →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times) (hc₀d : c₀.dim = n) (hc₀t : Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times),
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun j => p (φ (κ j)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∀ κ' : ℕ → ℕ, StrictMono κ' → ∀ (c : R.flow.RegularChart) (q : c.Carrier)
      (hq : (-1 / 2 : ℝ) ∈ c.times) (yinf : Fin (n - 2) → c.Carrier → ℝ),
      c.dim = n → (-1 / 2 : ℝ) ∈ interior c.times →
      c.toSpaceTime (q, ⟨-1 / 2, hq⟩) = c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩) →
      (∀ a, ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (yinf a)) →
      (∀ [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim)))],
        (∀ a b q', (c.metric (-1 / 2)).inner q' (gradientFun (c.metric (-1 / 2)) (yinf a) q')
          (gradientFun (c.metric (-1 / 2)) (yinf b) q') = if a = b then 1 else 0) ∧
        ∀ a q', hessTensorAt (c.metric (-1 / 2)) (yinf a) q' = 0) →
      (∀ a, yinf a q = 0) →
      (∀ (q' : c.Carrier) (xs : ∀ j, (X (φ (κ (κ' j)))).data.M),
        CentredLimitPointsConverge C (κ ∘ κ') (fun _ => -1 / 2) xs
          (c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) →
        ∀ a, Tendsto (fun j => centredSplitCoordGen (B (φ (κ (κ' j)))) (y (φ (κ (κ' j))))
          (s (φ (κ (κ' j)))) (p (φ (κ (κ' j)))) a (xs j)) atTop (𝓝 (yinf a q'))) →
      (∀ r : ℝ, IsCompact ({q' | ∀ a, yinf a q' = 0} ∩
        closure (riemannianBallOf (c.metric (-1 / 2)) q r))) →
      (∀ q' : c.Carrier, (∀ a, yinf a q' = 0) → ∀ t ∈ Ioo (-3 / 4 : ℝ) (-1 / 4),
        ∃ (c' : R.flow.RegularChart) (q'' : c'.Carrier) (h₁ : (-1 / 2 : ℝ) ∈ c'.times),
          t ∈ c'.times ∧ uIcc t (-1 / 2) ⊆ c'.times ∧
          c'.toSpaceTime (q'', ⟨-1 / 2, h₁⟩) = c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) →
    ∀ (Lc : SliceConvergence (h.pastLimitRow Y hent) φ (-5 / 8)
        (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))),
      (∀ x : windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t),
        CentredLimitPointsConverge C (κ ∘ κ') (fun _ => -5 / 8)
          (fun j => Lc.chart ((κ ∘ κ') j) x)
          (((x : SliceManifold R.flow (-5 / 8) n) : R.flow.regularPart) : R.flow.SpaceTime)) →
    ∀ (ψ : ℕ → ℕ), StrictMono ψ →
    ∀ yS : Fin (n - 2) → windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t) →
        ℝ,
      Lc.CoordinateLimit (centredPoleCoordsGen B y s p) (κ ∘ κ' ∘ ψ) yS →
      (∀ a b x, (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t)).inner x
        (gradientFun (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))
          (yS a) x)
        (gradientFun (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))
          (yS b) x) = if a = b then 1 else 0) →
      (∀ a x, hessTensorAt (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))
        (yS a) x = 0) →
    ∀ ξ : ℕ → ℕ, StrictMono ξ → ∀ (u' : Fin (n - 2) → R.flow.SpaceTime → ℝ)
      (Ψ : ∀ t, EuclideanSpace ℝ (Fin (n - 2)) → R.flow.Slice t → R.flow.Slice t),
      (∀ x ∈ pastRegularPart R.flow,
        CentredLimitPointTieAtGen C ((κ ∘ κ' ∘ ψ) ∘ ξ) (x.time : ℝ) (fun a => u' a x) x) →
      IsPastSpacetimeSplittingGen R.flow u' Ψ →
    ∀ (q' : c.Carrier) (c'' : R.flow.RegularChart) (b : c''.Carrier) (t : ℝ)
      (_ht : t ∈ c''.times) (h₁ : (-1 / 2 : ℝ) ∈ c''.times), t ∈ Ioo (-3 / 4 : ℝ) (-1 / 2) →
      Icc t (-1 / 2) ⊆ c''.times →
      c''.toSpaceTime (b, ⟨-1 / 2, h₁⟩) = c.toSpaceTime (q', ⟨-1 / 2, hq⟩) →
      ∃ τ₀ ∈ Ioo t (-1 / 2), ∃ xs : ∀ j, (X (φ (κ (κ' j)))).data.M,
        CentredLimitPointsConverge C (κ ∘ κ') (fun _ => -1 / 2) xs
          (c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) ∧
        ∀ (τ : ℝ) (hτ : τ ∈ c''.times), τ ∈ Ioo τ₀ (-1 / 2) →
          CentredLimitPointsConverge C (κ ∘ κ') (fun _ => τ) xs (c''.toSpaceTime (b, ⟨τ, hτ⟩))

/-- **Child (TL-b2-Gen): the row coordinates along a converging row worldline are uniformly
time-Lipschitz up to `-1/2`** (Bamler III Prop 12.21, `Lem_conv_P_star`, line 7131; Bamler II
Theorem 9.31; the same route as the proved `centredLimitWindowLinkTimeLipschitzGen`).

*TeX.* Along `σ = κ ∘ κ' ∘ ψ ∘ ξ`, if `(xⱼ, -1/2) → c(q', -1/2)` and `(xⱼ, τ) → c''(b, τ)` for every
`τ ∈ (τ₀, -1/2)`, `τ₀ ∈ (t, -1/2)`, then there is `K` such that for every `a` and
`τ ∈ (τ₀, -1/2)`, eventually `|uⱼ(sⱼ + 1/2 + τ, xⱼ) - uⱼ(sⱼ, xⱼ)| ≤ K (-1/2 - τ)`, where
`uⱼ = Bⱼ (yⱼ - yⱼ(pⱼ, sⱼ))`.

*Why true.* `∂_t uⱼ = Bⱼ Δ yⱼ` at the fixed point `xⱼ`. The closed worldline segment
`c''(b, [τ₀, -1/2])` is compact in `ℛ` (`τ₀` and the times up to `-1/2` are open chart times of
`c''` or `c`), the rows have a uniform curvature-radius floor on a neighbourhood of it (smooth
convergence), the row worldline of `xⱼ` over `[τ, -1/2]` stays in that neighbourhood for large `j`
(convergence at every time plus the floor), and the coordinates are locally bounded there (tie at
`-1/2`, gradient bound); interior parabolic estimates bound `|Δ uⱼ|` by a `K` independent of `j`
and `τ`; the mean value theorem in time gives the bound.
*Size.* 150–250 (port of the `CentredLimitWindowLinkCoordSupGenPort` row bound to the points `xⱼ`).
-/
def CentredWindowTimeLinkWorldlineRowLipschitzStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], EpsRegCodimTwoDomainStatement.{u} E →
  Module.finrank ℝ E = n → 2 ≤ n →
  ∀ [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))]
    (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C →
    (∀ (c : R.flow.RegularChart) (t : ℝ), t ∈ c.times → t < -1 / 2 → c.dim = n →
      ∀ q, metricRm04At (c.metric t) q = 0) →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times) (hc₀d : c₀.dim = n) (hc₀t : Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times),
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun j => p (φ (κ j)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∀ κ' : ℕ → ℕ, StrictMono κ' → ∀ (c : R.flow.RegularChart) (q : c.Carrier)
      (hq : (-1 / 2 : ℝ) ∈ c.times) (yinf : Fin (n - 2) → c.Carrier → ℝ),
      c.dim = n → (-1 / 2 : ℝ) ∈ interior c.times →
      c.toSpaceTime (q, ⟨-1 / 2, hq⟩) = c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩) →
      (∀ a, ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (yinf a)) →
      (∀ [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim)))],
        (∀ a b q', (c.metric (-1 / 2)).inner q' (gradientFun (c.metric (-1 / 2)) (yinf a) q')
          (gradientFun (c.metric (-1 / 2)) (yinf b) q') = if a = b then 1 else 0) ∧
        ∀ a q', hessTensorAt (c.metric (-1 / 2)) (yinf a) q' = 0) →
      (∀ a, yinf a q = 0) →
      (∀ (q' : c.Carrier) (xs : ∀ j, (X (φ (κ (κ' j)))).data.M),
        CentredLimitPointsConverge C (κ ∘ κ') (fun _ => -1 / 2) xs
          (c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) →
        ∀ a, Tendsto (fun j => centredSplitCoordGen (B (φ (κ (κ' j)))) (y (φ (κ (κ' j))))
          (s (φ (κ (κ' j)))) (p (φ (κ (κ' j)))) a (xs j)) atTop (𝓝 (yinf a q'))) →
      (∀ r : ℝ, IsCompact ({q' | ∀ a, yinf a q' = 0} ∩
        closure (riemannianBallOf (c.metric (-1 / 2)) q r))) →
      (∀ q' : c.Carrier, (∀ a, yinf a q' = 0) → ∀ t ∈ Ioo (-3 / 4 : ℝ) (-1 / 4),
        ∃ (c' : R.flow.RegularChart) (q'' : c'.Carrier) (h₁ : (-1 / 2 : ℝ) ∈ c'.times),
          t ∈ c'.times ∧ uIcc t (-1 / 2) ⊆ c'.times ∧
          c'.toSpaceTime (q'', ⟨-1 / 2, h₁⟩) = c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) →
    ∀ (Lc : SliceConvergence (h.pastLimitRow Y hent) φ (-5 / 8)
        (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))),
      (∀ x : windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t),
        CentredLimitPointsConverge C (κ ∘ κ') (fun _ => -5 / 8)
          (fun j => Lc.chart ((κ ∘ κ') j) x)
          (((x : SliceManifold R.flow (-5 / 8) n) : R.flow.regularPart) : R.flow.SpaceTime)) →
    ∀ (ψ : ℕ → ℕ), StrictMono ψ →
    ∀ yS : Fin (n - 2) → windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t) →
        ℝ,
      Lc.CoordinateLimit (centredPoleCoordsGen B y s p) (κ ∘ κ' ∘ ψ) yS →
      (∀ a b x, (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t)).inner x
        (gradientFun (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))
          (yS a) x)
        (gradientFun (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))
          (yS b) x) = if a = b then 1 else 0) →
      (∀ a x, hessTensorAt (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))
        (yS a) x = 0) →
    ∀ ξ : ℕ → ℕ, StrictMono ξ → ∀ (u' : Fin (n - 2) → R.flow.SpaceTime → ℝ)
      (Ψ : ∀ t, EuclideanSpace ℝ (Fin (n - 2)) → R.flow.Slice t → R.flow.Slice t),
      (∀ x ∈ pastRegularPart R.flow,
        CentredLimitPointTieAtGen C ((κ ∘ κ' ∘ ψ) ∘ ξ) (x.time : ℝ) (fun a => u' a x) x) →
      IsPastSpacetimeSplittingGen R.flow u' Ψ →
    ∀ (q' : c.Carrier) (c'' : R.flow.RegularChart) (b : c''.Carrier) (t : ℝ)
      (_ht : t ∈ c''.times) (h₁ : (-1 / 2 : ℝ) ∈ c''.times), t ∈ Ioo (-3 / 4 : ℝ) (-1 / 2) →
      Icc t (-1 / 2) ⊆ c''.times →
      c''.toSpaceTime (b, ⟨-1 / 2, h₁⟩) = c.toSpaceTime (q', ⟨-1 / 2, hq⟩) →
      ∀ τ₀ ∈ Ioo t (-1 / 2), ∀ xs : ∀ j, (X (φ (((κ ∘ κ' ∘ ψ) ∘ ξ) j))).data.M,
        CentredLimitPointsConverge C ((κ ∘ κ' ∘ ψ) ∘ ξ) (fun _ => -1 / 2) xs
          (c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) →
        (∀ (τ : ℝ) (hτ : τ ∈ c''.times), τ ∈ Ioo τ₀ (-1 / 2) →
          CentredLimitPointsConverge C ((κ ∘ κ' ∘ ψ) ∘ ξ) (fun _ => τ) xs
            (c''.toSpaceTime (b, ⟨τ, hτ⟩))) →
        ∃ K : ℝ, ∀ a, ∀ τ ∈ Ioo τ₀ (-1 / 2), ∀ᶠ j in atTop,
          |centredPoleCoordsGen B y s p (φ (((κ ∘ κ' ∘ ψ) ∘ ξ) j)) a
              (s (φ (((κ ∘ κ' ∘ ψ) ∘ ξ) j)) + 1 / 2 + τ) (xs j) -
            centredPoleCoordsGen B y s p (φ (((κ ∘ κ' ∘ ψ) ∘ ξ) j)) a
              (s (φ (((κ ∘ κ' ∘ ψ) ∘ ξ) j)) + 1 / 2 + -1 / 2) (xs j)| ≤ K * (-1 / 2 - τ)

/-! ## (TL-b1-Gen), proved -/

/-- Every limit row starts at or below `-1` (copy of the private `wltg_shiftStart_le`). -/
private theorem tlab_shiftStart_le {Y : ℝ} (Z : LimitRow.{u} E Y) : Z.shiftStart ≤ -1 := by
  have h0 := Z.tolerance_mem.1
  have h1 : 1 ≤ Z.tolerance⁻¹ := (one_le_inv₀ h0).2 Z.tolerance_mem.2.le
  simp only [LimitRow.shiftStart, splittingStart, one_pow, mul_one, zero_sub]
  linarith

/-- **Converging row points at the time of a limit point** (Bamler II, existence of converging
sequences): for a point `z` of the limit at a time in `[-1, 0)` and any `κ`, there are row points
`xₙ` with `(xₙ, 𝔱(z)) → z` within `C` along `κ`. From `exists_limitRowPointConverges`
(times eventually `𝔱(z)`), a tail (`centredLimitPointsConverge_of_tail`) and a reindexing. -/
theorem tlab_exists_rows_at_time [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) (z : R.flow.SpaceTime)
    (hz0 : (z.time : ℝ) < 0) (hz1 : -1 ≤ (z.time : ℝ)) {κ : ℕ → ℕ} (hκ : StrictMono κ) :
    ∃ x : ∀ n, (Z (φ (κ n))).M, CentredLimitPointsConverge C κ (fun _ => (z.time : ℝ)) x z := by
  obtain ⟨a, ha, hT⟩ := exists_limitRowPointConverges hZ z
  obtain ⟨M, hM⟩ := eventually_atTop.1 hT
  have h1 : CentredLimitPointsConverge C id (fun k => ((a k).time : ℝ))
      (fun k => (a k).point.val) z := ha.along
  have hM' : StrictMono fun k : ℕ => k + M := fun _ _ hij => Nat.add_lt_add_right hij M
  have h2 := centredLimitPointsConverge_comp_sliceId h1 hM'
  have hs : ((fun k => ((a k).time : ℝ)) ∘ fun k => k + M) = fun _ => (z.time : ℝ) :=
    funext fun k => hM _ (Nat.le_add_left M k)
  rw [hs] at h2
  have h3 : CentredLimitPointsConverge C id (fun _ => (z.time : ℝ))
      (fun k => (a k).point.val) z :=
    centredLimitPointsConverge_of_tail (σ := id) hz0
      (fun _ => ⟨(tlab_shiftStart_le _).trans hz1, hz0.le⟩) M h2
  exact ⟨fun k => (a (κ k)).point.val, centredLimitPointsConverge_comp h3 hκ⟩

/-- **(TL-b1-Gen), proved for every `n`.** `c''(b, -1/2) = c(q', -1/2)` is regular, so `-1/2` is
an open time of `c''`, and so is every time of `(t, -1/2)`; as `𝔱 < 0` these are interior
chart times. Take row points converging at the midpoint `τ₀` of `(t, -1/2)` to `c''(b, τ₀)`
(`tlab_exists_rows_at_time`) and carry them forward along the worldline with the proved
`limitRowWorldlineForwardTransport`. -/
theorem centredWindowTimeLinkWorldlineRowsGen (n : ℕ) :
    CentredWindowTimeLinkWorldlineRowsStatementGen.{u} E n := by
  intro _ _ _ _ _ A X y s p B δ D h Y hent φ R C hlim _ κ hκ c₀ q₀ hq₀ hc₀d hc₀t _ κ' hκ'
    c q hq yinf _ hint _ _ _ _ _ _ _ Lc _ ψ _ yS _ _ _ ξ _ u' Ψ _ _ q' c'' b t _ h₁ htw hIcc hend
  have hreg12 : R.flow.IsRegularPoint (c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) :=
    c.isRegularPoint (q', ⟨-1 / 2, hq⟩)
      (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hint))
  have ho12 : (-1 / 2 : ℝ) ∈ c''.openTimes :=
    RegularChart.mem_openTimes_of_isRegularPoint c'' (b, ⟨-1 / 2, h₁⟩) (hend ▸ hreg12)
  have hO : Ioo t (-1 / 2) ⊆ c''.openTimes :=
    regularChart_Ioo_subset_openTimes c'' (Ioo_subset_Icc_self.trans hIcc)
  have hin : ∀ τ ∈ Ioc t (-1 / 2), τ ∈ interior c''.times := by
    intro τ hτ
    have hτO : τ ∈ c''.openTimes := by
      rcases eq_or_lt_of_le hτ.2 with h' | h'
      · rw [h']
        exact ho12
      · exact hO ⟨hτ.1, h'⟩
    have hR : R.times ∈ 𝓝 τ := by
      rw [hlim.2.1]
      exact Iic_mem_nhds (by linarith [hτ.2])
    have h' := hτO.2
    rw [nhdsWithin_eq_nhds.2 hR] at h'
    exact mem_interior_iff_mem_nhds.2 h'
  have hτ₀ : (t + -1 / 2) / 2 ∈ Ioo t (-1 / 2) := ⟨by linarith [htw.2], by linarith [htw.2]⟩
  have hτ₀m : (t + -1 / 2) / 2 ∈ c''.times := hIcc (Ioo_subset_Icc_self hτ₀)
  have hstart : ∀ m, (h.pastLimitRow Y hent (φ ((κ ∘ κ') m))).shiftStart ≤ (t + -1 / 2) / 2 :=
    fun m => (tlab_shiftStart_le _).trans (by linarith [htw.1, hτ₀.1])
  obtain ⟨xs, hxs⟩ := tlab_exists_rows_at_time hlim (c''.toSpaceTime (b, ⟨_, hτ₀m⟩))
    (by change (t + -1 / 2) / 2 < 0; linarith [hτ₀.2])
    (by change -1 ≤ (t + -1 / 2) / 2; linarith [htw.1]) (hκ.comp hκ')
  have htr : ∀ (τ : ℝ) (hτ : τ ∈ c''.times), τ ∈ Icc ((t + -1 / 2) / 2) (-1 / 2) →
      CentredLimitPointsConverge C (κ ∘ κ') (fun _ => τ) xs (c''.toSpaceTime (b, ⟨τ, hτ⟩)) :=
    fun τ hτ hτI => limitRowWorldlineForwardTransport Y (h.pastLimitRow Y hent)
      (h.pastLimitRow_tolerance_tendsto Y hent) φ R C hlim (κ ∘ κ') (hκ.comp hκ') xs c'' b _ τ
      hτ₀m hτ hτI.1 (fun σ hσ => hin σ ⟨by linarith [hσ.1, hτ₀.1], hσ.2.trans hτI.2⟩)
      hstart hxs
  refine ⟨(t + -1 / 2) / 2, hτ₀, xs, ?_, fun τ hτ hτI => htr τ hτ ⟨hτI.1.le, hτI.2.le⟩⟩
  have h12 := htr (-1 / 2) h₁ ⟨hτ₀.2.le, le_rfl⟩
  rwa [hend] at h12

/-! ## The glue -/

/-- **(TL-b-Gen) over (TL-b1-Gen) and (TL-b2-Gen).** Pass the rows of (TL-b1) to `ψ ∘ ξ`;
`c''(b, -1/2 - d)` is in `ℛ_{<-1/2}`, so `htie'` reads `u'` there as the limit of the coordinates
at `sᵢ + 1/2 + (-1/2 - d)`; `htie` reads `yinf(q')` as their limit at `sᵢ`; (TL-b2) bounds the
difference by `K d`, and `d ≤ ε / (2 (|K| + 1))`. -/
theorem centredWindowTimeLinkApproachGen_of_children {n : ℕ}
    (hb1 : CentredWindowTimeLinkWorldlineRowsStatementGen.{u} E n)
    (hb2 : CentredWindowTimeLinkWorldlineRowLipschitzStatementGen.{u} E n) :
    CentredWindowTimeLinkApproachStatementGen.{u} E n := by
  intro _ hP161 hdim h2n _ A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr
    hhe ξ hξ u' Ψ htie' hS q' c'' b t ht h₁ htw hIcc hend a ε hε
  obtain ⟨τ₀, hτ₀, xs, hx0, hxτ⟩ := hb1 hP161 hdim h2n A X y s p B δ D h Y hent φ R C hlim hRm κ
    hκ c₀ q₀ hq₀ hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc
    hreach ψ hψ yS hcl hgr hhe ξ hξ u' Ψ htie' hS q' c'' b t ht h₁ htw hIcc hend
  have hψξ : StrictMono (ψ ∘ ξ) := hψ.comp hξ
  have hz0 := centredLimitPointsConverge_comp hx0 hψξ
  have hzτ : ∀ (τ : ℝ) (hτ : τ ∈ c''.times), τ ∈ Ioo τ₀ (-1 / 2) →
      CentredLimitPointsConverge C ((κ ∘ κ' ∘ ψ) ∘ ξ) (fun _ => τ) (fun m => xs ((ψ ∘ ξ) m))
        (c''.toSpaceTime (b, ⟨τ, hτ⟩)) := fun τ hτ hτI =>
    centredLimitPointsConverge_comp (hxτ τ hτ hτI) hψξ
  obtain ⟨K, hK⟩ := hb2 hP161 hdim h2n A X y s p B δ D h Y hent φ R C hlim hRm κ
    hκ c₀ q₀ hq₀ hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc
    hreach ψ hψ yS hcl hgr hhe ξ hξ u' Ψ htie' hS q' c'' b t ht h₁ htw hIcc hend τ₀ hτ₀
    (fun m => xs ((ψ ∘ ξ) m)) hz0 hzτ
  obtain ⟨d, hd0, hd1, hd2⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ (-1 / 2 - τ₀) / 2 ∧
      d * (2 * (|K| + 1)) ≤ ε := by
    refine ⟨min ((-1 / 2 - τ₀) / 2) (ε / (2 * (|K| + 1))), lt_min (by linarith [hτ₀.2])
      (by positivity), min_le_left _ _, ?_⟩
    rw [← le_div_iff₀ (by positivity)]
    exact min_le_right _ _
  have hτI : -1 / 2 - d ∈ Ioo τ₀ (-1 / 2) := ⟨by linarith, by linarith⟩
  have htτ : -1 / 2 - d ∈ Ioo t (-1 / 2) := ⟨by linarith [hτ₀.1], hτI.2⟩
  have hτm : -1 / 2 - d ∈ c''.times := hIcc (Ioo_subset_Icc_self htτ)
  have hO : -1 / 2 - d ∈ c''.openTimes :=
    regularChart_Ioo_subset_openTimes c'' (Ioo_subset_Icc_self.trans hIcc) htτ
  have hreg : c''.toSpaceTime (b, ⟨-1 / 2 - d, hτm⟩) ∈ pastRegularPart R.flow :=
    ⟨c''.isRegularPoint (b, ⟨-1 / 2 - d, hτm⟩) hO.2, hτI.2⟩
  refine ⟨-1 / 2 - d, hτm, htτ, ?_⟩
  -- the tie `htie'` at the regular point `c''(b, -1/2 - d)`
  have T1 := htie' _ hreg (fun m => xs ((ψ ∘ ξ) m)) (hzτ _ hτm hτI) a
  -- the tie `htie` at `c(q', -1/2)`, along `ψ ∘ ξ`, read at `sᵢ = sᵢ + 1/2 - 1/2`
  have T2 : Tendsto (fun m => centredPoleCoordsGen B y s p (φ (((κ ∘ κ' ∘ ψ) ∘ ξ) m)) a
      (s (φ (((κ ∘ κ' ∘ ψ) ∘ ξ) m)) + 1 / 2 + -1 / 2) (xs ((ψ ∘ ξ) m))) atTop
      (𝓝 (yinf a q')) := by
    refine ((htie q' xs hx0 a).comp hψξ.tendsto_atTop).congr (fun m => ?_)
    show _ = centredPoleCoordsGen B y s p _ a _ _
    rw [show ∀ r : ℝ, r + 1 / 2 + -1 / 2 = r from fun r => by ring]
    rfl
  have hle : |u' a (c''.toSpaceTime (b, ⟨-1 / 2 - d, hτm⟩)) - yinf a q'| ≤
      K * (-1 / 2 - (-1 / 2 - d)) := le_of_tendsto (T1.sub T2).abs (hK a _ hτI)
  have hKd : K * d ≤ |K| * d := mul_le_mul_of_nonneg_right (le_abs_self K) hd0.le
  linarith

/-- **(TL-b-Gen) over the single open child (TL-b2-Gen)**, with (TL-b1-Gen) proved. -/
theorem centredWindowTimeLinkApproachGen_of_rowLipschitz {n : ℕ}
    (hb2 : CentredWindowTimeLinkWorldlineRowLipschitzStatementGen.{u} E n) :
    CentredWindowTimeLinkApproachStatementGen.{u} E n :=
  centredWindowTimeLinkApproachGen_of_children (centredWindowTimeLinkWorldlineRowsGen n) hb2

end RicciFlow.Bamler.Structure
