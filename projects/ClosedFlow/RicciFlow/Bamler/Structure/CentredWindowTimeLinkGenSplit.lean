/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredWindowLevelSurvivorReachGenSplit

/-! # (SR-3-Gen) the time link, split into a regular start and the approach to `-1/2`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, line 7131 (`eq_y_infty_identities`,
`∂_t y_∞ = 0` on `ℛ_{<-1/2}`) and line 7141. Target: the frozen (SR-3-Gen)
`CentredWindowTimeLinkStatementGen` (`CentredWindowLevelSurvivorReachGenSplit.lean:254`, J362),
job J371. It is shared by SurvivorReach-Gen (J362) and FlowOut-Survivor-Gen (J364).
`centredWindowTimeLinkGen_of_children` proves it over

* (TL-a-Gen) `CentredWindowTimeLinkRegularStartStatementGen`: the start point `c''(b, t)` of the
  chart worldline is a regular point of the limit;
* (TL-b-Gen) `CentredWindowTimeLinkApproachStatementGen`: `u'` along the worldline comes
  arbitrarily close to `yinf(q')` at times `τ ∈ (t, -1/2)`.

The glue (proved here, no analysis): `t` is an open chart time (TL-a), so is every
`τ ∈ (t, -1/2)`; `hS.timeConst` makes `u'` constant along the worldline on `[t, -1/2)`; (TL-b)
then forces `u'(c''(b, t)) = yinf(q')`.

## Why the brief's "(TL-b) at time `-1/2` the two ties agree" is not used

`u'` is tied (`htie'`) only on `pastRegularPart = ℛ ∩ {𝔱 < -1/2}`, and every field of
`IsPastSpacetimeSplittingGen` is read at times `< -1/2`; the value `u'(c(q', -1/2))` is not
constrained by any binder (replacing `u'` by `u' + 1` on the slice `{𝔱 = -1/2}` keeps every
hypothesis). So the link to `yinf` is a left limit at `-1/2` (TL-b), not an identity at `-1/2`.
Likewise `timeConst` needs open chart times, and `t` is only a closed end of `Icc t (-1/2)`;
hence (TL-a).

## Refutation pass

* `n = 2` (`Fin 0`): (TL-b) is over `a : Fin 0`, empty; (TL-a) is the regularity statement.
* Flat `ℝⁿ` static flow, `u' = yinf` the last `n - 2` coordinates: every point regular, `u'`
  constant along worldlines, (TL-b) holds with `|u'(c''(b, τ)) - yinf(q')| = 0`.
* The ties are not vacuous in the window (`pastLimitRow_shiftStart = -(1/2 + δᵢ⁻¹)`, J351/J362
  note), so (TL-b) is a genuine limit statement.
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

/-! ## The children (binders of (SR-3-Gen) before its conclusion) -/

/-- **Child (TL-a-Gen): the start of the link worldline is regular** (Bamler III line 7131;
regularity of the limit near a point with a smooth forward chart, Bamler II Theorem 9.31 and
backward pseudolocality, Bamler III Theorem 2.47 / §15).

*TeX.* `c''(b, t) ∈ ℛ` for a regular chart `c''` over `[t, -1/2]`, `t ∈ (-3/4, -1/2)`, whose
worldline ends at the regular point `c(q', -1/2)`.

*Why true.* The chart gives a smooth flat (`hRm`) metric on a forward parabolic neighbourhood
`B(b, r) × [t, t + r²]` of `c''(b, t)`; in a noncollapsed limit a point with `r_Rm` bounded
below from the future side is regular (backward pseudolocality in the limit; equivalently the
row curvature radii along the converging row points stay bounded below on a two-sided
neighbourhood, Bamler II Theorem 9.31(c)). The analogue at `-1/2` is the binder `hint`. Not
provable from the binders alone without that regularity input: no binder constrains a chart's
closed end. *Size.* 120–200 (regularity transport through `C`), or a citation of the
regular-part openness used for 2.16′ hpole. -/
def CentredWindowTimeLinkRegularStartStatementGen (E : Type uE) [NormedAddCommGroup E]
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
      (ht : t ∈ c''.times) (h₁ : (-1 / 2 : ℝ) ∈ c''.times), t ∈ Ioo (-3 / 4 : ℝ) (-1 / 2) →
      Icc t (-1 / 2) ⊆ c''.times →
      c''.toSpaceTime (b, ⟨-1 / 2, h₁⟩) = c.toSpaceTime (q', ⟨-1 / 2, hq⟩) →
      R.flow.IsRegularPoint (c''.toSpaceTime (b, ⟨t, ht⟩))

/-- **Child (TL-b-Gen): `u'` approaches `yinf(q')` along the worldline as `τ ↑ -1/2`** (Bamler III
line 7131, `∂_t y_∞ = 0`; Bamler II Theorem 9.31(b),(c)).

*TeX.* `lim_{τ ↑ -1/2} y_∞(c''(b, τ)) = y_∞|_{-1/2}(q')`; stated in the weak form: for every
`ε > 0` some `τ ∈ (t, -1/2)` has `|u'(c''(b, τ)) - yinf(q')| < ε`.

*Why true.* For `τ ∈ (t, -1/2)` the point `c''(b, τ)` is regular at a time `< -1/2`, so `u'` there
is the tie `htie'` along `κ ∘ κ' ∘ ψ ∘ ξ` at row time `sᵢ + 1/2 + τ`. Row points `xⱼ` converging
within `C` to `c''(b, τ)` at shifted time `τ` also converge at shifted time `-1/2` to
`c''(b, -1/2) = c(q', -1/2)` (forward transport, Bamler II Theorem 9.31(b),(c); the proved
`centredLimitWindowLinkTransportGen` at `-5/8`), where `yinf(q')` is the tie `htie` at row time
`sᵢ = sᵢ + 1/2 - 1/2`. The row coordinates are uniformly time-Lipschitz along `xⱼ` on
`[τ, -1/2]` (curvature scale along the worldline, as in the proved
`centredLimitWindowLinkTimeLipschitzGen`), so `|u'(c''(b, τ)) - yinf(q')| ≤ K (-1/2 - τ)`.
*Size.* 150–250. -/
def CentredWindowTimeLinkApproachStatementGen (E : Type uE) [NormedAddCommGroup E]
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
      ∀ a, ∀ ε > 0, ∃ (τ : ℝ) (hτ : τ ∈ c''.times), τ ∈ Ioo t (-1 / 2) ∧
        |u' a (c''.toSpaceTime (b, ⟨τ, hτ⟩)) - yinf a q'| < ε

/-! ## The glue -/

/-- **(SR-3-Gen) over (TL-a-Gen) and (TL-b-Gen).** `t` is an open time of `c''` (TL-a), and so is
every `τ ∈ (t, -1/2)`; by `hS.timeConst` the value `u'(c''(b, ·))` is constant on `[t, -1/2)`;
if it differed from `yinf(q')`, (TL-b) with `ε = |u'(c''(b, t)) - yinf(q')|` would be
contradicted. -/
theorem centredWindowTimeLinkGen_of_children {n : ℕ}
    (ha : CentredWindowTimeLinkRegularStartStatementGen.{u} E n)
    (hb : CentredWindowTimeLinkApproachStatementGen.{u} E n) :
    CentredWindowTimeLinkStatementGen.{u} E n := by
  intro _ hP161 hdim h2n _ A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr
    hhe ξ hξ u' Ψ htie' hS q' c'' b t ht h₁ htw hIcc hend a
  have hreg := ha hP161 hdim h2n A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀
    hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ
    yS hcl hgr hhe ξ hξ u' Ψ htie' hS q' c'' b t ht h₁ htw hIcc hend
  have hap := hb hP161 hdim h2n A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀
    hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ
    yS hcl hgr hhe ξ hξ u' Ψ htie' hS q' c'' b t ht h₁ htw hIcc hend a
  have htO : t ∈ c''.openTimes :=
    RegularChart.mem_openTimes_of_isRegularPoint c'' (b, ⟨t, ht⟩) hreg
  have hO : Ioo t (-1 / 2) ⊆ c''.openTimes :=
    regularChart_Ioo_subset_openTimes c'' (Ioo_subset_Icc_self.trans hIcc)
  by_contra hne
  have hpos : 0 < |u' a (c''.toSpaceTime (b, ⟨t, ht⟩)) - yinf a q'| :=
    abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨τ, hτ, hτI, hlt⟩ := hap _ hpos
  have hconst := hS.timeConst c'' b ⟨τ, hτ⟩ ⟨t, ht⟩ (hO hτI) htO hτI.2 htw.2 a
  rw [hconst] at hlt
  exact lt_irrefl _ hlt

end RicciFlow.Bamler.Structure
