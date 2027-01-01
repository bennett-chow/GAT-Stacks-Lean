/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredWindowLevelSegmentStepGenSplit

/-! # (ST-a-Gen) the level segment path over a flat-segment child and a chart transport lemma

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7137–7143. Target: (ST-a) `CentredWindowLevelSegmentPathStatementGen E n`
(`CentredWindowLevelSegmentStepGenSplit.lean`), job J404.

`centredWindowLevelSegmentPathGen_of_flatSegment` proves (ST-a) over

* (P-a) `CentredWindowLevelFlatSegmentStatementGen`: near `w'`, two regular level points of the
  time-`τ` slice are joined by a level path `γ` that is presented in ONE regular chart `c_w` by a
  continuous `β` (the constant-speed segment in a flat convex ball of `c_w` at time `τ`), with
  `d_{g_w(τ)}(β t, β s) ≤ |s - t| ℓ` and `ℓ < 1`;
* (P-b) `RegularChart.exists_transport_path` (proved here): a continuous curve in one regular
  chart at a time `τ` is, near any parameter `t`, also a curve in any other regular chart through
  its point at `t`, with the same Riemannian distances from the base point (both slice maps are
  local isometries onto `(X_τ, d_τ)`).

## Refutation pass

* (P-a) for `n = 2` (`Fin 0`): the level conditions are empty; the segment in a flat disc of `ℛ_τ`.
* (P-a) asks the bound only in the chart `c_w` that carries the segment; the transfer to the
  arbitrary chart `c'` of (ST-a) is (P-b), which needs no curvature hypothesis.
* No use of `hLim`, CSR, curvature decay, `hstar`, `NashRowOriginalRadius*`, A-Gen, M-Gen.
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

/-! ## (P-b) transport of a chart curve into another chart -/

/-- **(P-b): a chart curve is, near each parameter, a curve of any other chart through its point,
with the same distances** (journal Definition 9.11 (2), (3)). Let `c_w` and `c'` be regular charts
containing the time `τ`, `β` a continuous curve in `c_w` and `c'(b, τ) = c_w(β t, τ)`. Then for `s`
near `t`, `c_w(β s, τ) = c'(b'', τ)` with `d_{g'(τ)}(b, b'') = d_{g_w(τ)}(β t, β s)`.

*Proof.* The image under the open embedding `c'` of `U' × I'` is a neighbourhood of `c'(b, τ)`
(`U'` the local-isometry neighbourhood of `b`); continuity puts `c_w(β s, τ)` in it and `β s` in
the local-isometry neighbourhood of `β t`; both distances equal `d_τ` of the slice points. -/
theorem RegularChart.exists_transport_path {I : Set ℝ} {F : MetricFlow.{u} I}
    (cw c' : F.RegularChart) {τ : ℝ} (hw : τ ∈ cw.times) (h' : τ ∈ c'.times)
    {β : ℝ → cw.Carrier} (hβ : Continuous β) {t : ℝ} {b : c'.Carrier}
    (hb : c'.toSpaceTime (b, ⟨τ, h'⟩) = cw.toSpaceTime (β t, ⟨τ, hw⟩)) :
    ∃ δ > 0, ∀ s, |s - t| < δ → ∃ b'' : c'.Carrier,
      c'.toSpaceTime (b'', ⟨τ, h'⟩) = cw.toSpaceTime (β s, ⟨τ, hw⟩) ∧
      riemannianEDistOf (c'.metric τ) b b'' = riemannianEDistOf (cw.metric τ) (β t) (β s) := by
  obtain ⟨U', hU', hiso'⟩ := c'.localIsometry ⟨τ, h'⟩ b
  obtain ⟨Uw, hUw, hisow⟩ := cw.localIsometry ⟨τ, hw⟩ (β t)
  have hf : Continuous fun s => cw.toSpaceTime (β s, ⟨τ, hw⟩) :=
    cw.isOpenEmbedding_toSpaceTime.continuous.comp (hβ.prodMk continuous_const)
  have himg : c'.toSpaceTime '' (U' ×ˢ univ) ∈ 𝓝 (cw.toSpaceTime (β t, ⟨τ, hw⟩)) := by
    rw [← hb]
    exact c'.isOpenEmbedding_toSpaceTime.isOpenMap.image_mem_nhds
      (prod_mem_nhds hU' univ_mem)
  have hev : ∀ᶠ s in 𝓝 t, cw.toSpaceTime (β s, ⟨τ, hw⟩) ∈ c'.toSpaceTime '' (U' ×ˢ univ) ∧
      β s ∈ Uw :=
    (hf.continuousAt.eventually_mem himg).and (hβ.continuousAt.eventually_mem hUw)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hbt := (c'.eq_slice_of_toSpaceTime_eq (p := (b, ⟨τ, h'⟩)) (t := ⟨τ, h'⟩) hb).2
  refine ⟨δ, hδ, fun s hs => ?_⟩
  obtain ⟨⟨⟨b'', σ⟩, ⟨hb''U, -⟩, hb''⟩, hβs⟩ := hball (by rwa [Real.dist_eq])
  obtain ⟨hσ, hb''s⟩ :=
    c'.eq_slice_of_toSpaceTime_eq (p := (b'', σ)) (t := ⟨τ, h'⟩) hb''
  subst hσ
  refine ⟨b'', hb'', ?_⟩
  rw [← hiso' b (mem_of_mem_nhds hU') b'' hb''U, ← hisow (β t) (mem_of_mem_nhds hUw) (β s) hβs,
    hbt, hb''s]

/-! ## (P-a) the flat level segment in one chart -/

/-- **Child (P-a of (ST-a)): the flat level segment near `w'`, in one chart** (Bamler III lines
7137–7143). Under the binders of (ST-a): some neighbourhood `U` of `w'` is such that any two
regular level points `x₀, x ∈ U` at the time `τ` of `w'` are joined by `γ : ℝ → ℛ` with
`γ 0 = x₀`, `γ 1 = x`, `u'(γ t) = 0` for `t ∈ [0, 1]`, carried by one regular chart `c_w`
containing `τ` through a continuous `β`, `γ t = c_w(β t, τ)` for all `t`, with
`d_{g_w(τ)}(β t, β s) ≤ |s - t| ℓ` for `s, t ∈ [0, 1]` and some `0 ≤ ℓ < 1`.

*TeX.* The level segment `[x₀, x]` in a flat ball of `ℛ_τ` (line 7140: `{y∞ = 0}` is totally
geodesic and flat).

*Why true.* Take a regular chart `c_w` through `w'` at `τ` (`w'` is regular); it has dimension
`n` since its open image meets the flow-out points (`hw'cl`,
`RegularChart.dim_eq_of_toSpaceTime_eq_of_mem`).
As `τ < -1/2`, `hRm` gives `Rm(g_w(τ)) = 0` on all of `c_w`, so `flatChartDistance` gives a flat
chart `Ψ` near the base point with convex target in which `d_{g_w(τ)}` is Euclidean. Let
`B ⊆ Ψ.source` be the `Ψ`-preimage of a Euclidean ball of radius `< 1/2`, and
`U = c_w(B × c_w.times)` (open: `c_w` is an open embedding). `u' ∘ c_w(·, τ)` has zero Hessian
(`IsPastSpacetimeSplittingGen.identities`), so in `Ψ`-coordinates it is affine (the Christoffel
symbols vanish) and `{u' = 0} ∩ B` is convex. Then `β t = Ψ⁻¹((1 - t)Ψ(b₀) + tΨ(b))` on `[0, 1]`
(clamped outside), `ℓ = |Ψ b - Ψ b₀| < 1`, and `d(β t, β s) = |s - t| ℓ`; `γ t` is regular as a
chart point at an open time (`τ ∈ interior c_w.times`, as `τ < 0` is interior to `Iic 0`).
*Risk (junk Hessian).* `identities` gives `hessTensorAt = 0`, which is the true Hessian only where
the gradient of `u' ∘ c_w(·, τ)` is differentiable. Orthonormal gradients (`n ≥ 3`) force
`u' ∘ c_w(·, τ)` differentiable everywhere with `|∇u'_a| = 1`; `C²` is not a field of
`IsPastSpacetimeSplittingGen`. If no other source gives it, the affine step needs the regularity
of everywhere differentiable eikonal solutions (`C^{1,1}`, then `∇u'` Lipschitz with zero
derivative a.e.); check this before investing.
*Size.* 120–160 (chart and dimension 30, flat ball 30–40, affine level function 40–60,
segment 20–30). -/
def CentredWindowLevelFlatSegmentStatementGen (E : Type uE) [NormedAddCommGroup E]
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
    ∀ w' : R.flow.regularPart, ((w' : R.flow.SpaceTime).time : ℝ) ∈ Ioo (-3 / 4 : ℝ) (-1 / 2) →
      (w' : R.flow.SpaceTime) ∈ closure (Subtype.val '' (windowLevelFlowOutGen c hq q yinf ∩
        {x | (x : R.flow.SpaceTime).time = (w' : R.flow.SpaceTime).time})) →
      ∃ U ∈ 𝓝 (w' : R.flow.SpaceTime), ∀ x₀ x : R.flow.regularPart,
        (x₀ : R.flow.SpaceTime) ∈ U → (x : R.flow.SpaceTime) ∈ U →
        (x₀ : R.flow.SpaceTime).time = (w' : R.flow.SpaceTime).time →
        (x : R.flow.SpaceTime).time = (w' : R.flow.SpaceTime).time →
        (∀ a, u' a (x₀ : R.flow.SpaceTime) = 0) → (∀ a, u' a (x : R.flow.SpaceTime) = 0) →
        ∃ (cw : R.flow.RegularChart) (hτw : ((w' : R.flow.SpaceTime).time : ℝ) ∈ cw.times)
          (β : ℝ → cw.Carrier) (γ : ℝ → R.flow.regularPart) (ℓ : ℝ),
          Continuous β ∧ 0 ≤ ℓ ∧ ℓ < 1 ∧ γ 0 = x₀ ∧ γ 1 = x ∧
          (∀ t, (γ t : R.flow.SpaceTime) = cw.toSpaceTime (β t, ⟨_, hτw⟩)) ∧
          (∀ t ∈ Icc (0 : ℝ) 1, ∀ a, u' a (γ t : R.flow.SpaceTime) = 0) ∧
          ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
            riemannianEDistOf (cw.metric ((w' : R.flow.SpaceTime).time : ℝ)) (β t) (β s) ≤
              ENNReal.ofReal (|s - t| * ℓ)

/-! ## The glue -/

/-- **(ST-a) over (P-a)** (Bamler III lines 7137–7143). The path of (P-a) is continuous (its chart
presentation is), lies in the time-`τ` slice, and (P-b) transfers its chart Lipschitz bound to any
chart `c'` through `γ(t)`. -/
theorem centredWindowLevelSegmentPathGen_of_flatSegment {n : ℕ}
    (ha : CentredWindowLevelFlatSegmentStatementGen.{u} E n) :
    CentredWindowLevelSegmentPathStatementGen.{u} E n := by
  intro _ hP161 hdim h2n _ A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr
    hhe ξ hξ u' Ψ htie' hS w' hw't hw'cl
  obtain ⟨U, hU, hpath⟩ := ha hP161 hdim h2n A X y s p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀
    hq₀ hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ
    hψ yS hcl hgr hhe ξ hξ u' Ψ htie' hS w' hw't hw'cl
  refine ⟨U, hU, fun x₀ x hx₀U hxU hx₀t hxt hx₀l hxl => ?_⟩
  obtain ⟨cw, hτw, β, γ, ℓ, hβ, hℓ0, hℓ1, hγ0, hγ1, hγβ, hγl, hβd⟩ :=
    hpath x₀ x hx₀U hxU hx₀t hxt hx₀l hxl
  have hγc : Continuous γ := by
    refine continuous_induced_rng.2 ?_
    have : (fun t => (γ t : R.flow.SpaceTime)) = fun t => cw.toSpaceTime (β t, ⟨_, hτw⟩) :=
      funext hγβ
    change Continuous fun t => (γ t : R.flow.SpaceTime)
    rw [this]
    exact cw.isOpenEmbedding_toSpaceTime.continuous.comp (hβ.prodMk continuous_const)
  refine ⟨γ, ℓ, hγc, hℓ0, hℓ1, hγ0, hγ1, fun t ht => ⟨by rw [hγβ t]; rfl, hγl t ht⟩,
    fun t ht c' b hτ' hb => ?_⟩
  obtain ⟨δ₁, hδ₁, htr⟩ :=
    RegularChart.exists_transport_path cw c' hτw hτ' hβ (hb.trans (hγβ t))
  refine ⟨δ₁, hδ₁, fun r hr hrt => ?_⟩
  obtain ⟨b'', hb''x, hb''d⟩ := htr r hrt
  exact ⟨b'', hb''x.trans (hγβ r).symm, hb''d ▸ hβd t ht r hr⟩

end RicciFlow.Bamler.Structure
