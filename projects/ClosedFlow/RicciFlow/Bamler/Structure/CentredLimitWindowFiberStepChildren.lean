/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitWindowFiberChainProof
import DifferentialGeometry.Geometry.Comparison.BonnetMyers.SectionalRicci

/-! # Children of (κ3b), the uniform lifting step

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 7131 and 7140–7143 (the time flow
on the flat window is an isometry). The frozen (κ3b) `CentredLimitWindowFiberStepStatement`
(`CentredLimitWindowFiberClosedProof.lean`) is closed by `centredLimitWindowFiberStep_of_children`
over:

* (κ3b-i) `WindowChartMetricConstancyStatement`, **proved here** (`windowChartMetricConstancy`):
  a `4`-dimensional regular chart over `[-5/8, -1/2]` has the same metric at `-5/8` and
  `-1/2`. `hRm` gives `Rm = 0`, hence `Ric = 0` (trace of `Rm` over an orthonormal frame
  perpendicular to `v`, then polarization), so `∂ₜ g = 0` on `[-5/8, -1/2)`; the Ricci flow
  equation within the chart times gives continuity at `-1/2`.
* (κ3b-ii) `CentredLimitWindowFiberStepLocalStatement` (open): (κ3b) given the conclusion of
  (κ3b-i), i.e. worldline uniqueness, local isometry of slice and chart distances, and the
  uniform step.

`centredLimitWindowFiberClosed_of_stepLocal` closes (κ3) over (κ1) and (κ3b-ii), with (κ3a)
and (κ3b-i) proved.

## Refutation of the children (checked by hand)

(κ3b-i): true. The Ricci flow equation of a regular chart is taken *within* `c'.times`, so a
chart ending at `-1/2` still has a one-sided derivative, hence continuity, there; only
`s < -1/2` needs `Rm = 0`. Not vacuous (flat `ℝ⁴`). A chart of other dimension is excluded by
the hypothesis `c'.dim = 4` (as in `hRm`).
(κ3b-ii): true by the truth check of (κ3b) (`CentredLimitWindowFiberClosedProof.lean`); the
extra hypothesis is (κ3b-i), which is proved, so (κ3b-ii) is no weaker than (κ3b).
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

section Generic

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- A metric with `Rm = 0` at `x` has `Ric = 0` at `x`. -/
private theorem windowStep_ricci_eq_zero [SigmaCompactSpace M] (g : SmoothRiemannianMetric I M)
    (x : M) (hRm : metricRm04At g x = 0) (v w : TangentSpace I x) :
    ricciTensor (I := I) g x v w = 0 := by
  have hvv : ∀ v : TangentSpace I x, ricciTensor (I := I) g x v v = 0 := by
    intro v
    by_cases hv : v = 0
    · subst hv
      simp
    let : Nontrivial E' := ⟨⟨v, 0, hv⟩⟩
    let : NeZero (Module.finrank ℝ E') := ⟨(Module.finrank_pos (R := ℝ) (M := E')).ne'⟩
    have hvpos : 0 < g.inner x v v := g.pos x v hv
    obtain ⟨e, hON, hperp⟩ :=
      DifferentialGeometry.Geometry.Riemannian.exists_perp_pos (I := I) g x v hvpos
    rw [← DifferentialGeometry.Geometry.Riemannian.BonnetMyers.ricci_eq_sum_perp
      (I := I) g x v hvpos e hON hperp]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [g.symm x, ← DifferentialGeometry.rm04_eq_inner_riem]
    simp [metricRm04StandardAt, hRm]
  have hpol := hvv (v + w)
  simp only [map_add, FunLike.coe_add, Pi.add_apply] at hpol
  rw [hvv v, hvv w, ricciTensor_symm g x w v] at hpol
  linarith

/-- A Ricci flow with `Ric = 0` on `[a, b)` has the same metric at `a` and `b`. -/
private theorem windowStep_metric_const (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (hg : RicciFlow.Geometry.IsRicciFlowOn g J) {a b : ℝ} (hab : a ≤ b) (hJ : Icc a b ⊆ J)
    (hric : ∀ s ∈ Ico a b, ∀ (x : M) (v w : TangentSpace I x),
      ricciTensor (I := I) (g s) x v w = 0)
    (x : M) (v w : TangentSpace I x) : (g a).inner x v w = (g b).inner x v w := by
  have hcont : ContinuousOn (fun r => (g r).inner x v w) (Icc a b) := fun t ht =>
    ((hg.equation t (hJ ht) x v w).continuousWithinAt).mono hJ
  have hder : ∀ t ∈ Ico a b, HasDerivWithinAt (fun r => (g r).inner x v w) 0 (Ici t) t := by
    intro t ht
    have h := hg.equation t (hJ (Ico_subset_Icc_self ht)) x v w
    rw [hric t ht x v w, mul_zero] at h
    refine h.mono_of_mem_nhdsWithin ?_
    exact mem_of_superset (Icc_mem_nhdsGE ht.2) fun r hr => hJ ⟨ht.1.trans hr.1, hr.2⟩
  exact (constant_of_has_deriv_right_zero hcont hder b (right_mem_Icc.2 hab)).symm

end Generic

/-- **Child (κ3b-i): metric constancy along a window chart** (Bamler III line 7138, `Rm = 0`
before `-1/2`). Under `hRm`, a `4`-dimensional regular chart whose times contain
`[-5/8, -1/2]` has the same metric at `-5/8` and at `-1/2`. Proved:
`windowChartMetricConstancy`. -/
def WindowChartMetricConstancyStatement : Prop :=
  ∀ (R : MetricFlowPair.{u} (Iic (0 : ℝ))),
    (∀ (c : R.flow.RegularChart) (s : ℝ), s ∈ c.times → s < -1 / 2 → c.dim = 4 →
      ∀ q, metricRm04At (c.metric s) q = 0) →
    ∀ c' : R.flow.RegularChart, c'.dim = 4 → uIcc (-5 / 8 : ℝ) (-1 / 2) ⊆ c'.times →
      ∀ (q : c'.Carrier) (v w : TangentSpace (𝓡 c'.dim) q),
        (c'.metric (-5 / 8)).inner q v w = (c'.metric (-1 / 2)).inner q v w

/-- **Child (κ3b-i), proved.** -/
theorem windowChartMetricConstancy : WindowChartMetricConstancyStatement.{u} := by
  intro R hRm c' hd hsub q v w
  rw [uIcc_of_le (by norm_num)] at hsub
  exact windowStep_metric_const c'.metric c'.isRicciFlowOn (by norm_num) hsub
    (fun s hs x v w => windowStep_ricci_eq_zero _ x
      (hRm c' s (hsub (Ico_subset_Icc_self hs)) hs.2 hd x) v w) q v w

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

attribute [local instance] neZero_finrank_euclidean_four

/-- **Child (κ3b-ii): the uniform lifting step over constant window metrics.** The binders of
(α3a′) and the conclusion of (κ3b-i) for `R.flow`; the conclusion of (κ3b).

*Route.* At a level point `q''`, `hsurv` at `t = -5/8` gives a `4`-dimensional chart `c''`
over `[-5/8, -1/2]` through `c(q'', -1/2)`, with the same metric at both times (hypothesis).
Worldline uniqueness (the regular-part spacetime, `survivalPoint_eq_chart_of_mem_times`; both
endpoint times are relatively open chart times since the points are regular) identifies every
point linked to `q'` near `q''` with `c''(b', -5/8)`. Local isometry of `c''(·, -5/8)` into
`S` and of the chart transition `c'' ↔ c` at `-1/2` (`Compatible`), with a compactness choice
of `W` and `ρ`, gives `d_c(q', q₂) = d_S(x', x₂)`. Size: over 400; planned split: (a) worldline
uniqueness for two charts over `[-5/8, -1/2]` through one regular point; (b) local distance
equality under a local isometric open embedding; (c) the uniform choice of `W`, `ρ`.

*Refute verdict.* True (truth check of (κ3b)). Not vacuous (flat `ℝ⁴`). -/
def CentredLimitWindowFiberStepLocalStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], EpsRegCodimTwoDomainStatement.{u} E →
  Module.finrank ℝ E = 4 →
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
    (∀ (c : R.flow.RegularChart) (s : ℝ), s ∈ c.times → s < -1 / 2 → c.dim = 4 →
      ∀ q, metricRm04At (c.metric s) q = 0) →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times) (hc₀d : c₀.dim = 4) (hc₀t : Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times),
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun n => p (φ (κ n)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∀ κ' : ℕ → ℕ, StrictMono κ' → ∀ (c : R.flow.RegularChart) (q : c.Carrier)
      (hq : (-1 / 2 : ℝ) ∈ c.times) (yinf : Fin 2 → c.Carrier → ℝ),
      c.dim = 4 → (-1 / 2 : ℝ) ∈ interior c.times →
      c.toSpaceTime (q, ⟨-1 / 2, hq⟩) = c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩) →
      (∀ a, ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (yinf a)) →
      (∀ [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim)))],
        (∀ a b q', (c.metric (-1 / 2)).inner q' (gradientFun (c.metric (-1 / 2)) (yinf a) q')
          (gradientFun (c.metric (-1 / 2)) (yinf b) q') = if a = b then 1 else 0) ∧
        ∀ a q', hessTensorAt (c.metric (-1 / 2)) (yinf a) q' = 0) →
      (∀ a, yinf a q = 0) →
      (∀ (q' : c.Carrier) (xs : ∀ n, (X (φ (κ (κ' n)))).data.M),
        CentredLimitPointsConverge C (κ ∘ κ') (fun _ => -1 / 2) xs
          (c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) →
        ∀ a, Tendsto (fun n => centredSplitCoord (B (φ (κ (κ' n)))) (y (φ (κ (κ' n))))
          (z (φ (κ (κ' n)))).time (p (φ (κ (κ' n)))) a (xs n)) atTop (𝓝 (yinf a q'))) →
      (∀ r : ℝ, IsCompact ({q' | ∀ a, yinf a q' = 0} ∩
        closure (riemannianBallOf (c.metric (-1 / 2)) q r))) →
      (∀ q' : c.Carrier, (∀ a, yinf a q' = 0) → ∀ t ∈ Ioo (-3 / 4 : ℝ) (-1 / 4),
        ∃ (c' : R.flow.RegularChart) (q'' : c'.Carrier) (h₁ : (-1 / 2 : ℝ) ∈ c'.times),
          t ∈ c'.times ∧ uIcc t (-1 / 2) ⊆ c'.times ∧
          c'.toSpaceTime (q'', ⟨-1 / 2, h₁⟩) = c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) →
    ∀ (Lc : SliceConvergence (h.limitRow Y hent) φ (-5 / 8)
        (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t))),
      (∀ x : windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t),
        CentredLimitPointsConverge C (κ ∘ κ') (fun _ => -5 / 8)
          (fun n => Lc.chart ((κ ∘ κ') n) x)
          (((x : SliceManifold R.flow (-5 / 8) 4) : R.flow.regularPart) : R.flow.SpaceTime)) →
    ∀ (ψ : ℕ → ℕ), StrictMono ψ →
    ∀ yS : Fin 2 → windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t) → ℝ,
      Lc.CoordinateLimit (centredPoleCoords B y (fun i => (z i).time) p) (κ ∘ κ' ∘ ψ) yS →
      (∀ a b x, (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t)).inner x
        (gradientFun (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t)) (yS a) x)
        (gradientFun (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t)) (yS b) x) =
          if a = b then 1 else 0) →
      (∀ a x, hessTensorAt (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t))
        (yS a) x = 0) →
    ∀ Φ : windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t) ×
        EuclideanSpace ℝ (Fin 2) → windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t),
      Continuous Φ → (∀ x, Φ (x, 0) = x) → (∀ x v w, Φ (Φ (x, v), w) = Φ (x, v + w)) →
      (∀ x v, windowVec yS (Φ (x, v)) = windowVec yS x + v) →
    (∀ c' : R.flow.RegularChart, c'.dim = 4 → uIcc (-5 / 8 : ℝ) (-1 / 2) ⊆ c'.times →
      ∀ (q₁ : c'.Carrier) (v w : TangentSpace (𝓡 c'.dim) q₁),
        (c'.metric (-5 / 8)).inner q₁ v w = (c'.metric (-1 / 2)).inner q₁ v w) →
    ∀ q'' : c.Carrier, q'' ∈ connectedComponent q → (∀ a, yinf a q'' = 0) →
      ∃ W ∈ 𝓝 q'', ∃ ρ : ℝ≥0∞, 0 < ρ ∧ ∀ q' ∈ W,
        ∀ x' x₂ : windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t),
        WindowFiberLink c hq q' (x' : SliceManifold R.flow (-5 / 8) 4) → windowVec yS x' = 0 →
        windowVec yS x₂ = 0 → riemannianEDistOf
          (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t)) x' x₂ < ρ →
        ∃ q₂ : c.Carrier, q₂ ∈ connectedComponent q ∧
          WindowFiberLink c hq q₂ (x₂ : SliceManifold R.flow (-5 / 8) 4) ∧
          riemannianEDistOf (c.metric (-1 / 2)) q' q₂ ≤ riemannianEDistOf
            (windowSliceMetric R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t)) x' x₂

/-- **(κ3b) over (κ3b-i), proved, and (κ3b-ii).** -/
theorem centredLimitWindowFiberStep_of_children
    (h2 : CentredLimitWindowFiberStepLocalStatement.{u} E) :
    CentredLimitWindowFiberStepStatement.{u} E := by
  intro _ hP161 hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr
    hhe Φ hΦ hΦ0 hadd hshift
  exact h2 hP161 hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀
    hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS
    hcl hgr hhe Φ hΦ hΦ0 hadd hshift (windowChartMetricConstancy R hRm)

/-- **(κ3) over (κ1) and (κ3b-ii)**, with (κ3a) (`centredLimitWindowFiberChain`) and (κ3b-i)
(`windowChartMetricConstancy`) proved. -/
theorem centredLimitWindowFiberClosed_of_stepLocal
    (h1 : CentredLimitWindowFiberConstancyStatement.{u} E)
    (h2 : CentredLimitWindowFiberStepLocalStatement.{u} E) :
    CentredLimitWindowFiberClosedStatement.{u} E :=
  centredLimitWindowFiberClosed_of_children h1 centredLimitWindowFiberChain
    (centredLimitWindowFiberStep_of_children h2)

end RicciFlow.Bamler.Structure
