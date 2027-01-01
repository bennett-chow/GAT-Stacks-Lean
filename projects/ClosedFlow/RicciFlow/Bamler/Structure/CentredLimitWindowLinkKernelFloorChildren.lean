/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitWindowLinkRateDecayFloorChildren

/-! # Child of (κ1b-2-i-b) `CentredLimitWindowLinkKernelFloorStatement`: cylinder subconvergence

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 7127–7131. The frozen kernel floor
(`CentredLimitWindowLinkRateDecayFloorChildren.lean`) is proved in
`CentredLimitWindowLinkKernelFloorProof.lean` by contradiction and compactness over the one child
below. The other inputs there are proved: Theorem 9.31 kernel convergence at converging row
points with both times moving (a variant of `repointedMovingKernelTendsto`), and positivity of
the limit kernel on `ℛ` (full support, `limitPairKernelFullSupport`).

Notation as in the parent: `σ = κ ∘ κ' ∘ ψ`, `m = φ (σ n)`, `xₙ = Lc.chart (σ n) x`,
`Tₙ = zₘ + 1/2`, `J_ε = [-5/8, -1/2 - ε]`.

## The child

`CentredLimitWindowLinkCylinderSubconvergeStatement`: the binders of the parent (through the
curvature floor `r_Rm(xₙ, Tₙ + s) ≥ r` on `J_ε`). Then for every subsequence `μ` and every
choice of cylinder points `(w'ₖ, s'ₖ)`, `w'ₖ ∈ B_{T+sₖ}(x_{μ k}, r/2)`,
`s'ₖ ∈ [T + sₖ - (r/2)², T + sₖ]`, `sₖ ∈ J_ε`, a further subsequence converges within `C`, at
the shifted times `s'ₖ - T`, to a regular point of the limit at a time `< -1/2`.

*Why true.* The cylinder points have curvature radius `≥ c r` (`r_Rm` is controlled on the
parabolic ball `B_{T+s}(xₙ, r) × [T + s - r², T + s + r²]`, and the metric distortion over a
time `≤ (r/2)²` is bounded there). They lie within `r/2` of the link points `(xₙ, T + s)`, which
converge within `C` to the worldline of `x` in `ℛ` (`hreach`, the forward transport used in
`centredLimitWindowLinkBallVolume`). By Bamler II Theorem 9.31 (smooth convergence on `ℛ`) and
lower semicontinuity of `r_Rm` in the limit, bounded-distance points with a curvature floor
subconverge within `C` to points of `ℛ`; the limit time is the limit of `s'ₖ - T ∈
[-7/8, -1/2 - ε]`, so it is `≤ -1/2 - ε < -1/2`.

## Refutation pass

* **Not vacuous.** Static flat rows `ℝ² × T²` (the module docstring of the parent file): all
  cylinder points converge after a subsequence, the limit is static flat and entirely regular.
* **Indexing.** The conclusion is along a further subsequence `μ'`, which absorbs the finitely
  many early indices where the shifted time `s'ₖ - T` is not yet a slab time
  (`CentredLimitPointsConverge` asks for slab points at every index) and where the curvature
  floor (only eventual) fails.
* **Times.** `s'ₖ - T ∈ [-5/8 - 1/4, -1/2 - ε]`; the limit time is in this closed interval, so it
  is strictly below the pole time `-1/2` of the centre.
* **Radius `r/2`.** The ball and the time lag are half the curvature scale, so the cylinder stays
  inside the parabolic ball where `|Rm| ≤ r⁻²` (see the parent's refutation note on radii).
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

attribute [local instance] neZero_finrank_euclidean_four

/-- **Child (κ1b-2-i-b-1): the cylinder points subconverge to `ℛ` before the pole.** The binders
of `CentredLimitWindowLinkKernelFloorStatement`. Then for every subsequence `μ`, slice times
`sₖ ∈ J_ε`, times `s'ₖ ∈ [T + sₖ - (r/2)², T + sₖ]` and points `w'ₖ ∈ B_{T+sₖ}(x_{μ k}, r/2)`,
a further subsequence `μ'` and a regular point `x∞` of the limit with `𝔱(x∞) < -1/2` satisfy
`(w'_{μ' k}, s'_{μ' k} - T) → x∞` within `C`.

*Refute verdict.* True; see the module docstring. -/
def CentredLimitWindowLinkCylinderSubconvergeStatement (E : Type uE) [NormedAddCommGroup E]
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
    ∀ (x : windowSliceComponent R.flow (windowCentrePoint c₀ q₀ hc₀d hc₀t))
      (q' : c.Carrier), WindowFiberLink c hq q' (x : SliceManifold R.flow (-5 / 8) 4) →
        ∀ ε : ℝ, 0 < ε → ε < 1 / 8 → ∀ r : ℝ, 0 < r → r ≤ 1 →
          (∀ᶠ n in atTop, ∀ s ∈ Icc (-5 / 8 : ℝ) (-1 / 2 - ε),
            ENNReal.ofReal r ≤ curvatureRadius (X (φ ((κ ∘ κ' ∘ ψ) n))).data.S
              (Lc.chart ((κ ∘ κ' ∘ ψ) n) x) ((h.limitRow Y hent (φ ((κ ∘ κ' ∘ ψ) n))).T + s)) →
          ∀ μ : ℕ → ℕ, StrictMono μ → ∀ (sq s'q : ℕ → ℝ)
            (wq : ∀ k, (X (φ ((κ ∘ κ' ∘ ψ) (μ k)))).data.M),
            (∀ k, sq k ∈ Icc (-5 / 8 : ℝ) (-1 / 2 - ε)) →
            (∀ k, s'q k ∈ Icc ((h.limitRow Y hent (φ ((κ ∘ κ' ∘ ψ) (μ k)))).T + sq k - (r / 2) ^ 2)
              ((h.limitRow Y hent (φ ((κ ∘ κ' ∘ ψ) (μ k)))).T + sq k)) →
            (∀ k, wq k ∈ riemannianBallOf ((X (φ ((κ ∘ κ' ∘ ψ) (μ k)))).data.S.base.metric
                ((h.limitRow Y hent (φ ((κ ∘ κ' ∘ ψ) (μ k)))).T + sq k))
                (Lc.chart ((κ ∘ κ' ∘ ψ) (μ k)) x) (r / 2)) →
            ∃ μ' : ℕ → ℕ, StrictMono μ' ∧ ∃ xinf : R.flow.SpaceTime,
              xinf ∈ R.flow.regularPart ∧ (xinf.time : ℝ) < -1 / 2 ∧
              CentredLimitPointsConverge C ((κ ∘ κ' ∘ ψ) ∘ μ ∘ μ')
                (fun k => s'q (μ' k) - (h.limitRow Y hent (φ ((κ ∘ κ' ∘ ψ) (μ (μ' k))))).T)
                (fun k => wq (μ' k)) xinf

end RicciFlow.Bamler.Structure
