/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitWindowLinkEarlyDriftChildren

/-! # Children of (κ1b-2-i) `CentredLimitWindowLinkRateDecayStatement`: the floors along the link

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 7127–7131. The frozen (κ1b-2-i)
(`CentredLimitWindowLinkEarlyDriftChildren.lean`) is proved in
`CentredLimitWindowLinkRateDecayProof.lean` (route B) over the two children below. The other
inputs are proved: the curvature floor `centredLimitWindowLinkRmScale`, the integrated Hessian
bound of Prop 12.21 for the split rows (`LimitRow.eventually_hessian_lintegral_le` on
`CentredPastRows.splitRow`), the Hessian subsolution `heatHessianSubsolution` and the local mean
value inequality `ricciFlowLocalMeanValueAt_of_two_le`.

Write `m = φ(κ κ' ψ n)`, `xₙ = Lc.chart (κ κ' ψ n) x`, `T = zₘ + 1/2` (the row time of
`h.limitRow`) and `J_ε = [-5/8, -1/2 - ε]`. The link point `(xₙ, T + s)`, `s ∈ J_ε`, lies at
time `zₘ + 1/2 + s ∈ [zₘ - 1/8, zₘ - ε]`, before the static point `(pₘ, zₘ)`.

Both children take a scale `r ∈ (0, 1]` and assume the curvature floor `r_Rm ≥ r` at the link
points (as supplied by `centredLimitWindowLinkRmScale`). They then give, uniformly in `s ∈ J_ε`:

* `CentredLimitWindowLinkBallVolumeStatement`: a volume floor `|B_{T+s}(xₙ, r/8)| ≥ v`.
* `CentredLimitWindowLinkKernelFloorStatement`: a floor `K(pₘ, zₘ; w, s') ≥ c` for the
  conjugate heat kernel at the static point, on the backward cylinder
  `B_{T+s}(xₙ, r/2) × [T + s - (r/2)², T + s]`.

These are the two non-generic inputs of the mean value inequality at scale `r/2`.

## Refutation pass

* **Not vacuous.** Static flat rows `ℝ² × T²`, linear `y`: the curvature floor holds for every
  `r ≤ 1` (the torus factor only needs to be large), volumes are Euclidean and the kernel is an
  explicit Gaussian, positive on the cylinder. The gap `zₘ - s'` lies in `[ε, 1/8 + 1/4]`.
* **Ball radii.** The cylinder uses `r/2`, not `r`. On `B(xₙ, r/2)` the 1-Lipschitz curvature
  radius stays `≥ r/2`, so no point of the cylinder approaches the singular set. With radius `r`
  the boundary of the ball could reach `r_Rm = 0`, where a uniform kernel floor is not clear.
* **Junk values.** Times read lie in `[zₘ - 1/8 - 1/4, zₘ - ε] ⊆ [zₘ - δₘ⁻¹, zₘ)`, inside the
  regular slab of `h.poleSource m` and strictly before its pole `zₘ`. So the kernel read is the
  genuine conjugate kernel (`poleSource_kernel_eq`). The volume is the Riemannian volume of the
  original metric at a regular time.
* **Uniformity.** `v` and `c` depend on `r` and `ε` and on the fixed data, not on `n` or `s`.
  The conclusions are eventual in `n`.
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

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩


/-! ## The children -/

/-- **Child (κ1b-2-i-a): volume floor at the link points.** The binders of (κ1b-2-i), a scale
`r ∈ (0, 1]` and a curvature floor `r_Rm(xₙ, T + s) ≥ r` on `J_ε`. Then for some `v > 0`,
eventually `|B_{T+s}(xₙ, r/8)| ≥ v` for all `s ∈ J_ε`.

*Route.* Use the volume floor from curvature and entropy
(`volume_ball_ge_of_curvatureRadius_and_entropy_on_interval`). It
applies at radius `r/(8n)`, which is `< r_Rm/n`, with the pointed Nash entropy at
`(xₙ, T + s)` bounded below. That lower bound comes from the entropy at `(pₘ, zₘ)`
(`splitRow_entropy`) and the `P*`-membership of `(xₙ, T + s)` at a bounded parameter, as in
the proved (b′) adapter `centredLimitWindowLinkCoordSup'`, via the Nash entropy transport budget
`waitingTransportNashBudget` (as in `volume_ball_ge_uniform_of_original_parabolicNeighborhood`).
Size: 250–400.

*Refute verdict.* True; see the module docstring. -/
def CentredLimitWindowLinkBallVolumeStatement (E : Type uE) [NormedAddCommGroup E]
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
          ∃ v : ℝ, 0 < v ∧ ∀ᶠ n in atTop, ∀ s ∈ Icc (-5 / 8 : ℝ) (-1 / 2 - ε),
            ENNReal.ofReal v ≤ sliceVolume (X (φ ((κ ∘ κ' ∘ ψ) n))).data.S.base.metric
              ((h.limitRow Y hent (φ ((κ ∘ κ' ∘ ψ) n))).T + s)
              (riemannianBallOf ((X (φ ((κ ∘ κ' ∘ ψ) n))).data.S.base.metric
                ((h.limitRow Y hent (φ ((κ ∘ κ' ∘ ψ) n))).T + s))
                (Lc.chart ((κ ∘ κ' ∘ ψ) n) x) (r / 8))

/-- **Child (κ1b-2-i-b): conjugate kernel floor on the cylinder at the link points.** The
binders of (κ1b-2-i), a scale `r ∈ (0, 1]` and a curvature floor `r_Rm(xₙ, T + s) ≥ r` on `J_ε`.
Then for some `c > 0`, eventually, for all `s ∈ J_ε`, `s' ∈ [T + s - (r/2)², T + s]` and
`w' ∈ B_{T+s}(xₙ, r/2)`, `K(pₘ, zₘ; w', s') ≥ c`. The kernel is the regular-slab kernel of
`h.poleSource m`, which is the kernel `K` of the split rows `CentredPastRows.splitRow`.

*Route.* Use the same Chapman–Kolmogorov / local Gaussian floor as the proved
`centredBaseKernelFloor` (Lane C, `kernel_chart_lower_of_rowGen` plus a ball-mass floor),
uniformly along the link. By the proved forward transport, the link points converge within `C`
to the compact worldline of `x` over `J_ε` in `ℛ`. The cylinders sit at curvature scale
`≥ r/2`, and the base-changed kernel is positive and continuous on `ℛ_{(-∞,-1/2)}`
(line 7131). A compactness argument over `s ∈ J_ε` (finitely many slice times, each with the
`density_lower` window of `CentredPastRows.baseSlice`) gives one `c`. Size: beyond 400; split
further if needed.

*Refute verdict.* True; see the module docstring. Risk: the uniformity in `s` uses the
compactness of the link worldline segment, not just a single slice time. -/
def CentredLimitWindowLinkKernelFloorStatement (E : Type uE) [NormedAddCommGroup E]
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
          ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ s ∈ Icc (-5 / 8 : ℝ) (-1 / 2 - ε),
            ∀ s' ∈ Icc ((h.limitRow Y hent (φ ((κ ∘ κ' ∘ ψ) n))).T + s - (r / 2) ^ 2)
              ((h.limitRow Y hent (φ ((κ ∘ κ' ∘ ψ) n))).T + s),
            ∀ w' ∈ riemannianBallOf ((X (φ ((κ ∘ κ' ∘ ψ) n))).data.S.base.metric
                ((h.limitRow Y hent (φ ((κ ∘ κ' ∘ ψ) n))).T + s))
                (Lc.chart ((κ ∘ κ' ∘ ψ) n) x) (r / 2),
              c ≤ (h.poleSource (φ ((κ ∘ κ' ∘ ψ) n))).kernel (p (φ ((κ ∘ κ' ∘ ψ) n)))
                (z (φ ((κ ∘ κ' ∘ ψ) n))).time w' s'

end RicciFlow.Bamler.Structure
