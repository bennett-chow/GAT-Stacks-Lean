/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitWindowLinkEarlyDriftGenSplit
import RicciFlow.Bamler.Structure.CentredLimitWindowLinkKernelFloorGenPort
import RicciFlow.Bamler.Structure.CentredLimitWindowLinkTimeLipschitzGenSplit
import RicciFlow.Bamler.Structure.CentredLimitWindowCoordinateGenProof
import RicciFlow.Bamler.Structure.CentredLimitPastSplittingChildren
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingHessianSmall
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingHessianSmallDim
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingFrontier
import RicciFlow.Geometry.Operator.Hessian.GradientNorm

/-! # Step 5 (Gen): (κ1b-2-i-b-Gen) ⟹ (κ1b-2-i-Gen), split by file

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 7127–7131. Target: the open port step
`CentredLimitWindowLinkRateDecayGen_of_kernelFloorStepStatement E n`
(`CentredLimitWindowLinkEarlyDriftGenSplit.lean:488`), port of the proved `n = 4` closer
`centredLimitWindowLinkRateDecay_of_floors` (`CentredLimitWindowLinkRateDecayProof.lean:161`).

The `n = 4` closer reads three inputs beyond the kernel floor:

* (5a) the ball volume `centredLimitWindowLinkBallVolume` (`CentredLimitWindowLinkBallVolumeProof
  .lean:174`), stated for `CentredPastRows`. Its Gen form is the child
  `CentredLimitWindowLinkBallVolumeStatementGen` below (open port child).
* (5b) the curvature-radius scale `centredLimitWindowLinkRmScale`. Its Gen form is PROVED:
  `centredLimitWindowLinkRmScaleGen` (`CentredLimitWindowLinkTimeLipschitzGenSplit.lean:357`),
  with the same binders as (κ1b-2-i-Gen) up to the link; reused here.
* the generic pointwise Hessian bound on a limit row (`rdc_hess_le`, private in the `n = 4` file,
  stated for any `LimitRow` with `2 ≤ finrank E`); copied below as `rdg_hess_le`.

Proved here:

* (5c) `centredLimitWindowLinkRateDecayGen_of_floors`: (κ1b-2-i-Gen) over (5a-Gen) and
  (κ1b-2-i-b-Gen), the port of the `n = 4` closer (`h.splitRow ↦ h.pastSplitRow`,
  `h.limitRow ↦ h.pastLimitRow`, `(z m).time ↦ s m`, `h.start_add ↦ h.pastStartAdd`,
  `h.slab ↦ h.pastSlab`, `h.tendsto ↦ h.tol_tendsto`, `finrank E = 4 ↦ finrank E = n ≥ 2`);
* `centredLimitWindowLinkRateDecayGen_of_kernelFloorStep`: step 5 over (5a-Gen);
* `centredLimitWindowLinkEarlyDriftOfStepCaptureGen_of_ballVolume`: the leaf `linkPort`
  (κ1b-2-P-Gen) over (5a-Gen) alone (step 4 is proved, J359).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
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

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩
private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : MeasurableSpace X.M := borel _
private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : BorelSpace X.M := ⟨rfl⟩

/-! ## (5a-Gen): the ball-volume child -/

/-- **Child (κ1b-2-i-a-Gen), open port child: volume floor at the link points** (Bamler III lines
7127–7131). The binders of (κ1b-2-i-b-Gen) `CentredLimitWindowLinkKernelFloorStatementGen`: a
slack `ε ∈ (0, 1/8)`, a scale `r ∈ (0, 1]` and a curvature floor `r_Rm(xⱼ, T + τ) ≥ r` on
`J_ε = [-5/8, -1/2 - ε]`. Then for some `v > 0`, eventually `|B_{T+τ}(xⱼ, r/8)| ≥ v` for all
`τ ∈ J_ε`.

*Why true.* The `n = 4` text `CentredLimitWindowLinkBallVolumeStatement`
(`CentredLimitWindowLinkRateDecayFloorChildren.lean:90`) with the Gen vocabulary (`Fin 2 ↦
Fin (n - 2)`, `h.limitRow ↦ h.pastLimitRow`, `(z m).time ↦ s m`, `window… ↦ window…Gen`,
`c.dim = 4 ↦ c.dim = n`), PROVED at `n = 4` by `centredLimitWindowLinkBallVolume`
(`CentredLimitWindowLinkBallVolumeProof.lean:174`): the link points lie in one
`P*(pⱼ, sⱼ; Λ', 1/2, 1/2)` (the `P*` radius of the compact link segment, the forward static
distortion and the dimension-free `P*` transport `closedUnitRicciSourcePStarScaleTransport`), the
entropy transport `pointedNashEntropy_ge_of_transport_and_waiting_time` from the pole anchor
`𝒩_{pⱼ,sⱼ}(sⱼ - start) ≥ -A` (`CentredSplitRowsGen.entropy_lower`) bounds `𝒩_{xⱼ,T+τ}(q²)` at
`q = r/(8 finrank E)`, and `volume_ball_ge_entropy_of_scalar_le` gives the floor. Every constant
there is already in terms of `finrank E`. *Port route.* The first half (link segment, glued maps
`Dg`, `P*` radius, reach, static distortion, overlap) is already ported in
`centredLimitWindowLinkCoordSupGen'` (`CentredLimitWindowLinkCoordSupGenPort.lean:176`, J352),
with the Gen radius `centredWindowChartPStarRadiusGen_of_rowBound
centredWindowRowPoleKernelBoundGen` at window `a = -1`. That radius gives membership in
`P*(pⱼ, sⱼ; Λ, 3/2, 1/2)`, not the `n = 4` `P*(…; Λ, 1/2, 1/2)`, so the private row lemma
`lbv_row_volume` (`CentredLimitWindowLinkBallVolumeProof.lean:67`) must be re-run at base time
`sⱼ - 3/2` (the transport/waiting-time constants change; still dimension-free).
Not vacuous: static flat rows `ℝ^{n-2} × T²` with linear `y` (Euclidean volumes).
*Size.* About 350 lines (the 477-line `n = 4` file, first half copied from J352's port). -/
def CentredLimitWindowLinkBallVolumeStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], EpsRegCodimTwoDomainStatement.{u} E →
  Module.finrank ℝ E = n → 2 ≤ n →
  ∀ [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))]
    (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C →
    (∀ (c : R.flow.RegularChart) (τ : ℝ), τ ∈ c.times → τ < -1 / 2 → c.dim = n →
      ∀ q, metricRm04At (c.metric τ) q = 0) →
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
    ∀ yS : Fin (n - 2) → windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t) → ℝ,
      Lc.CoordinateLimit (centredPoleCoordsGen B y s p) (κ ∘ κ' ∘ ψ) yS →
      (∀ a b x, (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t)).inner x
        (gradientFun (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))
          (yS a) x)
        (gradientFun (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))
          (yS b) x) = if a = b then 1 else 0) →
      (∀ a x, hessTensorAt (windowSliceMetricGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))
        (yS a) x = 0) →
    ∀ Φ : windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t) ×
        EuclideanSpace ℝ (Fin (n - 2)) →
        windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t),
      Continuous Φ → (∀ x, Φ (x, 0) = x) → (∀ x v w, Φ (Φ (x, v), w) = Φ (x, v + w)) →
      (∀ x v, windowVecGen yS (Φ (x, v)) = windowVecGen yS x + v) →
    ∀ (x : windowSliceComponentGen R.flow (windowCentrePointGen c₀ q₀ hc₀d hc₀t))
      (q' : c.Carrier), WindowFiberLinkGen c hq q' (x : SliceManifold R.flow (-5 / 8) n) →
        ∀ ε : ℝ, 0 < ε → ε < 1 / 8 → ∀ r : ℝ, 0 < r → r ≤ 1 →
          (∀ᶠ j in atTop, ∀ τ ∈ Icc (-5 / 8 : ℝ) (-1 / 2 - ε),
            ENNReal.ofReal r ≤ curvatureRadius (X (φ ((κ ∘ κ' ∘ ψ) j))).data.S
              (Lc.chart ((κ ∘ κ' ∘ ψ) j) x) ((h.pastLimitRow Y hent (φ ((κ ∘ κ' ∘ ψ) j))).T + τ)) →
          ∃ v : ℝ, 0 < v ∧ ∀ᶠ j in atTop, ∀ τ ∈ Icc (-5 / 8 : ℝ) (-1 / 2 - ε),
            ENNReal.ofReal v ≤ sliceVolume (X (φ ((κ ∘ κ' ∘ ψ) j))).data.S.base.metric
              ((h.pastLimitRow Y hent (φ ((κ ∘ κ' ∘ ψ) j))).T + τ)
              (riemannianBallOf ((X (φ ((κ ∘ κ' ∘ ψ) j))).data.S.base.metric
                ((h.pastLimitRow Y hent (φ ((κ ∘ κ' ∘ ψ) j))).T + τ))
                (Lc.chart ((κ ∘ κ' ∘ ψ) j) x) (r / 8))

/-! ## The generic step: a pointwise Hessian bound on a limit row -/

/-- **Pointwise Hessian bound from the integrated one**, on a limit row with a strong splitting
map (a copy of the private `rdc_hess_le`, `CentredLimitWindowLinkRateDecayProof.lean:65`, which is
stated for any limit row with `2 ≤ finrank E`). If `r` is a curvature radius at `(x, t₀)`, the
cylinder `[t₀ - r², t₀]` lies in the open splitting band, `|B_{t₀}(x, r/4)| ≥ v`, the conjugate
kernel is `≥ c` on the cylinder over `B_{t₀}(x, r)`, and `∫∫ |∇²yₐ|² dν ds ≤ e` over the
cylinder, then `|∇²yₐ|²(x, t₀) ≤ C/(r² v) c⁻¹ e`. -/
private theorem rdg_hess_le [NeZero (Module.finrank ℝ E)] (hn2 : 2 ≤ Module.finrank ℝ E) :
    ∃ Ca : ℝ, 0 ≤ Ca ∧ ∀ {Y : ℝ} (Z : LimitRow.{u} E Y) {k : ℕ}
      {y : Fin k → ℝ → Z.M → ℝ},
      IsStrongSplittingMap Z.S.base.metric Z.K Z.T Z.tolerance 1 Z.p y →
      ∀ (a : Fin k) (x : Z.M) (t₀ r v c e : ℝ), 0 < r → 0 < v → 0 < c → 0 ≤ e →
      splittingStart Z.T Z.tolerance 1 < t₀ - r ^ 2 →
      t₀ < splittingEnd Z.T Z.tolerance 1 →
      IsCurvatureRadius Z.S x t₀ r →
      ENNReal.ofReal v ≤ sliceVolume Z.S.base.metric t₀
        (riemannianBallOf (Z.S.base.metric t₀) x (r / 4)) →
      (∀ s ∈ Icc (t₀ - r ^ 2) t₀, ∀ w ∈ riemannianBallOf (Z.S.base.metric t₀) x r,
        c ≤ Z.K Z.p Z.T w s) →
      ∫⁻ s in Icc (t₀ - r ^ 2) t₀, ∫⁻ w,
        ENNReal.ofReal (normSq0S (Z.S.base.metric s) w 2
          (hessTensorAt (Z.S.base.metric s) (y a s) w))
          ∂conjugateKernelMeasure Z.S.base.metric Z.K Z.T Z.p s ≤ ENNReal.ofReal e →
      hessFamilyNormSq Z.S.base.metric (y a) t₀ x ≤ Ca / (r ^ 2 * v) * c⁻¹ * e := by
  obtain ⟨Cb, hCb, hHessC⟩ := heatHessianSubsolution.{u, uE} (Module.finrank ℝ E)
  obtain ⟨Ca, hCa, hMVC⟩ := ricciFlowLocalMeanValueAt_of_two_le.{u, uE} hn2 Cb hCb
  refine ⟨Ca, hCa, ?_⟩
  intro Y Z k y hy a x t₀ r v c e hr hv hc he hlo hhi hcr hvolB hden hint
  have hδ := Z.tolerance_mem
  have horder := splitting_time_order (T := Z.T) hδ.1 hδ.2 one_pos
  have hcyl : Icc (t₀ - r ^ 2) t₀ ⊆
      Ioo (splittingStart Z.T Z.tolerance 1) (splittingEnd Z.T Z.tolerance 1) :=
    fun s hs => ⟨hlo.trans_le hs.1, hs.2.trans_lt hhi⟩
  have hcar : Icc (splittingStart Z.T Z.tolerance 1) (splittingEnd Z.T Z.tolerance 1) ⊆
      Z.D.carrier :=
    (Icc_subset_Icc le_rfl horder.2.le).trans Z.window
  have hreg : Ioo (splittingStart Z.T Z.tolerance 1) (splittingEnd Z.T Z.tolerance 1) ⊆
      Z.D.regular :=
    (Ioo_subset_Ioo le_rfl horder.2.le).trans Z.regularSlab
  obtain ⟨hfsm, hfsub⟩ := hHessC E rfl Z.M Z.D Z.S Z.isSolutionOn Z.flow _ _ horder.1 hcar
    hreg (Z.locallySmooth.mono le_rfl horder.2.le) (y a) (hy.smooth a) (hy.heat a)
  have hsub : ∀ s ∈ Ioo (t₀ - r ^ 2) t₀,
      ∀ w ∈ riemannianBallOf (Z.S.base.metric t₀) x r,
      deriv (fun s' => hessFamilyNormSq Z.S.base.metric (y a) s' w) s ≤
        sliceLaplacian Z.S.base.metric s (hessFamilyNormSq Z.S.base.metric (y a) s) w +
          Cb * r⁻¹ ^ 2 * hessFamilyNormSq Z.S.base.metric (y a) s w := by
    intro s hs w hw
    have hsI := hcyl (Ioo_subset_Icc_self hs)
    have h1 := hfsub s hsI w
    have h2 : Real.sqrt (normSq0S (Z.S.base.metric s) w 4 (Z.S.base.rm04 s w)) ≤ r⁻¹ ^ 2 :=
      hcr.2 s (hcar (Ioo_subset_Icc_self hsI))
        (abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2, sq_nonneg r]⟩) w hw
    have h3 : 0 ≤ hessFamilyNormSq Z.S.base.metric (y a) s w := normSq0S_nonneg _ _ _ _
    exact h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h2 hCb) h3))
  have hMVi := hMVC E rfl Z.M Z.D Z.S Z.isSolutionOn Z.flow x t₀ r hcr (hcyl.trans hreg)
    (Z.locallySmooth.mono hlo.le (by linarith [horder.2]))
    (hessFamilyNormSq Z.S.base.metric (y a))
    (hfsm.mono (prod_mono hcyl Subset.rfl)) (fun s _ w => normSq0S_nonneg _ _ _ _) hsub
  have : IsFiniteMeasure (sliceVolume Z.S.base.metric t₀) :=
    DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      _
  have hvol : v ≤ (sliceVolume Z.S.base.metric t₀
      (riemannianBallOf (Z.S.base.metric t₀) x (r / 4))).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hvolB
  have hdiv : Ca / (r ^ 2 * (sliceVolume Z.S.base.metric t₀
      (riemannianBallOf (Z.S.base.metric t₀) x (r / 4))).toReal) ≤ Ca / (r ^ 2 * v) :=
    div_le_div_of_nonneg_left hCa (by positivity) (mul_le_mul_of_nonneg_left hvol (sq_nonneg r))
  have htrans : ∫⁻ s in Icc (t₀ - r ^ 2) t₀,
      ∫⁻ w in riemannianBallOf (Z.S.base.metric t₀) x r,
        ENNReal.ofReal (hessFamilyNormSq Z.S.base.metric (y a) s w)
          ∂sliceVolume Z.S.base.metric s ≤
      ENNReal.ofReal c⁻¹ * ∫⁻ s in Icc (t₀ - r ^ 2) t₀, ∫⁻ w,
        ENNReal.ofReal (hessFamilyNormSq Z.S.base.metric (y a) s w)
          ∂conjugateKernelMeasure Z.S.base.metric Z.K Z.T Z.p s := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
    exact Z.lintegral_le_conjugate (hlo.le.trans hs.1) (by linarith [hs.2, horder.2, hhi])
      (Z.measurableSet_riemannianBallOf _ _ _) hc (fun w hw => hden s hs w hw) _
      (fun w => normSq0S_nonneg _ _ _ _)
  have hfin : ENNReal.ofReal (hessFamilyNormSq Z.S.base.metric (y a) t₀ x) ≤
      ENNReal.ofReal (Ca / (r ^ 2 * v) * c⁻¹ * e) := by
    calc ENNReal.ofReal (hessFamilyNormSq Z.S.base.metric (y a) t₀ x)
        ≤ _ := hMVi
      _ ≤ ENNReal.ofReal (Ca / (r ^ 2 * v)) * (ENNReal.ofReal c⁻¹ * ENNReal.ofReal e) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hdiv) (htrans.trans (mul_le_mul' le_rfl hint))
      _ = ENNReal.ofReal (Ca / (r ^ 2 * v) * c⁻¹ * e) := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le), ← ENNReal.ofReal_mul (by positivity),
            mul_assoc]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hfin

/-! ## (5c): the closer -/

/-- **(5c) (κ1b-2-i-Gen) over the two floors** (port of `centredLimitWindowLinkRateDecay_of_floors`,
`CentredLimitWindowLinkRateDecayProof.lean:161`). With `r = min ρ 1 / 2`, `ρ` the curvature floor
of `centredLimitWindowLinkRmScaleGen`: the rate is the Laplacian of the split coordinates (heat
equation of `pastSplitRow_split`), `|Δ U| ≤ √n |∇² U|`, the pointwise Hessian is bounded by the
integrated one (`rdg_hess_le`, with the ball volume (5a-Gen) and the kernel floor), and the
integrated Hessian is eventually small (`LimitRow.eventually_hessian_lintegral_le`). -/
theorem centredLimitWindowLinkRateDecayGen_of_floors {n : ℕ}
    (hV : CentredLimitWindowLinkBallVolumeStatementGen.{u} E n)
    (hKf : CentredLimitWindowLinkKernelFloorStatementGen.{u} E n) :
    CentredLimitWindowLinkRateDecayStatementGen.{u} E n := by
  intro _ hEps hdim hn2 _ A X y s p B δ D h Y hent φ R C hlim hflat κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hp κ' hκ' c q hq yinf hcd hci hcq hsm hid hy0 hconv hcpt hext Lc hreach ψ hψ yS hcoord
    hgram hhess Φ hΦ hΦ0 hadd hvec x q' hlink a ε hε hε8 Dr hDr η hη
  obtain ⟨ρ, hρ0, hρev⟩ := centredLimitWindowLinkRmScaleGen n hEps hdim hn2 A X y s p B δ D h
    Y hent φ R C hlim hflat κ hκ c₀ q₀ hq₀ hc₀d hc₀t hp κ' hκ' c q hq yinf hcd hci hcq hsm hid
    hy0 hconv hcpt hext Lc hreach ψ hψ yS hcoord hgram hhess Φ hΦ hΦ0 hadd hvec x q' hlink
  have hr₀ : 0 < min ρ 1 := lt_min hρ0 one_pos
  have hr₀1 : min ρ 1 ≤ 1 := min_le_right _ _
  have hfl : ∀ᶠ j in atTop, ∀ τ ∈ Icc (-5 / 8 : ℝ) (-1 / 2 - ε),
      ENNReal.ofReal (min ρ 1) ≤ curvatureRadius (X (φ ((κ ∘ κ' ∘ ψ) j))).data.S
        (Lc.chart ((κ ∘ κ' ∘ ψ) j) x) ((h.pastLimitRow Y hent (φ ((κ ∘ κ' ∘ ψ) j))).T + τ) := by
    filter_upwards [hρev] with j hj τ hτ
    exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (hj τ ⟨hτ.1, by linarith [hτ.2]⟩)
  obtain ⟨v, hv, hvev⟩ := hV hEps hdim hn2 A X y s p B δ D h Y hent φ R C hlim hflat κ hκ
    c₀ q₀ hq₀ hc₀d hc₀t hp κ' hκ' c q hq yinf hcd hci hcq hsm hid hy0 hconv hcpt hext Lc hreach
    ψ hψ yS hcoord hgram hhess Φ hΦ hΦ0 hadd hvec x q' hlink ε hε hε8 (min ρ 1) hr₀ hr₀1 hfl
  obtain ⟨cK, hcK, hcev⟩ := hKf hEps hdim hn2 A X y s p B δ D h Y hent φ R C hlim hflat κ
    hκ c₀ q₀ hq₀ hc₀d hc₀t hp κ' hκ' c q hq yinf hcd hci hcq hsm hid hy0 hconv hcpt hext Lc
    hreach ψ hψ yS hcoord hgram hhess Φ hΦ hΦ0 hadd hvec x q' hlink ε hε hε8 (min ρ 1) hr₀
    hr₀1 hfl
  have hr : 0 < min ρ 1 / 2 := half_pos hr₀
  have hr2 : (min ρ 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith
  obtain ⟨Ca, hCa, hG⟩ := rdg_hess_le (E := E) (by rw [hdim]; exact hn2)
  have hBc : 0 ≤ Ca / ((min ρ 1 / 2) ^ 2 * v) * cK⁻¹ := by positivity
  have hn0 : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  obtain ⟨e', he0, he1, heε, hBe⟩ : ∃ e' : ℝ, 0 < e' ∧ e' ≤ 1 / 2 ∧ e' ≤ ε ∧
      (Module.finrank ℝ E : ℝ) * (Ca / ((min ρ 1 / 2) ^ 2 * v) * cK⁻¹ * e') ≤ η ^ 2 := by
    set Bc := Ca / ((min ρ 1 / 2) ^ 2 * v) * cK⁻¹ with hBcdef
    set nE := (Module.finrank ℝ E : ℝ) with hnE
    refine ⟨min (min (1 / 2) ε) (η ^ 2 / (nE * (Bc + 1))), lt_min (lt_min (by norm_num) hε)
      (by positivity), (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), ?_⟩
    have h1 : min (min (1 / 2) ε) (η ^ 2 / (nE * (Bc + 1))) ≤ η ^ 2 / (nE * (Bc + 1)) :=
      min_le_right _ _
    have h2 : nE * (Bc * (η ^ 2 / (nE * (Bc + 1)))) ≤ η ^ 2 := by
      rw [show nE * (Bc * (η ^ 2 / (nE * (Bc + 1)))) = η ^ 2 * (Bc / (Bc + 1)) by
        field_simp]
      exact mul_le_of_le_one_right (sq_nonneg η) ((div_le_one (by linarith)).2 (by linarith))
    calc nE * (Bc * min (min (1 / 2) ε) (η ^ 2 / (nE * (Bc + 1))))
        ≤ nE * (Bc * (η ^ 2 / (nE * (Bc + 1)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hBc) hn0.le
      _ ≤ η ^ 2 := h2
  have hinv : (2 : ℝ) ≤ e'⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) he0]
    linarith
  have hint := LimitRow.eventually_hessian_lintegral_le (X := h.pastSplitRow Y hent)
    h.tol_tendsto (h.pastSplitRow_split Y hent) (e := e') ⟨he0, by linarith⟩
    (τ₀ := -1 / 8 - (min ρ 1 / 2) ^ 2) (τ₁ := -ε) (by linarith) (by linarith)
  have hσt := (hκ.comp (hκ'.comp hψ)).tendsto_atTop
  have hφσ : Tendsto (fun j => φ ((κ ∘ κ' ∘ ψ) j)) atTop atTop :=
    hlim.1.tendsto_atTop.comp hσt
  have hδev : ∀ᶠ i in atTop, δ i < ε := h.tol_tendsto.eventually (gt_mem_nhds hε)
  filter_upwards [hfl, hvev, hcev, hφσ.eventually hint, hDr, hφσ.eventually hδev]
    with j hflj hvj hcj hij hdj hδj τ hτ
  have hT : (h.pastLimitRow Y hent (φ ((κ ∘ κ' ∘ ψ) j))).T = s (φ ((κ ∘ κ' ∘ ψ) j)) + 1 / 2 :=
    rfl
  have hst := h.pastStartAdd (φ ((κ ∘ κ' ∘ ψ) j))
  have hend : splittingEnd (s (φ ((κ ∘ κ' ∘ ψ) j))) (δ (φ ((κ ∘ κ' ∘ ψ) j))) 1 =
      s (φ ((κ ∘ κ' ∘ ψ) j)) - δ (φ ((κ ∘ κ' ∘ ψ) j)) := by
    simp only [splittingEnd, one_pow, mul_one]
  have hlo : splittingStart (s (φ ((κ ∘ κ' ∘ ψ) j))) (δ (φ ((κ ∘ κ' ∘ ψ) j))) 1 <
      (h.pastLimitRow Y hent (φ ((κ ∘ κ' ∘ ψ) j))).T + τ - (min ρ 1 / 2) ^ 2 := by
    rw [hT]; linarith [hτ.1]
  have hhi : (h.pastLimitRow Y hent (φ ((κ ∘ κ' ∘ ψ) j))).T + τ <
      splittingEnd (s (φ ((κ ∘ κ' ∘ ψ) j))) (δ (φ ((κ ∘ κ' ∘ ψ) j))) 1 := by
    rw [hT, hend]; linarith [hτ.2]
  -- the curvature radius `r = min ρ 1 / 2` of the split row
  have hcr1 := isCurvatureRadius_of_lt (X (φ ((κ ∘ κ' ∘ ψ) j))).data.S hr
    (lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hr₀).2 (half_lt_self hr₀)) (hflj τ hτ))
  have hcr : IsCurvatureRadius (h.pastSplitRow Y hent (φ ((κ ∘ κ' ∘ ψ) j))).S
      (Lc.chart ((κ ∘ κ' ∘ ψ) j) x) ((h.pastLimitRow Y hent (φ ((κ ∘ κ' ∘ ψ) j))).T + τ)
      (min ρ 1 / 2) :=
    ⟨hcr1.1, fun s' hs' hst' w hw => hcr1.2 s'
      ((X (φ ((κ ∘ κ' ∘ ψ) j))).domain.regular_subset (h.pastSlab _ hs')) hst' w hw⟩
  have hvol := hvj τ hτ
  rw [show min ρ 1 / 8 = min ρ 1 / 2 / 4 by ring] at hvol
  have hint' := (lintegral_mono_set (Icc_subset_Icc
    (show (h.pastSplitRow Y hent (φ ((κ ∘ κ' ∘ ψ) j))).T + (-1 / 8 - (min ρ 1 / 2) ^ 2) ≤
      (h.pastLimitRow Y hent (φ ((κ ∘ κ' ∘ ψ) j))).T + τ - (min ρ 1 / 2) ^ 2 by
        rw [hT]; dsimp only; linarith [hτ.1])
    (show (h.pastLimitRow Y hent (φ ((κ ∘ κ' ∘ ψ) j))).T + τ ≤
      (h.pastSplitRow Y hent (φ ((κ ∘ κ' ∘ ψ) j))).T + -ε by
        rw [hT]; dsimp only; linarith [hτ.2]))).trans (hij a)
  have hH := hG (h.pastSplitRow Y hent (φ ((κ ∘ κ' ∘ ψ) j))) (h.pastSplitRow_split Y hent _) a
    (Lc.chart ((κ ∘ κ' ∘ ψ) j) x) _ (min ρ 1 / 2) v cK e' hr hv hcK he0.le hlo hhi hcr hvol
    (fun s' hs' w hw => hcj τ hτ s' hs' w hw) hint'
  -- the rate is the Laplacian
  have hband : (h.pastLimitRow Y hent (φ ((κ ∘ κ' ∘ ψ) j))).T + τ ∈
      Icc (splittingStart (s (φ ((κ ∘ κ' ∘ ψ) j))) (δ (φ ((κ ∘ κ' ∘ ψ) j))) 1)
        (splittingEnd (s (φ ((κ ∘ κ' ∘ ψ) j))) (δ (φ ((κ ∘ κ' ∘ ψ) j))) 1) :=
    ⟨hlo.le.trans (by linarith [sq_nonneg (min ρ 1 / 2)]), hhi.le⟩
  have hheat := (h.pastSplitRow_split Y hent (φ ((κ ∘ κ' ∘ ψ) j))).heat a _ hband
    (Lc.chart ((κ ∘ κ' ∘ ψ) j) x)
  have hJ : (-5 / 8 : ℝ) < -1 / 2 - ε := by linarith
  have hf : HasDerivWithinAt (fun σ : ℝ => (h.pastLimitRow Y hent (φ ((κ ∘ κ' ∘ ψ) j))).T + σ) 1
      (Icc (-5 / 8 : ℝ) (-1 / 2 - ε)) τ :=
    (hasDerivWithinAt_id τ _).const_add _
  have hmaps : MapsTo (fun σ : ℝ => (h.pastLimitRow Y hent (φ ((κ ∘ κ' ∘ ψ) j))).T + σ)
      (Icc (-5 / 8 : ℝ) (-1 / 2 - ε))
      (Icc (splittingStart (s (φ ((κ ∘ κ' ∘ ψ) j))) (δ (φ ((κ ∘ κ' ∘ ψ) j))) 1)
        (splittingEnd (s (φ ((κ ∘ κ' ∘ ψ) j))) (δ (φ ((κ ∘ κ' ∘ ψ) j))) 1)) :=
    fun σ hσ => ⟨by rw [hT]; linarith [hσ.1], by rw [hT, hend]; linarith [hσ.2]⟩
  have heq := (uniqueDiffOn_Icc hJ τ hτ).eq_deriv _ (hdj τ hτ) (hheat.comp τ hf hmaps)
  rw [heq, mul_one]
  -- `|Δ U| ≤ √n |∇² U|`
  have hsmU := splitting_component_contMDiff
    ((h.pastSplitRow_split Y hent (φ ((κ ∘ κ' ∘ ψ) j))).smooth a) hband
  have hl := laplacian_sq_le_dim_mul_normSq_hessTensorAt
    ((h.pastSplitRow Y hent (φ ((κ ∘ κ' ∘ ψ) j))).S.base.metric
      ((h.pastLimitRow Y hent (φ ((κ ∘ κ' ∘ ψ) j))).T + τ)) hsmU (Lc.chart ((κ ∘ κ' ∘ ψ) j) x)
  calc _ ≤ _ := Real.abs_le_sqrt hl
    _ ≤ Real.sqrt ((Module.finrank ℝ E : ℝ) *
          (Ca / ((min ρ 1 / 2) ^ 2 * v) * cK⁻¹ * e')) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hH hn0.le)
    _ ≤ Real.sqrt (η ^ 2) := Real.sqrt_le_sqrt hBe
    _ = η := Real.sqrt_sq hη.le

/-! ## Step 5 and the leaf `linkPort` over (5a-Gen) -/

/-- **Step 5 (Gen) over the ball volume (5a-Gen).** -/
theorem centredLimitWindowLinkRateDecayGen_of_kernelFloorStep {n : ℕ}
    (hV : CentredLimitWindowLinkBallVolumeStatementGen.{u} E n) :
    CentredLimitWindowLinkRateDecayGen_of_kernelFloorStepStatement.{u} E n :=
  fun hKf => centredLimitWindowLinkRateDecayGen_of_floors hV hKf

/-- **The leaf `linkPort` (κ1b-2-P-Gen) over the ball volume (5a-Gen) alone**: step 4 is proved
(`centredLimitWindowLinkKernelFloorGen_of_cylinderSubconverge`, J359), and
`centredLimitWindowLinkEarlyDriftOfStepCaptureGen_of_rateDecayStep` closes `linkPort` over
step 5. -/
theorem centredLimitWindowLinkEarlyDriftOfStepCaptureGen_of_ballVolume {n : ℕ}
    (hV : CentredLimitWindowLinkBallVolumeStatementGen.{u} E n) :
    CentredLimitWindowLinkEarlyDriftOfStepCaptureStatementGen.{u} E n :=
  centredLimitWindowLinkEarlyDriftOfStepCaptureGen_of_rateDecayStep
    (centredLimitWindowLinkRateDecayGen_of_kernelFloorStep hV)

end RicciFlow.Bamler.Structure
