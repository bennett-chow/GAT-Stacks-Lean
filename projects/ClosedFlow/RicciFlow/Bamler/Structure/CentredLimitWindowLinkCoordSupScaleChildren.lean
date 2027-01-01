/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitWindowLinkRmScaleProof

/-! # (κ1b-1b′): the coordinate bound along the window link at the curvature scale

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_splitting_map_HE_control_beyond`
(TeX l.6454, used at l.7129); HK paper arXiv:2008.07093v3, `HK08-arxiv-3.tex`,
`Prop_Var_location_Ric_bound` and `Cor_P_sub_Pvar`(a) (l.1905–1925).

**OFF-ROUTE: the original (κ1b-1b) `CentredLimitWindowLinkCoordSupStatement`**
(`CentredLimitWindowLinkTimeLipschitzProof.lean`) bounds the coordinates on a fixed ball
`B(xₙ, Tₙ + s, 1/4)` over a fixed backward window `1/8`. It is true, but its proof needs a
variance bound for row conjugate heat kernels at points with no curvature control, and that
bound is not in the tree. It is replaced here by a primed sibling at the curvature scale.

* (κ1b-1b′) `CentredLimitWindowLinkCoordSupStatement'`: the binders of (κ1b). For every
  `ρ ∈ (0, 1]` that is eventually a curvature-radius floor at the link points
  `xₙ = Lc.chart n x`, row times `Tₙ + s`, the coordinates are bounded on the cylinders
  `B(xₙ, Tₙ + s, ρ/4) × [Tₙ + s - ρ²/8, Tₙ + s]`. This is exactly the cylinder of the
  interior estimate `caloricLaplacianInteriorBoundScale`.
* (child) `ClosedUnitRicciSourcePStarScaleTransportStatement`: `P*` transport at scale `ρ`, the
  backward half of a rescaled `mem_kernelParabolicNeighborhood_of_local_ricci`.

`centredLimitWindowLinkTimeLipschitz_of_coordSup'` proves the unchanged frozen (κ1b-1)
`CentredLimitWindowLinkTimeLipschitzStatement` from (κ1b-1b′), with (κ1b-1a) and (κ1b-1c)
proved (`centredLimitWindowLinkRmScale`, `caloricLaplacianInteriorBoundScale`).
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

/-- **(κ1b-1b′): the coordinates along the link are bounded on the curvature-scale cylinders**
(Bamler III `Lem_splitting_map_HE_control_beyond`, TeX l.6454; HK `Cor_P_sub_Pvar`(a)). The
binders of (κ1b). If `ρ ∈ (0, 1]` is eventually a floor `r_Rm(xₙ, Tₙ + s) ≥ ρ` on
`s ∈ [-5/8, -1/2]`, then for each `a` there is `K` with, eventually, `|Yₐ(t, x')| ≤ K` for
`t ∈ [Tₙ + s - ρ²/8, Tₙ + s]` and `d_{Tₙ + s}(xₙ, x') ≤ ρ/4`.

*Truth check.* The points `Qₙ,ₛ = Dg.map (c'(b, s))` of the compact link segment lie in one
`P*(pₙ, zₙ; Λ, 1/2, 1/2)` (`centredChartFamilyPStarRadius`), and `d(Qₙ,ₛ, xₙ) → 0` uniformly in
`s` (as in `centredLimitWindowLinkRmScale`). The floor `ρ` at `xₙ` bounds the Ricci curvature on
`B(xₙ, Tₙ + s, ρ/2)` over `|t - (Tₙ + s)| ≤ ρ²/4`, so `P*` transport at scale `ρ` puts both
`(Qₙ,ₛ, Tₙ + s)` and the cylinder into `P*(xₙ, Tₙ + s; A₀, ρ²/8, ρ²/8)`. The overlap containment
`kernelParabolicNeighborhood_subset_of_overlap_of_time_bounds` then puts the cylinder into
`P*(pₙ, zₙ; 2A₀ + Λ, 1/2, 1/2)`, where `abs_centredCoord_le_pstarHalf` bounds `|Y|`. Not vacuous
(flat rows, linear `y`). Size: 250–350 lines over the child. -/
def CentredLimitWindowLinkCoordSupStatement' (E : Type uE) [NormedAddCommGroup E]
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
        ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
          (∀ᶠ n in atTop, ∀ s ∈ Icc (-5 / 8 : ℝ) (-1 / 2),
            ENNReal.ofReal ρ ≤ curvatureRadius (X (φ ((κ ∘ κ' ∘ ψ) n))).data.S
              (Lc.chart ((κ ∘ κ' ∘ ψ) n) x) ((h.limitRow Y hent (φ ((κ ∘ κ' ∘ ψ) n))).T + s)) →
        ∀ a, ∃ K : ℝ, ∀ᶠ n in atTop, ∀ s ∈ Icc (-5 / 8 : ℝ) (-1 / 2),
          ∀ t ∈ Icc ((h.limitRow Y hent (φ ((κ ∘ κ' ∘ ψ) n))).T + s - ρ ^ 2 / 8)
            ((h.limitRow Y hent (φ ((κ ∘ κ' ∘ ψ) n))).T + s),
          ∀ x' : (X (φ ((κ ∘ κ' ∘ ψ) n))).data.M,
          riemannianEDistOf ((X (φ ((κ ∘ κ' ∘ ψ) n))).data.S.base.metric
              ((h.limitRow Y hent (φ ((κ ∘ κ' ∘ ψ) n))).T + s))
            (Lc.chart ((κ ∘ κ' ∘ ψ) n) x) x' ≤ ENNReal.ofReal (ρ / 4) →
          |centredPoleCoords B y (fun i => (z i).time) p (φ ((κ ∘ κ' ∘ ψ) n)) a t x'| ≤ K

variable (E) in
/-- **Child: `P*` transport at scale `ρ`** (HK `Prop_Var_location_Ric_bound`,
`Cor_P_sub_Pvar`(a); the backward half of a rescaled
`mem_kernelParabolicNeighborhood_of_local_ricci`). There is `A₀ = A₀(n)` such that, for a closed
unit Ricci source `X` whose kernel slab covers `[T - 1, T + 1]` and which is regular there, if
`r_Rm(x, T) ≥ ρ` with `0 < ρ ≤ 1`, then every `(x', t)` with `d_T(x, x') ≤ ρ/4` and
`t ∈ [T - ρ²/8, T]` lies in `P*(x, T; A₀, ρ²/8, ρ²/8)` of the supplied kernel.

*Truth check.* `ρ/2` is an admissible radius, so `|Ric| ≤ 4n²ρ⁻²` on `B(x, T, ρ/2)` over
`|s - T| ≤ ρ²/4`, which contains the balls `B(x', T, ρ/4)`. At the base time `s₀ = T - ρ²/8`:
`d_{W₁}(ν_{x,T}, ν_{x',t}) ≤ d_T(x, x') + d_{W₁}^{t}(ν_{x',T; t}, δ_{x'})` (triangle inequality
and `W₁`-monotonicity under the conjugate heat flow), and the terminal worldline moment bound
`kernel_terminal_worldline_moment_le` with `R = ρ/4`, `Λ = 4n²ρ⁻²` over `[s₀, T]` bounds the last
term by `L(n) √(T - t) ≤ L(n) ρ √(1/8)`, with `L(n)` depending only on `R/√(ρ²/8)` and
`Λ ρ²/8`, which are fixed. So `A₀ = 1/4 + L(n) √(1/8) + 1` works. Not vacuous (flat torus).
Size: 120–200 lines. -/
def ClosedUnitRicciSourcePStarScaleTransportStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∃ A₀ : ℝ≥0, ∀ (X : ClosedUnitRicciSource.{u} E)
    (T ρ t : ℝ) (x x' : X.data.M),
    X.kernelStart ≤ T - 1 → T + 1 ≤ X.time → Icc (T - 1) (T + 1) ⊆ X.domain.regular →
    0 < ρ → ρ ≤ 1 → ENNReal.ofReal ρ ≤ curvatureRadius X.data.S x T →
    riemannianEDistOf (X.data.S.base.metric T) x x' ≤ ENNReal.ofReal (ρ / 4) →
    t ∈ Icc (T - ρ ^ 2 / 8) T →
    (x', t) ∈ kernelParabolicNeighborhood X.isKernel (x, T) A₀ (Real.toNNReal (ρ ^ 2 / 8))
      (Real.toNNReal (ρ ^ 2 / 8))

/-- **(κ1b-1) from (κ1b-1b′)**, with (κ1b-1a) `centredLimitWindowLinkRmScale` and (κ1b-1c)
`caloricLaplacianInteriorBoundScale`. With `r = min ρ 1` (`ρ` from (a)), (b′) at scale `r` gives
`K` on exactly the cylinder `B(xₙ, Tₙ + s, r/4) × [Tₙ + s - r²/8, Tₙ + s]` of the interior
estimate (c) at `T = Tₙ + s`, so `|Δ Yₐ|(xₙ, Tₙ + s) ≤ C K / r²`; the mean value inequality
finishes as in `centredLimitWindowLinkTimeLipschitz_of_children`. -/
theorem centredLimitWindowLinkTimeLipschitz_of_coordSup'
    (hB : CentredLimitWindowLinkCoordSupStatement'.{u} E) :
    CentredLimitWindowLinkTimeLipschitzStatement.{u} E := by
  intro _ hP161 hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc hreach ψ hψ yS hcl
    hgr hhe Φ hΦ hΦ0 hadd hshift x q' hl a
  obtain ⟨ρ, hρ0, hρev⟩ := centredLimitWindowLinkRmScale hP161 hdim A X e y w T₀ L z p B δ D h Y
    hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid
    hzero htie hfib hsurv Lc hreach ψ hψ yS hcl hgr hhe Φ hΦ hΦ0 hadd hshift x q' hl
  set r : ℝ := min ρ 1 with hrdef
  have hr0 : 0 < r := lt_min hρ0 one_pos
  have hr1 : r ≤ 1 := min_le_right _ _
  have hrev : ∀ᶠ n in atTop, ∀ s ∈ Icc (-5 / 8 : ℝ) (-1 / 2),
      ENNReal.ofReal r ≤ curvatureRadius (X (φ ((κ ∘ κ' ∘ ψ) n))).data.S
        (Lc.chart ((κ ∘ κ' ∘ ψ) n) x) ((h.limitRow Y hent (φ ((κ ∘ κ' ∘ ψ) n))).T + s) := by
    filter_upwards [hρev] with n hn s hs
    exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (hn s hs)
  obtain ⟨K, hKev⟩ := hB hP161 hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim hRm κ hκ
    c₀ q₀ hq₀ hc₀d hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv Lc
    hreach ψ hψ yS hcl hgr hhe Φ hΦ hΦ0 hadd hshift x q' hl r hr0 hr1 hrev a
  obtain ⟨Cl, hCl⟩ := caloricLaplacianInteriorBoundScale (E := E)
  refine ⟨Cl * K / r ^ 2, ?_⟩
  filter_upwards [hrev, hKev] with n hn1 hn2 s hs s' hs'
  set m := φ ((κ ∘ κ' ∘ ψ) n) with hm
  set xn := Lc.chart ((κ ∘ κ' ∘ ψ) n) x with hxn
  have hT : (h.limitRow Y hent m).T = (z m).time + 1 / 2 := rfl
  set J := Icc (splittingStart (z m).time (δ m) 1) ((z m).time + 1) with hJ
  have hst := h.start_add m
  have hsmh := poleShifted_linearAction_smooth_heat (X m).data.S.base.metric J (y m) (B m)
    (z m).time (p m) (h.smooth m) (fun j t ht x => h.heat m j t ht x)
  let Ya : ℝ → (X m).data.M → ℝ :=
    splittingLinearAction (B m) (poleShiftedCoordinates (y m) (z m).time (p m)) a
  let f : ℝ → ℝ := fun σ => Ya ((h.limitRow Y hent m).T + σ) xn
  have hmaps : MapsTo (fun σ : ℝ => (h.limitRow Y hent m).T + σ) (Icc (-5 / 8 : ℝ) (-1 / 2)) J :=
    fun σ hσ => ⟨by rw [hT]; linarith [hσ.1], by rw [hT]; linarith [hσ.2]⟩
  have hderiv : ∀ σ ∈ Icc (-5 / 8 : ℝ) (-1 / 2), HasDerivWithinAt f
      (sliceLaplacian (X m).data.S.base.metric ((h.limitRow Y hent m).T + σ)
        (Ya ((h.limitRow Y hent m).T + σ)) xn) (Icc (-5 / 8 : ℝ) (-1 / 2)) σ := by
    intro σ hσ
    have h1 := hsmh.2 a _ (hmaps hσ) xn
    have h2 : HasDerivWithinAt (fun σ : ℝ => (h.limitRow Y hent m).T + σ) 1
        (Icc (-5 / 8 : ℝ) (-1 / 2)) σ := ((hasDerivAt_id σ).const_add _).hasDerivWithinAt
    have h3 := h1.comp σ h2 hmaps
    rw [mul_one] at h3
    exact h3
  have hbound : ∀ σ ∈ Icc (-5 / 8 : ℝ) (-1 / 2),
      ‖sliceLaplacian (X m).data.S.base.metric ((h.limitRow Y hent m).T + σ)
        (Ya ((h.limitRow Y hent m).T + σ)) xn‖ ≤ Cl * K / r ^ 2 := by
    intro σ hσ
    rw [Real.norm_eq_abs]
    have hreg : Icc ((h.limitRow Y hent m).T + σ - 1) ((h.limitRow Y hent m).T + σ + 1) ⊆
        (X m).domain.regular := fun t ht =>
      h.regular m ⟨by rw [hT] at ht; linarith [ht.1, hσ.1], by rw [hT] at ht; linarith [ht.2, hσ.2]⟩
    exact hCl (X m).data.M (X m).domain (X m).data.S (X m).data.isSolution
      ((h.limitRow Y hent m).T + σ) (splittingStart (z m).time (δ m) 1) ((z m).time + 1) K r xn
      Ya hr0 hr1 hreg (hn1 σ hσ) (by rw [hT]; linarith [hσ.1]) (by rw [hT]; linarith [hσ.2])
      (hsmh.1 a) (hsmh.2 a) (fun t ht x' hx' => hn2 σ hσ t ht x' hx')
  have hmv := (convex_Icc (-5 / 8 : ℝ) (-1 / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound hs' hs
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  exact hmv

end RicciFlow.Bamler.Structure
