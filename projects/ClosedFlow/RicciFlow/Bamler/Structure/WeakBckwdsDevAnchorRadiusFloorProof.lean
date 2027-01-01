/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevAnchorDensityFloor

/-! # Child (R) of the anchor density floor: the radius floor at `Tᵢ + s₀`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`, lines
7293–7296.

`weakBckwdsDevAnchorRadiusFloor` proves the frozen `WeakBckwdsDevAnchorRadiusFloorStatement`
(`WeakBckwdsDevAnchorDensityFloor.lean`) with `η = 1/(n² + 1)`.

Route: `|Rm| ≤ η` on `B_{Tᵢ}(x, 10) × [Tᵢ - 100, Tᵢ]`, so on the closed ball
`B̄_{Tᵢ}(x, 9)` the metrics satisfy `g_{Tᵢ} ≤ L² g_{Tᵢ+s₀}` with
`L = exp(n² η |s₀|) ≤ e < 9` (`metric_inner_exp_bounds_of_curvature_bound`). The ball capture
`closedBall_subset_image_of_metric_lower` (identity map) gives
`B̄_{Tᵢ+s₀}(x, 1) ⊆ B̄_{Tᵢ}(x, 9)`, and every time within `1` of `Tᵢ + s₀` in the carrier
lies in `[Tᵢ - 2, Tᵢ]`, where `|Rm| ≤ η ≤ 1`. So `1` is an admissible curvature radius at
`(x, Tᵢ + s₀)`. This is the argument of the private `time_transfer`
(`CurvatureRadiusTime.lean`), with the curvature bound of the hypothesis in place of the
radius at `Tᵢ`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Ball capture through the identity map: a lower metric bound `g ≤ L² h` on a compact
`g`-ball of radius `R` puts the `h`-ball of radius `r < R/L` inside it. -/
theorem weakBckwdsDevAnchorRadiusFloor_ballCapture {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    (g h : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M) {R L r : ℝ}
    (hR : 0 < R) (hL : 0 < L) (hr : r < R / L)
    (hcompact : IsCompact (riemannianClosedBallOf g x R))
    (hmetric : ∀ y ∈ riemannianClosedBallOf g x R, ∀ v : TangentSpace 𝓘(ℝ, E) y,
      g.inner y v v ≤ L ^ 2 * h.inner y v v) :
    riemannianClosedBallOf h x r ⊆ riemannianClosedBallOf g x R := by
  let Φ := (Diffeomorph.refl 𝓘(ℝ, E) M ∞).toPartialDiffeomorph
  have hh := PDE.RicciFlow.Perelman.CanonicalNeighborhood.closedBall_subset_image_of_metric_lower
    g h Φ x hR hL hr hcompact (subset_univ _) (by
      intro y hy v
      change g.inner y v v ≤ L ^ 2 *
        h.inner y ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (id : M → M) y) v)
          ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (id : M → M) y) v)
      simpa only [mfderiv_id, ContinuousLinearMap.id_apply] using hmetric y hy v)
  change riemannianClosedBallOf h x r ⊆ id '' riemannianClosedBallOf g x R at hh
  simpa only [image_id] using hh

/-- **Child (R) of the anchor density floor, proved** with `η = 1/(n² + 1)`. -/
theorem weakBckwdsDevAnchorRadiusFloor : WeakBckwdsDevAnchorRadiusFloorStatement.{u} E := by
  intro n hdim _
  subst hdim
  set N : ℝ := (Module.finrank ℝ E : ℝ) ^ 2 with hN
  have hN0 : 0 ≤ N := by positivity
  refine ⟨1 / (N + 1), by positivity, ?_⟩
  intro Y X D ε y U ψ h hD i x hc s₀ hs₀
  set η : ℝ := 1 / (N + 1) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := by
    rw [hη, div_le_one (by positivity)]
    linarith
  have hNη : N * η ≤ 1 := by
    rw [hη, mul_one_div, div_le_one (by positivity)]
    linarith
  set Zr := h.limitRow hD i with hZr
  have hks := h.kernel_start i
  have hDi := hD i
  have hT : Zr.T ∈ Zr.D.carrier :=
    show (X i).time ∈ Icc (X i).kernelStart (X i).time from ⟨by linarith, le_rfl⟩
  have hs : Zr.T + s₀ ∈ Zr.D.carrier :=
    show (X i).time + s₀ ∈ Icc (X i).kernelStart (X i).time from
      ⟨by linarith [hs₀.1], by linarith [hs₀.2]⟩
  have hcar : Icc (Zr.T + s₀) Zr.T ⊆ Zr.D.carrier := Zr.interval.out hs hT
  have hregular : Ioo (Zr.T + s₀) Zr.T ⊆ Zr.D.regular :=
    ((isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hcar)).trans Zr.regular
  have habs : |Zr.T - (Zr.T + s₀)| = -s₀ := by
    rw [show Zr.T - (Zr.T + s₀) = -s₀ by ring, abs_of_pos (by linarith [hs₀.2])]
  set L : ℝ := Real.exp (N * η * (-s₀)) with hL
  have hL0 : 0 < L := Real.exp_pos _
  have hL9 : L < 9 := by
    have hle : N * η * (-s₀) ≤ 1 := by
      have h1 : -s₀ ≤ 1 := by linarith [hs₀.1]
      have h2 : N * η * (-s₀) ≤ N * η * 1 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith
    calc L ≤ Real.exp 1 := Real.exp_le_exp.2 hle
      _ < 9 := by linarith [Real.exp_one_lt_d9]
  -- the metric comparison on `B̄_{T}(x, 9)`
  have hdist9 : ∀ z ∈ riemannianClosedBallOf (Zr.S.base.metric Zr.T) x 9,
      weakBckwdsDevDist (X i) (X i).time x z < 10 := by
    intro z hz
    have hz' : riemannianEDistOf (Zr.S.base.metric Zr.T) x z ≤ ENNReal.ofReal 9 := hz
    have := ENNReal.toReal_le_of_le_ofReal (by norm_num) hz'
    change (riemannianEDistOf (Zr.S.base.metric Zr.T) x z).toReal < 10
    linarith
  have hmetric : ∀ z ∈ riemannianClosedBallOf (Zr.S.base.metric Zr.T) x 9,
      ∀ v : TangentSpace 𝓘(ℝ, E) z,
        (Zr.S.base.metric Zr.T).inner z v v ≤
          L ^ 2 * (Zr.S.base.metric (Zr.T + s₀)).inner z v v := by
    intro z hz v
    have hb : ∀ r ∈ Icc (Zr.T + s₀) Zr.T,
        normSq0S (Zr.S.base.metric r) z 4 (Zr.S.base.rm04 r z) ≤ η ^ 2 := by
      intro r hr
      have hq := hc r ⟨by linarith [hr.1, hs₀.1], hr.2⟩ z (hdist9 z hz)
      have hsq := Real.sq_sqrt (normSq0S_nonneg (Zr.S.base.metric r) z 4 (Zr.S.base.rm04 r z))
      have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) hq 2
      change Real.sqrt (normSq0S (Zr.S.base.metric r) z 4 (Zr.S.base.rm04 r z)) ^ 2 ≤ η ^ 2
        at hpow
      linarith
    have hm := (metric_inner_exp_bounds_of_curvature_bound Zr.S Zr.isSolutionOn hcar hregular z
      hb ⟨by linarith [hs₀.2], le_rfl⟩ ⟨le_rfl, by linarith [hs₀.2]⟩ v).2
    rw [Real.sqrt_sq hη0.le, habs] at hm
    have he : Real.exp (2 * (Module.finrank ℝ E : ℝ) ^ 2 * η * -s₀) = L ^ 2 := by
      rw [hL, ← Real.exp_nat_mul]
      congr 1
      rw [hN]
      push_cast
      ring
    rwa [he] at hm
  have hballs := weakBckwdsDevAnchorRadiusFloor_ballCapture (Zr.S.base.metric Zr.T)
    (Zr.S.base.metric (Zr.T + s₀)) x (r := 1) (by norm_num : (0 : ℝ) < 9) hL0
    ((lt_div_iff₀ hL0).mpr (by linarith))
    (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf
      (Zr.S.base.metric Zr.T) x 9).isCompact hmetric
  -- `1` is an admissible curvature radius at `(x, T + s₀)`
  have hrad : IsCurvatureRadius Zr.S x (Zr.T + s₀) 1 := by
    refine ⟨one_pos, fun s hsD hst z hz => ?_⟩
    have hsD' : s ∈ Icc (X i).kernelStart (X i).time := hsD
    have hst' := (abs_le.1 hst).1
    have hzT := hballs (show z ∈ riemannianClosedBallOf (Zr.S.base.metric (Zr.T + s₀)) x 1
      from hz.le)
    have hq := hc s ⟨by
      have : (X i).time + s₀ - 1 ≤ s := by
        change (Zr.T + s₀) - 1 ≤ s
        norm_num at hst'
        linarith
      linarith [hs₀.1], hsD'.2⟩ z (hdist9 z hzT)
    refine hq.trans (hη1.trans ?_)
    norm_num
  exact hrad.le_radius

end RicciFlow.Bamler.Structure
