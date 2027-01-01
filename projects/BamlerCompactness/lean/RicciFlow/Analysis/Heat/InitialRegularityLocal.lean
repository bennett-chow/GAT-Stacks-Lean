/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.InitialRegularity
import RicciFlow.Analysis.Heat.InitialRegularityLocalCoordinate
import RicciFlow.Geometry.Operator.ParabolicChart
import RicciFlow.Geometry.Operator.ParabolicChartSmoothness
import RicciFlow.Geometry.Metric.Family.ForwardChartJetBounds

/-!
# Local regularity of the heat equation up to the initial time

This file proves `RicciFlow.Analysis.Heat.HeatInitialRegularity g t₀ b` for every family of
metrics `g` on a Hausdorff manifold that is smooth up to the ends of `[t₀, b]`
(`MetricFamilyLocallySmoothOn g t₀ b`), `t₀ < b`. This is the content of the named analytic
statement `LocalInitialRegularity`, which quantifies over Hausdorff manifolds only (it carries
`[T2Space M]` since IC-31); `localInitialRegularity` (module `InitialRegularityDischarge`) proves
it from the theorem here.

## Proof

In the Euclidean chart representation at `z`, the heat equation `∂_t W = Δ_{g_t} W` becomes the
coordinate equation `∂_t w = Σ g^{ij} ∂_i ∂_j w + drift · ∇w` with the inverse-metric and
Christoffel coefficients of `g` (`cylinderOperator_euclideanChart_eq_intrinsic`). The
coefficients are smooth up to the time faces, uniformly elliptic, bounded with all spatial
derivatives and Lipschitz in time on compact chart slabs (`forward_chart_coefficients_contDiffOn`,
`forward_chart_uniform_ellipticity`, `forward_coefficient_jet_bound`). The coordinate theorem
`coordinate_initial_regularity` then gives (C1) and (C2) in the Euclidean coordinates, which
transfer to the extended chart by the linear equivalence `toEuclidean`.

The Hausdorff hypothesis is used only by the chart formula for the Laplacian
(`cylinderOperator_euclideanChart_eq_intrinsic`).

## Main results

- `heatInitialRegularity_of_metricFamilyLocallySmoothOn`: `HeatInitialRegularity g t₀ b`.
- `RicciFlow.Geometry.IsRicciFlowOn.heatInitialRegularity`: the same for a smooth Ricci flow on
  `J` and `t₀ < b` in `J`; this is `heatInitialRegularity_of_isRicciFlowOn` without its
  hypothesis `LocalInitialRegularity`.
-/

open Set Filter Metric Topology Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Schauder
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic (IsHeatOn)
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Analysis.Parabolic.LocalCylinder RicciFlow.Geometry.Metric.Family
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Heat.InitialRegularityLocal
open scoped Manifold ContDiff

noncomputable section

namespace RicciFlow.Analysis.Heat

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- **Local regularity up to the initial time.** On a Hausdorff manifold, every family of metrics
that is smooth up to the ends of `[t₀, b]` satisfies `HeatInitialRegularity g t₀ b`. -/
theorem heatInitialRegularity_of_metricFamilyLocallySmoothOn [T2Space M]
    {g : ℝ → SmoothRiemannianMetric (𝓡 n) M} {t₀ b : ℝ} (htb : t₀ < b)
    (hg : MetricFamilyLocallySmoothOn g t₀ b) : HeatInitialRegularity g t₀ b := by
  intro W hheat hcont hsmooth z
  set N := Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) with hNdef
  set T := toEuclidean (E := EuclideanSpace ℝ (Fin n)) with hTdef
  set e := extChartAt (𝓡 n) z with hedef
  set U := T.symm ⁻¹' e.target with hUdef
  have hU : IsOpen U := (isOpen_extChartAt_target z).preimage T.symm.continuous
  set y₀ := T (e z) with hy₀def
  have hy₀ : y₀ ∈ U := by
    simp only [hUdef, mem_preimage, hy₀def, ContinuousLinearEquiv.symm_apply_apply, hedef]
    exact mem_extChartAt_target z
  obtain ⟨R₀, hR₀, hR₀U⟩ := Metric.isOpen_iff.mp hU y₀ hy₀
  set R := R₀ / 2 with hRdef
  have hR : 0 < R := half_pos hR₀
  have hRU : closedBall y₀ R ⊆ U :=
    (closedBall_subset_ball (half_lt_self hR₀)).trans hR₀U
  set t₁ := (t₀ + b) / 2 with ht₁def
  have ht₀₁ : t₀ < t₁ := by rw [ht₁def]; linarith
  have ht₁b : t₁ < b := by rw [ht₁def]; linarith
  have hgJ : LocallySmoothOn g (Icc t₀ b) := hg
  have hg₁ : LocallySmoothOn g (Icc t₀ t₁) := hgJ.mono (Icc_subset_Icc le_rfl ht₁b.le)
  -- the coordinate coefficients
  set A : ℝ → EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ := fun t y =>
    Matrix.of (fun i j => parabolicChartPrincipalCoefficient g z i j (parabolicPoint t y))
    with hAdef
  set drift : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun t y =>
    ∑ i, parabolicChartDriftCoefficient g z i (parabolicPoint t y) •
      EuclideanSpace.basisFun (Fin N) ℝ i with hdriftdef
  set w := parabolicEuclideanChartRepresentation (𝓡 n) z W with hwdef
  obtain ⟨hcA, hcd⟩ := forward_chart_coefficients_contDiffOn g ht₀₁ hg₁ z
  have hmapy : ∀ t : ℝ, ContDiffOn ℝ ∞ (fun y : EuclideanSpace ℝ (Fin N) => (t, y)) U :=
    fun t => contDiffOn_const.prodMk contDiffOn_id
  have hmapt : ∀ y : EuclideanSpace ℝ (Fin N),
      ContDiffOn ℝ ∞ (fun s : ℝ => (s, y)) (Icc t₀ t₁) :=
    fun y => contDiffOn_id.prodMk contDiffOn_const
  have hAsm : ∀ t ∈ Icc t₀ t₁, ∀ i j, ContDiffOn ℝ ∞ (fun y => A t y i j) U := by
    intro t ht i j
    have h := (hcA i j).comp (hmapy t) (fun y hy => ⟨ht, hy⟩)
    exact h
  have hdsm : ∀ t ∈ Icc t₀ t₁, ContDiffOn ℝ ∞ (drift t) U := by
    intro t ht
    have h := hcd.comp (hmapy t) (fun y hy => ⟨ht, hy⟩)
    exact h
  obtain ⟨hsymm, ell, hell, hellip⟩ :=
    forward_chart_uniform_ellipticity g ht₀₁ hg₁ z (isCompact_closedBall y₀ R) hRU
  obtain ⟨C, hC⟩ := forward_coefficient_jet_bound g ht₀₁ hg₁ z (isCompact_closedBall y₀ R) hRU 1 20
  have hAK : ∀ t ∈ Icc t₀ t₁, ∀ y ∈ closedBall y₀ R, ∀ j ≤ 20, ∀ i l,
      ‖iteratedFDeriv ℝ j (fun y => A t y i l) y‖ ≤ C := by
    intro t ht y hy j hj i l
    simpa only [iteratedDerivWithin_zero] using (hC t ht y hy 0 (by norm_num) j hj).1 i l
  have hdK : ∀ t ∈ Icc t₀ t₁, ∀ y ∈ closedBall y₀ R, ∀ j ≤ 20,
      ‖iteratedFDeriv ℝ j (drift t) y‖ ≤ C := by
    intro t ht y hy j hj
    simpa only [iteratedDerivWithin_zero] using (hC t ht y hy 0 (by norm_num) j hj).2
  have htimeA : ∀ y ∈ U, ∀ i j, DifferentiableOn ℝ (fun s => A s y i j) (Icc t₀ t₁) := by
    intro y hy i j
    have h := (hcA i j).comp (hmapt y) (fun s hs => ⟨hs, hy⟩)
    exact h.differentiableOn (by simp)
  have htimed : ∀ y ∈ U, DifferentiableOn ℝ (fun s => drift s y) (Icc t₀ t₁) := by
    intro y hy
    have h := hcd.comp (hmapt y) (fun s hs => ⟨hs, hy⟩)
    exact h.differentiableOn (by simp)
  have hAL : ∀ t ∈ Icc t₀ t₁, ∀ y ∈ closedBall y₀ R, ∀ i j,
      |A t y i j - A t₀ y i j| ≤ C * (t - t₀) := by
    intro t ht y hy i j
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun s => A s y i j)
      (f' := fun s => derivWithin (fun s => A s y i j) (Icc t₀ t₁) s) (C := C)
      (fun s hs => ((htimeA y (hRU hy) i j) s hs).hasDerivWithinAt)
      (fun s hs => by
        have hb := (hC s (Ico_subset_Icc_self hs) y hy 1 le_rfl 0 (by norm_num)).1 i j
        simpa only [norm_iteratedFDeriv_zero, iteratedDerivWithin_one] using hb) t ht
    simpa only [Real.norm_eq_abs] using h
  have hdL : ∀ t ∈ Icc t₀ t₁, ∀ y ∈ closedBall y₀ R,
      ‖drift t y - drift t₀ y‖ ≤ C * (t - t₀) := by
    intro t ht y hy
    exact norm_image_sub_le_of_norm_deriv_le_segment' (f := fun s => drift s y)
      (f' := fun s => derivWithin (fun s => drift s y) (Icc t₀ t₁) s) (C := C)
      (fun s hs => ((htimed y (hRU hy)) s hs).hasDerivWithinAt)
      (fun s hs => by
        have hb := (hC s (Ico_subset_Icc_self hs) y hy 1 le_rfl 0 (by norm_num)).2
        simpa only [norm_iteratedFDeriv_zero, iteratedDerivWithin_one] using hb) t ht
  -- the coordinate representation of the solution
  have hchart : ∀ y ∈ U, T.symm y ∈ e.target := fun y hy => hy
  have hwc : ContinuousOn (Function.uncurry w) (Icc t₀ t₁ ×ˢ closedBall y₀ R) := by
    have hmap : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) =>
        (p.1, e.symm (T.symm p.2))) (Icc t₀ t₁ ×ˢ closedBall y₀ R) :=
      continuousOn_fst.prodMk ((continuousOn_extChartAt_symm z).comp
        (T.symm.continuous.comp continuous_snd).continuousOn
        (fun p hp => hchart p.2 (hRU hp.2)))
    exact hcont.comp hmap (fun p hp => ⟨⟨hp.1.1, hp.1.2.trans_lt ht₁b⟩, mem_univ _⟩)
  have hWs : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry W)
      (Ioo t₀ b ×ˢ univ) := by
    intro p hp
    have hH := hheat ((t₀ + p.1) / 2) ((p.1 + b) / 2) (by linarith [hp.1.1, hp.1.2])
      (by linarith [hp.1.1]) (by linarith [hp.1.2])
    have hmem : Ioo ((t₀ + p.1) / 2) ((p.1 + b) / 2) ×ˢ (univ : Set M) ∈ 𝓝 p :=
      (isOpen_Ioo.prod isOpen_univ).mem_nhds
        ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, mem_univ _⟩
    exact (hH.jointSmooth.contMDiffAt hmem).contMDiffWithinAt
  have hws : ContDiffOn ℝ ∞ (Function.uncurry w) (Ioo t₀ t₁ ×ˢ U) :=
    (contDiffOn_parabolicEuclideanChartRepresentation W (Ioo t₀ b) z hWs).mono
      (prod_mono (Ioo_subset_Ioo_right ht₁b.le) Subset.rfl)
  have hw0 : ContDiffOn ℝ ∞ (w t₀) U := by
    have hW0 : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
        (Function.uncurry (fun (_ : ℝ) (x : M) => W t₀ x)) (univ ×ˢ univ) :=
      (hsmooth.comp contMDiff_snd).contMDiffOn
    have h := (contDiffOn_parabolicEuclideanChartRepresentation
      (fun (_ : ℝ) (x : M) => W t₀ x) univ z hW0).comp (hmapy t₀)
      (fun y hy => ⟨mem_univ _, hy⟩)
    exact h
  have hPDE : ∀ t ∈ Ioo t₀ t₁, ∀ y ∈ U,
      HasDerivAt (fun s => w s y) (coordinateGenerator (A t) (drift t) (w t) y) t := by
    intro t ht y hy
    have hH := hheat ((t₀ + t) / 2) ((t + b) / 2) (by linarith [ht.1, ht.2])
      (by linarith [ht.1]) (by linarith [ht.2, ht₁b])
    have htr : t ∈ Ioo ((t₀ + t) / 2) ((t + b) / 2) :=
      ⟨by linarith [ht.1], by linarith [ht.2, ht₁b]⟩
    have hslice : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (W t) := hH.sliceSmooth t (Ioo_subset_Icc_self htr)
    have heq := hH.equation t htr (euclideanChartPoint (I := 𝓡 n) z (parabolicPoint t y))
    have hbridge := cylinderOperator_euclideanChart_eq_intrinsic t₀ t₁ g z W
      (parabolicPoint t y) (by simpa only [parabolicPoint_time] using hslice)
      (by simpa only [parabolicPoint_space] using hchart y hy)
    simp only [parabolicPoint_time, parabolicPoint_space] at hbridge
    unfold cylinderOperator at hbridge
    have hval : coordinateGenerator (A t) (drift t) (w t) y =
        laplacianAt (leviCivitaFamily g) t (W t)
            (euclideanChartPoint (I := 𝓡 n) z (parabolicPoint t y)) +
          (fun _ _ => (0 : ℝ)) t (euclideanChartPoint (I := 𝓡 n) z (parabolicPoint t y)) *
            W t (euclideanChartPoint (I := 𝓡 n) z (parabolicPoint t y)) := by
      simp only [zero_mul, add_zero]
      change _ = laplacian (LeviCivita (g t)) (g t) (W t)
        (euclideanChartPoint (I := 𝓡 n) z (parabolicPoint t y))
      unfold coordinateGenerator
      have hd : (fun s => w s y) = fun s =>
          W s (euclideanChartPoint (I := 𝓡 n) z (parabolicPoint t y)) := rfl
      rw [hd] at hbridge
      linarith
    rw [hval]
    exact heq
  -- the coordinate theorem
  obtain ⟨δ, hδ, ε, hε, L, D, hεR, hδt, hDc, hD, hL⟩ := coordinate_initial_regularity ht₀₁ hR
    hell C.coe_nonneg C.coe_nonneg hU hRU A drift hAsm hdsm (fun t ht y hy => hsymm t ht y hy)
    (fun t ht y hy ξ => hellip t ht y hy ξ) hAK hdK hAL hdL w hwc hws hw0 hPDE
  -- transfer to the extended chart
  set Tl : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin N)) with hTldef
  set c := ‖Tl‖ + 1 with hcdef
  have hc : 0 < c := by positivity
  set ε' := ε / c with hε'def
  have hε' : 0 < ε' := div_pos hε hc
  have hTball : ∀ y ∈ ball (e z) ε', T y ∈ ball y₀ ε := by
    intro y hy
    rw [mem_ball, dist_eq_norm, hy₀def, ← map_sub]
    rw [mem_ball, dist_eq_norm] at hy
    calc ‖T (y - e z)‖ = ‖Tl (y - e z)‖ := rfl
      _ ≤ ‖Tl‖ * ‖y - e z‖ := Tl.le_opNorm _
      _ ≤ ‖Tl‖ * ε' := mul_le_mul_of_nonneg_left hy.le (norm_nonneg _)
      _ < c * ε' := mul_lt_mul_of_pos_right (by rw [hcdef]; linarith) hε'
      _ = ε := by rw [hε'def]; field_simp
  have hTU : ∀ y ∈ ball (e z) ε', T y ∈ U := fun y hy =>
    hRU (ball_subset_closedBall.trans (closedBall_subset_closedBall hεR) (hTball y hy))
  have hWw : ∀ s y, W s (e.symm y) = w s (T y) := fun s y => by
    change W s (e.symm y) = W s (e.symm (T.symm (T y)))
    rw [T.symm_apply_apply]
  refine ⟨δ, hδ, ε', hε', |L| * ‖Tl‖, fun s y => (D s (T y)).comp Tl, ?_, ?_, ?_, ?_⟩
  · intro y hy
    have h := hTU y hy
    simpa only [hUdef, mem_preimage, ContinuousLinearEquiv.symm_apply_apply] using h
  · have hmap : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) => (q.1, T q.2))
        (Ico t₀ (t₀ + δ) ×ˢ ball (e z) ε') :=
      (continuous_fst.prodMk (T.continuous.comp continuous_snd)).continuousOn
    exact (hDc.comp hmap (fun q hq => ⟨hq.1, hTball q.2 hq.2⟩)).clm_comp continuousOn_const
  · intro s hs y hy
    have hcomp : (fun y' => W s (e.symm y')) = w s ∘ T := funext fun y' => hWw s y'
    rw [hcomp]
    exact (hD s hs (T y) (hTball y hy)).comp y Tl.hasFDerivAt
  · intro s hs y hy y' hy'
    have hfun : ∀ x, (fun r => W r (e.symm x)) = fun r => w r (T x) :=
      fun x => funext fun r => hWw r x
    rw [hfun y, hfun y']
    refine (hL s hs (T y) (hTball y hy) (T y') (hTball y' hy')).trans ?_
    calc L * ‖T y - T y'‖ ≤ |L| * ‖T y - T y'‖ :=
          mul_le_mul_of_nonneg_right (le_abs_self L) (norm_nonneg _)
      _ = |L| * ‖Tl (y - y')‖ := by rw [map_sub]; rfl
      _ ≤ |L| * (‖Tl‖ * ‖y - y'‖) :=
          mul_le_mul_of_nonneg_left (Tl.le_opNorm _) (abs_nonneg L)
      _ = |L| * ‖Tl‖ * ‖y - y'‖ := by ring

/-- **Smooth Ricci flows have local regularity up to the initial time, unconditionally.** For a
smooth Ricci flow on `J` on a Hausdorff manifold, `HeatInitialRegularity g t₀ b` holds for all
`t₀ < b` in `J`. This is `heatInitialRegularity_of_isRicciFlowOn` without its hypothesis
`LocalInitialRegularity`. -/
theorem _root_.RicciFlow.Geometry.IsRicciFlowOn.heatInitialRegularity [T2Space M]
    {g : ℝ → SmoothRiemannianMetric (𝓡 n) M} {J : Set ℝ}
    (hg : RicciFlow.Geometry.IsRicciFlowOn g J) {t₀ b : ℝ} (ht₀ : t₀ ∈ J) (hb : b ∈ J)
    (htb : t₀ < b) : HeatInitialRegularity g t₀ b :=
  heatInitialRegularity_of_metricFamilyLocallySmoothOn htb (hg.locallySmooth t₀ ht₀ b hb htb.le)

end RicciFlow.Analysis.Heat
