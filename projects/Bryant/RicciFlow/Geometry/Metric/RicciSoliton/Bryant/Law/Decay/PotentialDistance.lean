/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.EndForcing
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.SmoothReduction
import DifferentialGeometry.Geometry.Metric.SmoothLipschitz
import DifferentialGeometry.Geometry.Metric.CurveSpeed
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.MetricCompleteness

/-! # Potential and intrinsic distance on the complete smooth spherical end

Law, Lemma 2.2, attributes the distance asymptotic to Chow–Deng–Ma, §2, and
Bamler–Chow–Deng–Ma–Zhang, Lemma 3.14. Here the given normal chart converts
the potential weights used in the linear estimates to intrinsic distance weights.
The upper bound integrates radial speed outside a compact level.
The lower bound uses Hamilton's identity globally.
-/

noncomputable section
open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold InnerProductSpace ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness

namespace BryantBlueprint
local notation "E₄" => Euc 4
local notation "I₄" => 𝓘(ℝ, E₄)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

/-- Hamilton's identity makes the normalized potential globally one-Lipschitz
for the intrinsic Riemannian extended distance. -/
theorem PositiveSolitonChart.potential_edist_le (hs : PositiveSolitonChart g f) (o y : M) :
    edist (f o) (f y) ≤ riemannianEDistOf g o y := by
  have h := edist_map_le_of_metric_mfderiv_bound g (C := 1) zero_lt_one
    (f.contMDiff.of_le (by simp)) (fun x v => ?_) o y
  · simpa using h
  change |mvfderiv I₄ f x v| ≤ 1 * √(g.inner x v v)
  have hpair : mvfderiv I₄ f x v = g.inner x (gradFun g f x) v := (inner_gradFun g f x v).symm
  rw [hpair]
  apply (g.abs_metric_inner_le_sqrt_metric_quadratic x _ _).trans
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply Real.sqrt_le_iff.mpr ⟨zero_le_one, ?_⟩
  nlinarith only [hs.hamilton x, hs.scalar_pos x]

namespace NormalEndChart
local notation "L∞" => comap (norm : E₄ → ℝ) atTop

omit [T3Space M] in
private theorem intrinsic_ray_bound (C : NormalEndChart g f) {t r a : ℝ}
    (ht : C.start < t) (hr : t ≤ r) (θ : E₄) (hθ : ‖θ‖ = 1)
    (ha : ∀ x : E₄, t ≤ ‖x‖ → √(C.radialGram x) ≤ a) :
    riemannianEDistOf g (C.chart (t • θ)) (C.chart (r • θ)) ≤
      ENNReal.ofReal a * ENNReal.ofReal (r - t) := by
  let γ := fun s : ℝ => C.chart (s • θ)
  let ray := fun s : ℝ => s • θ
  have hray : ContDiff ℝ ∞ ray := contDiff_id.smul contDiff_const
  have hsrc : MapsTo ray (Icc t r) C.chart.source :=
    fun s hs => C.ray_mem (ht.trans_le hs.1) hθ
  apply riemannianEDistOf_le_of_curve_speed_bound g (γ := γ) hr
    ((C.chart.contMDiffOn.comp hray.contMDiff.contMDiffOn hsrc).of_le (by simp))
  intro s hs
  have hs' := hsrc (Ioo_subset_Icc_self hs)
  have hs₀ := C.start_pos.trans (ht.trans hs.1)
  have hn : ‖s • θ‖ = s := by simp [norm_smul, hθ, abs_of_pos hs₀]
  have hdir : radialDirection (s • θ) = θ := by
    rw [radialDirection, hn, smul_smul, inv_mul_cancel₀ hs₀.ne', one_smul]
  have hh : HasDerivAt ray θ s := by simpa [ray] using (hasDerivAt_id s).smul_const θ
  have hv : mfderiv 𝓘(ℝ, ℝ) I₄ γ s 1 = mfderiv I₄ I₄ C.chart (ray s) θ := by
    have h := mfderiv_comp_apply s (C.chart.mdifferentiableAt (by simp) hs')
      (hray.contMDiff.mdifferentiable (by simp) s) (1:ℝ)
    rw [mfderiv_eq_fderiv, hh.hasFDerivAt.fderiv] at h
    change mfderiv 𝓘(ℝ, ℝ) I₄ γ s 1 = mfderiv I₄ I₄ C.chart (ray s) ((1 : ℝ) • θ) at h
    simpa only [one_smul] using h
  rw [hv]
  have h := ha (s • θ) (by rw [hn]; exact hs.1.le)
  unfold radialGram at h
  rw [hdir] at h
  exact h

/-- From any fixed basepoint, intrinsic distance divided by the normalized potential
tends uniformly to one on high potential levels. -/
theorem intrinsic_distance_div_potential_tendsto_one [SigmaCompactSpace M]
    (C : NormalEndChart g f) (hs : NormalizedSmoothSoliton g f)
    (he : IntrinsicSphericalEndEstimates C) (o : M) :
    Tendsto (fun y => (riemannianEDistOf g o y).toReal / f y) (comap (f : M → ℝ) atTop)
      (𝓝 1) := by
  let _ : ConnectedSpace M := hs.1
  let d := fun y => (riemannianEDistOf g o y).toReal
  let L := comap (f : M → ℝ) atTop
  have ht : Tendsto (f : M → ℝ) L atTop := tendsto_comap
  have hfin (x y : M) := riemannianEDistOf_ne_top_of_preconnected g x y
  have hc : Continuous d := continuous_iff_continuousAt.mpr fun y =>
    (ENNReal.continuousAt_toReal (hfin o y)).comp (continuous_riemannianEDist g o).continuousAt
  have hlow (y : M) : f y - f o ≤ d y := by
    have hi := ENNReal.toReal_mono (hfin o y) (hs.toChart.potential_edist_le o y)
    rw [edist_comm, edist_dist, ENNReal.toReal_ofReal dist_nonneg, Real.dist_eq] at hi
    exact (le_abs_self _).trans hi
  have hrad : Tendsto (fun x => √(C.radialGram x)) L∞ (𝓝 1) := by
    have hR := C.scalar_zero_of_leading he.scalar_leading
    have hq := (tendsto_const_nhds (x := (1:ℝ))).sub hR
    rw [sub_zero] at hq
    have h := (hq.inv₀ one_ne_zero).sqrt
    rw [inv_one,Real.sqrt_one] at h
    apply h.congr'
    filter_upwards [C.eventually_source] with x hx
    exact congrArg Real.sqrt (C.radialGram_eq hx).symm
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    have h := ht.eventually_gt_atTop (f o / (1 - a))
    filter_upwards [h, ht.eventually_gt_atTop 0] with y hy hp
    apply (lt_div_iff₀ hp).mpr
    nlinarith only [hlow y, (div_lt_iff₀ (sub_pos.mpr ha)).mp hy]
  · intro b hb
    obtain ⟨c, hc₁, hcb⟩ := exists_between hb
    obtain ⟨S, hS⟩ := eventually_on_exterior (hrad.eventually (gt_mem_nhds hc₁))
    let t := max C.start S + 1
    have hts : C.start < t := by dsimp [t]; linarith only [le_max_left C.start S]
    have htS : S < t := by dsimp [t]; linarith only [le_max_right C.start S]
    have hspeed (z : E₄) (hz : t ≤ ‖z‖) : √(C.radialGram z) ≤ c := (hS z (htS.trans_le hz)).le
    have hK := hs.2.2.2.2.1.isCompact_preimage (isCompact_singleton (x := t))
    obtain ⟨A, hA⟩ := hK.bddAbove_image hc.continuousOn
    have hupper : ∃ T : ℝ, ∀ y, T ≤ f y → d y ≤ A + c * f y := by
      apply C.high_potential_of_eventually_chart
      filter_upwards [tendsto_comap.eventually_ge_atTop t] with x hx
      let θ := radialDirection x
      have hp := C.start_pos.trans (hts.trans_le hx)
      have hθ : ‖θ‖ = 1 := norm_radialDirection hp
      let w := C.chart (t • θ)
      have hw : f w = t := C.potential_ray hts hθ
      have hA' : d w ≤ A := hA (mem_image_of_mem _ (by exact hw : w ∈ f ⁻¹' {t}))
      have hi := intrinsic_ray_bound C hts hx θ hθ hspeed
      rw [show ‖x‖ • θ = x from norm_smul_radialDirection hp] at hi
      have hd := ENNReal.toReal_mono (by finiteness) hi
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith only [hc₁] : 0 ≤ c),
        ENNReal.toReal_ofReal (sub_nonneg.mpr hx)] at hd
      have tri := riemannianEDistOf_toReal_triangle g o w (C.chart x) (hfin _ _) (hfin _ _)
      rw [C.potential_eq x ((C.source_iff x).mpr (hts.trans_le hx))]
      change d (C.chart x) ≤ d w + (riemannianEDistOf g w (C.chart x)).toReal at tri
      nlinarith only [tri, hA', hd, mul_nonneg (by linarith only [hc₁] : 0 ≤ c)
        (C.start_pos.trans hts).le]
    obtain ⟨T, hT⟩ := hupper
    filter_upwards [ht.eventually_gt_atTop (A / (b-c)), ht.eventually_ge_atTop T,
      ht.eventually_gt_atTop 0] with y hy hy' hp
    apply (div_lt_iff₀ hp).mpr
    nlinarith only [hT y hy', (div_lt_iff₀ (sub_pos.mpr hcb)).mp hy]

/-- The potential and intrinsic distance determine the same filter at infinity.
The global Lipschitz bound gives one inclusion, compact potential sublevels the other. -/
theorem _root_.BryantBlueprint.NormalizedSmoothSoliton.comap_intrinsicDistance_eq_potential
    [SigmaCompactSpace M] (hs : NormalizedSmoothSoliton g f) (o : M) :
    comap (fun y => (riemannianEDistOf g o y).toReal) atTop = comap (f : M → ℝ) atTop := by
  let d := fun y => (riemannianEDistOf g o y).toReal
  let _ : ConnectedSpace M := hs.1
  have hc : Continuous d := continuous_iff_continuousAt.mpr fun y =>
    (ENNReal.continuousAt_toReal (riemannianEDistOf_ne_top_of_preconnected g o y)).comp
      (continuous_riemannianEDist g o).continuousAt
  have hf : Tendsto (f : M → ℝ) (comap d atTop) atTop := by
    apply tendsto_atTop.mpr
    intro t
    have hK := hs.2.2.2.2.1.isCompact_preimage (isCompact_Icc (a := 0) (b := t))
    obtain ⟨B, hB⟩ := hK.bddAbove_image hc.continuousOn
    have hescape : Tendsto d (comap d atTop) atTop := tendsto_comap
    filter_upwards [hescape.eventually_gt_atTop B] with y hy
    by_contra! h
    have := hB (mem_image_of_mem d (show y ∈ f ⁻¹' Icc 0 t from
      ⟨hs.toChart.potential_nonneg y, h.le⟩))
    exact hy.not_ge this
  refine le_antisymm hf.le_comap (tendsto_iff_comap.mp ?_)
  have hescape : Tendsto (f : M → ℝ) (comap (f : M → ℝ) atTop) atTop := tendsto_comap
  apply tendsto_atTop.mpr
  intro R
  filter_upwards [hescape.eventually_ge_atTop (R + f o)] with y hy
  have hlow := ENNReal.toReal_mono (riemannianEDistOf_ne_top_of_preconnected g o y)
    (hs.toChart.potential_edist_le o y)
  rw [edist_comm, edist_dist, ENNReal.toReal_ofReal dist_nonneg, Real.dist_eq] at hlow
  linarith only [hy, (le_abs_self _).trans hlow]

/-- Law's ratio in its distance-based form, with distance from an arbitrary point
computed from the supplied metric. -/
theorem potential_div_intrinsic_distance_tendsto_one [SigmaCompactSpace M]
    (C : NormalEndChart g f) (hs : NormalizedSmoothSoliton g f)
    (he : IntrinsicSphericalEndEstimates C) (o : M) :
    let d := fun y => (riemannianEDistOf g o y).toReal
    Tendsto (fun y => f y / d y) (comap d atTop) (𝓝 1) := by
  dsimp only
  rw [hs.comap_intrinsicDistance_eq_potential o]
  have hi := (C.intrinsic_distance_div_potential_tendsto_one hs he o).inv₀ one_ne_zero
  simpa only [inv_div, inv_one] using hi

end NormalEndChart
end BryantBlueprint
