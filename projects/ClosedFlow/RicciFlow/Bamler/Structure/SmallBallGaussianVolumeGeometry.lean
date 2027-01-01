/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ChartKernelPointwiseGaussianDistance
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensityContinuity

/-! # Small-ball geometry in the blow-up chart

Geometric input for `SmallBallGaussianVolumeStatementU` (Bamler III, arXiv:2009.03243v2, proof of
`Thm_NN_in_limit` (c), l.5317–5325). Write `e = extChartAt (𝓡 m) p` and
`z_τ(y) = e(p) + √τ L⁻¹ y`, where `‖L w‖² = g_t(p)(w, w)`.

* `eventually_blowup_distance_bounds`: for `0 < κ < 1` and `B`, for small `τ > 0` and `‖y‖ ≤ B`,
  `z_τ(y)` lies in the chart target and `κ ‖y‖ ≤ d_{g(t-τ)}(p, e⁻¹ z_τ(y))/√τ ≤ κ⁻¹ ‖y‖`.
* `eventually_blowup_density_close`: the chart density of `g(t-τ)` at `e⁻¹ z_τ(y)` is uniformly
  close to the chart density of `g(t)` at `p` for `‖y‖ ≤ B`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.BlowUp
open RicciFlow.Analysis.Heat.Evolving
open scoped Topology ENNReal NNReal Manifold ContDiff

universe u

namespace RicciFlow.Bamler.Structure

variable {m : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]

omit [IsManifold (𝓡 m) ∞ M] in
/-- The chart point `z_τ(y) = e(p) + √τ L⁻¹ y` and the identity `L (z_τ(y) - e(p)) = √τ y`. -/
theorem blowup_chart_sub (p : M) (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (τ : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    L (extChartAt (𝓡 m) p p + Real.sqrt τ • L.symm y - extChartAt (𝓡 m) p p) =
      Real.sqrt τ • y := by
  rw [add_sub_cancel_left, map_smul, ContinuousLinearEquiv.apply_symm_apply]

/-- **Two-sided distance comparison in the blow-up chart.** -/
theorem eventually_blowup_distance_bounds [T2Space M]
    {g : ℝ → SmoothRiemannianMetric (𝓡 m) M} {c d : ℝ} (hcd : c ≤ d)
    (hsm : MetricFamilySmoothOn (RealTimeInterval.closed c d hcd) g) {t : ℝ}
    (hct : c < t) (htd : t < d) (p : M)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (hL : ∀ w, ‖L w‖ ^ 2 = chartGramForm (g t) p p w w) {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (B : ℝ) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ y : EuclideanSpace ℝ (Fin m), ‖y‖ ≤ B →
      extChartAt (𝓡 m) p p + Real.sqrt τ • L.symm y ∈ (extChartAt (𝓡 m) p).target ∧
      κ * ‖y‖ ≤ (riemannianEDistOf (g (t - τ)) p ((extChartAt (𝓡 m) p).symm
          (extChartAt (𝓡 m) p p + Real.sqrt τ • L.symm y))).toReal / Real.sqrt τ ∧
      (riemannianEDistOf (g (t - τ)) p ((extChartAt (𝓡 m) p).symm
          (extChartAt (𝓡 m) p p + Real.sqrt τ • L.symm y))).toReal / Real.sqrt τ ≤
        κ⁻¹ * ‖y‖ ∧
      riemannianEDistOf (g (t - τ)) p ((extChartAt (𝓡 m) p).symm
          (extChartAt (𝓡 m) p p + Real.sqrt τ • L.symm y)) ≠ ⊤ := by
  set e := extChartAt (𝓡 m) p with he
  obtain ⟨R₀, hR₀, τ₀, hτ₀, hZ, hlow⟩ := exists_chartRegion hcd hsm hct htd p L hL hκ0.le hκ1
  obtain ⟨r₂, hr₂, τ₂, hτ₂, hup⟩ := exists_chartRegion_upper hcd hsm hct htd p L hL hκ0 hκ1
  set ρ := min R₀ r₂ with hρdef
  have hρ : 0 < ρ := lt_min hR₀ hr₂
  have hρ₀ : ρ ≤ R₀ := min_le_left _ _
  have hρ₂ : ρ ≤ r₂ := min_le_right _ _
  set B' := max B 0 + 1 with hB'
  have hB'0 : 0 < B' := by positivity
  have hκ2 : κ ^ 2 ≤ 1 := by nlinarith
  set T := (κ ^ 2 * ρ / B') ^ 2 with hT
  have hT0 : 0 < T := by positivity
  filter_upwards [Ioo_mem_nhdsGT (lt_min (lt_min hτ₀ hτ₂) hT0)] with τ hτ y hy
  have hτ0 : 0 < τ := hτ.1
  have hτa : τ < τ₀ := hτ.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hτb : τ < τ₂ := hτ.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hτc : τ < T := hτ.2.trans_le (min_le_right _ _)
  set s := t - τ with hs
  have hsq : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ0
  have hsqc : Real.sqrt τ < κ ^ 2 * ρ / B' := by
    rw [show κ ^ 2 * ρ / B' = Real.sqrt T by rw [hT, Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_lt_sqrt hτ0.le hτc
  have hyB : ‖y‖ ≤ B' := by
    rw [hB']; linarith [le_max_left B 0]
  set A := Real.sqrt τ * ‖y‖ with hA
  have hA0 : 0 ≤ A := by positivity
  have hAκ : A < κ ^ 2 * ρ := by
    have h1 : A ≤ Real.sqrt τ * B' := mul_le_mul_of_nonneg_left hyB hsq.le
    have h2 : Real.sqrt τ * B' < κ ^ 2 * ρ := (lt_div_iff₀ hB'0).mp hsqc
    linarith
  have hAρ : A ≤ ρ := by nlinarith
  set z := e p + Real.sqrt τ • L.symm y with hz
  have hLz : ‖L (z - e p)‖ = A := by
    rw [hz, he, blowup_chart_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hsq]
  have hs₀ : s ∈ Ioo (t - τ₀) (t + τ₀) := ⟨by rw [hs]; linarith, by rw [hs]; linarith⟩
  have hs₂ : s ∈ Ioo (t - τ₂) (t + τ₂) := ⟨by rw [hs]; linarith, by rw [hs]; linarith⟩
  have hZ' : ∀ z, ‖L (z - e p)‖ ≤ ρ → z ∈ e.target := fun z hz => hZ z (hz.trans hρ₀)
  have hzt : z ∈ e.target := hZ' z (hLz ▸ hAρ)
  set q := e.symm z with hq
  have hqs : q ∈ e.source := e.map_target hzt
  have heq : e q = z := e.right_inv hzt
  have hLq : ‖L (e q - e p)‖ = A := by rw [heq]; exact hLz
  -- the chart segment: `d ≤ κ⁻¹ A`
  have hseg_norm : ∀ w ∈ segment ℝ (e p) (e q), ‖L (w - e p)‖ ≤ A := by
    intro w hw
    rw [segment_eq_image'] at hw
    obtain ⟨θ, hθ, rfl⟩ := hw
    rw [add_sub_cancel_left, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ.1, hLq]
    exact mul_le_of_le_one_left hA0 hθ.2
  have hseg : segment ℝ (e p) (e q) ⊆ e.target :=
    fun w hw => hZ' w ((hseg_norm w hw).trans hAρ)
  have hupper : riemannianEDistOf (g s) p q ≤ ENNReal.ofReal (κ⁻¹ * A) := by
    have h := riemannianEDistOf_le_of_chart_segment (g s) p
      (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) hκ0 hqs hseg
      (fun w hw v => by
        rw [ContinuousLinearEquiv.coe_coe]
        exact hup s hs₂ w (((hseg_norm w hw).trans hAρ).trans hρ₂) v)
    rw [← he] at h
    simpa only [ContinuousLinearEquiv.coe_coe, hLq] using h
  -- escape: `κ A ≤ d`
  have hG' : ∀ y ∈ e.source, ‖L (e y - e p)‖ ≤ ρ → ∀ v : TangentSpace (𝓡 m) y,
      κ ^ 2 * ‖L (mfderiv (𝓡 m) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) e y v)‖ ^ 2 ≤
        (g s).inner y v v :=
    fun y hy hyR v => hlow s hs₀ y hy (hyR.trans hρ₀) v
  have hκA : κ⁻¹ * A < κ * ρ := by
    rw [inv_mul_lt_iff₀ hκ0]; nlinarith
  have hd : riemannianEDistOf (g s) p q < ENNReal.ofReal (κ * (ρ - ‖L (e p - e p)‖)) := by
    rw [sub_self, map_zero, norm_zero, sub_zero]
    exact hupper.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hκA)
  obtain ⟨-, -, hlow'⟩ := riemannianEDistOf_chart_escape (g s) p L hκ0 hZ' hG'
    (mem_extChartAt_source p) hd
  rw [hLq] at hlow'
  -- real distances
  have hfin : riemannianEDistOf (g s) p q ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hupper
  have hD1 : κ * A ≤ (riemannianEDistOf (g s) p q).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hfin).mp hlow'
  have hD2 : (riemannianEDistOf (g s) p q).toReal ≤ κ⁻¹ * A :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hupper
  refine ⟨hzt, ?_, ?_, hfin⟩
  · rw [le_div_iff₀ hsq]
    calc κ * ‖y‖ * Real.sqrt τ = κ * A := by rw [hA]; ring
      _ ≤ _ := hD1
  · rw [div_le_iff₀ hsq]
    calc (riemannianEDistOf (g s) p q).toReal ≤ κ⁻¹ * A := hD2
      _ = κ⁻¹ * ‖y‖ * Real.sqrt τ := by rw [hA]; ring

/-- **The chart density is uniformly close to its value at the centre.** -/
theorem eventually_blowup_density_close
    {g : ℝ → SmoothRiemannianMetric (𝓡 m) M} {c d : ℝ} (hcd : c ≤ d)
    (hsm : MetricFamilySmoothOn (RealTimeInterval.closed c d hcd) g) {t : ℝ}
    (hct : c < t) (htd : t < d) (p : M)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)) (B : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ y : EuclideanSpace ℝ (Fin m), ‖y‖ ≤ B →
      |chartDensity (g (t - τ)) p ((extChartAt (𝓡 m) p).symm
          (extChartAt (𝓡 m) p p + Real.sqrt τ • L.symm y)) - chartDensity (g t) p p| < ε := by
  set e := extChartAt (𝓡 m) p with he
  have hb : (trivializationAt (EuclideanSpace ℝ (Fin m))
      (TangentSpace (𝓡 m)) p).baseSet ∈ 𝓝 p :=
    (trivializationAt (EuclideanSpace ℝ (Fin m)) (TangentSpace (𝓡 m)) p).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' p)
  have hslab : Icc c d ×ˢ (trivializationAt (EuclideanSpace ℝ (Fin m))
      (TangentSpace (𝓡 m)) p).baseSet ∈ 𝓝 (t, p) :=
    prod_mem_nhds (Icc_mem_nhds hct htd) hb
  have hcont : Tendsto (fun q : ℝ × M => chartDensity (g q.1) p q.2) (𝓝 (t, p))
      (𝓝 (chartDensity (g t) p p)) :=
    ((chartDensity_family_continuousOn g p
      (hsm.chartGramMatrix_continuousOn_carrier p)).continuousAt hslab).tendsto
  have hsymm : Tendsto (fun q : ℝ × EuclideanSpace ℝ (Fin m) => e.symm q.2)
      (𝓝 (t, e p)) (𝓝 p) := by
    have h := (continuousAt_extChartAt_symm (I := 𝓡 m) p).tendsto.comp
      (continuous_snd.tendsto (t, e p))
    rwa [Function.comp_def, extChartAt_to_inv] at h
  have hmap : Tendsto (fun q : ℝ × EuclideanSpace ℝ (Fin m) => (q.1, e.symm q.2))
      (𝓝 (t, e p)) (𝓝 (t, p)) :=
    (continuous_fst.tendsto (t, e p)).prodMk_nhds hsymm
  have hev := (hcont.comp hmap).eventually (Metric.ball_mem_nhds _ hε)
  obtain ⟨δ, hδ, hδb⟩ := Metric.mem_nhds_iff.mp hev
  set CL := ‖(L.symm : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))‖
  set B' := max B 0 + 1 with hB'
  have hB'0 : 0 < B' := by positivity
  set T := min δ ((δ / ((CL + 1) * B')) ^ 2) with hT
  have hT0 : 0 < T := lt_min hδ (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hT0] with τ hτ y hy
  have hτ0 : 0 < τ := hτ.1
  have hsq : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ0
  have hsqc : Real.sqrt τ < δ / ((CL + 1) * B') := by
    rw [show δ / ((CL + 1) * B') = Real.sqrt ((δ / ((CL + 1) * B')) ^ 2) by
      rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_lt_sqrt hτ0.le (hτ.2.trans_le (min_le_right _ _))
  have hyB : ‖y‖ ≤ B' := by rw [hB']; linarith [le_max_left B 0]
  have hmem : (t - τ, e p + Real.sqrt τ • L.symm y) ∈ Metric.ball (t, e p) δ := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    constructor
    · rw [Real.dist_eq, show t - τ - t = -τ by ring, abs_neg, abs_of_pos hτ0]
      exact hτ.2.trans_le (min_le_left _ _)
    · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hsq]
      have h1 : ‖L.symm y‖ ≤ CL * ‖y‖ := by
        have := (L.symm : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)).le_opNorm y
        simpa using this
      have h2 : CL * ‖y‖ ≤ (CL + 1) * B' :=
        mul_le_mul (by linarith) hyB (norm_nonneg _) (by positivity)
      have h3 : Real.sqrt τ * ((CL + 1) * B') < δ := (lt_div_iff₀ (by positivity)).mp hsqc
      calc Real.sqrt τ * ‖L.symm y‖ ≤ Real.sqrt τ * ((CL + 1) * B') :=
            mul_le_mul_of_nonneg_left (h1.trans h2) hsq.le
        _ < δ := h3
  have h := hδb hmem
  simp only [Set.mem_ofPred_eq, Function.comp_apply, Real.dist_eq] at h
  exact h

end RicciFlow.Bamler.Structure
