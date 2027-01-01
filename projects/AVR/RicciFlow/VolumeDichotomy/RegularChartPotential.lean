/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.CenteredDistanceBounds
import RicciFlow.VolumeDichotomy.CenteredLimitBounds
import RicciFlow.VolumeDichotomy.LocalSignRecenter

/-! # Propagating the potential ratio across an arbitrary recovered chart -/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}

/-- The original square-root potential estimate in the actual scalar-time
metric. The factors from the time-dependent soliton diffeomorphism cancel. -/
theorem scaled_sqrtPotential_distance (hn : normalizedGradientRicciSoliton g f)
    {q s : ℝ} (hq : 0 < q) (hs : s < q) (x y : M) :
    2 * Real.sqrt q * |Real.sqrt (scalarCanonicalPotential hn (s/q) y) -
      Real.sqrt (scalarCanonicalPotential hn (s/q) x)| ≤
        (riemannianEDistOf (localSignScaledMetric hn q hq s) x y).toReal := by
  let t := s/q
  let θ := 1-t
  let D := canonicalFlowDiffeomorph g f 1 hn.1 hn.2.1 (canonicalFlowParameter 1 t)
  have hθ : 0 < θ := sub_pos.mpr ((div_lt_one hq).2 hs)
  have ht : t ∈ canonicalTimeDomain 1 := mem_canonicalTimeDomain_iff.2 (by simpa [θ] using hθ)
  have hd := abs_sqrt_potential_sub_le_half_distance hn (D x) (D y)
  have hdist : riemannianEDistOf (localSignScaledMetric hn q hq s) x y =
      ENNReal.ofReal (Real.sqrt q) *
        (ENNReal.ofReal (Real.sqrt θ) * riemannianEDistOf g (D x) (D y)) := by
    unfold localSignScaledMetric scalarCanonicalMetric
    rw [edistOf_scale,canonicalMetricFamily_eq _ _ _ _ _ ht]
    unfold canonicalMetric
    rw [← Diffeomorph.pullbackMetricCross_eq_pullbackMetric,
      edistOf_pullbackMetricCross,edistOf_scale]
    simp only [one_mul]
    rfl
  rw [hdist,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  change 2 * Real.sqrt q * |Real.sqrt (θ*f (D y))-Real.sqrt (θ*f (D x))| ≤ _
  rw [Real.sqrt_mul hθ.le,Real.sqrt_mul hθ.le,← mul_sub,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  have hmul := mul_le_mul_of_nonneg_left hd (mul_nonneg (Real.sqrt_nonneg q) (Real.sqrt_nonneg θ))
  nlinarith only [hmul]

/-- Once a bounded-coordinate point is found in each regular chart, all
points within uniformly bounded model distance have F/f_i tending to one.
No curvature lower bound at the target point is required. -/
theorem chart_potential_ratio_one_of_bounded_distance (hn : normalizedGradientRicciSoliton g f)
    (q f₀ s : ℕ → ℝ) (p y : ℕ → M) {m C L D : ℝ}
    (hm : 0 < m) (hq : ∀ i, m ≤ q i) (hf : Tendsto f₀ atTop atTop)
    (hs : ∀ i, s i < q i) (hsb : ∀ᶠ i in atTop, |s i| ≤ L)
    (hu : ∀ᶠ i in atTop, |localSignCenteredPotential hn (q i) (f₀ i) (s i) (p i)| ≤ C)
    (hd : ∀ᶠ i in atTop,
      (riemannianEDistOf (localSignScaledMetric hn (q i) (hm.trans_le (hq i)) (s i))
        (p i) (y i)).toReal ≤ D) :
    Tendsto (fun i => scalarCanonicalPotential hn (s i/q i) (y i) / f₀ i) atTop (𝓝 1) := by
  let F (i : ℕ) := scalarCanonicalPotential hn (s i/q i)
  have hq' (i : ℕ) := hm.trans_le (hq i)
  have hf' := hf.eventually_gt_atTop 0
  have hbase := centeredLimit_canonical_potential_ratio_one hn q f₀ s p hm hq hf' hf hu hsb
  have hbase' : Tendsto (fun i => Real.sqrt (F i (p i)/f₀ i)) atTop (𝓝 1) := by
    simpa only [Real.sqrt_one] using hbase.sqrt
  have hF (i : ℕ) (z : M) : 0 ≤ F i z := by
    change 0 ≤ (1-s i/q i)*f _
    exact mul_nonneg (sub_nonneg.2 ((div_lt_one (hq' i)).2 (hs i)).le)
      (normalizedGradientRicciSoliton_potential_nonneg hn _)
  have hrate := (centeredLimit_denominator_rates hm (Eventually.of_forall hq) hf).2
  let d (i : ℕ) := Real.sqrt (F i (y i)/f₀ i) - Real.sqrt (F i (p i)/f₀ i)
  have hdlim : Tendsto d atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (show Tendsto (fun i => (D/2)*(Real.sqrt (q i*f₀ i))⁻¹)
      atTop (𝓝 0) by simpa only [mul_zero] using hrate.const_mul (D/2))
    filter_upwards [hf',hd] with i hi hdi
    have hiq := Real.sqrt_pos.2 (hq' i)
    have hif := Real.sqrt_pos.2 hi
    have h := (scaled_sqrtPotential_distance hn (hq' i) (hs i) (p i) (y i)).trans hdi
    dsimp only [d]
    rw [Real.norm_eq_abs,Real.sqrt_div (hF i _),Real.sqrt_div (hF i _),← sub_div,
      abs_div,abs_of_pos hif,Real.sqrt_mul (hq' i).le]
    rw [mul_inv,← mul_assoc,← div_eq_mul_inv, div_le_div_iff_of_pos_right hif,← div_eq_mul_inv]
    apply (le_div_iff₀ hiq).2
    change 2 * Real.sqrt (q i) * |Real.sqrt (F i (y i)) - Real.sqrt (F i (p i))| ≤ D at h
    linarith [mul_comm (Real.sqrt (q i)) |Real.sqrt (F i (y i)) - Real.sqrt (F i (p i))|]
  have hy : Tendsto (fun i => Real.sqrt (F i (y i)/f₀ i)) atTop (𝓝 1) := by
    simpa only [d,sub_add_cancel,zero_add] using hdlim.add hbase'
  apply (show Tendsto (fun i => Real.sqrt (F i (y i)/f₀ i) ^ 2) atTop (𝓝 1) by
    simpa only [one_pow] using hy.pow 2).congr' _
  filter_upwards [hf'] with i hi
  simp only [Real.sq_sqrt (div_nonneg (hF i _) hi.le)]
  rfl

end RicciFlow.VolumeDichotomy
