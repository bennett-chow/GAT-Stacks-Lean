/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted), adapting Peng Lu's (Codex-assisted) gradient tools
-/
import RicciFlow.Analysis.Parabolic.Moser.CompactBallMeanValue
import RicciFlow.Analysis.Sobolev.LocalGeometry.CompactBallStandardScale
import RicciFlow.Analysis.Parabolic.Moser.GeometricConstant
import RicciFlow.Analysis.Parabolic.WeightedEnergy.InnerGradientEnergy
import RicciFlow.Analysis.Parabolic.Subsolution.DampedGradient
import RicciFlow.Analysis.Integration.Measure.BoundedMovingCylinder
import RicciFlow.Analysis.Parabolic.Hamilton.PotentialGradientBounds
import RicciFlow.Geometry.Operator.Family.WithinNormedRegularity
import DifferentialGeometry.Geometry.Metric.ParameterDerivative
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall
import DifferentialGeometry.Analysis.Parabolic.Energy.TimeCutoff

/-!
# Gradient tools on a compact ball without completeness or connectedness

Compact-ball, connectedness-free versions of the tools that the order `(1, 0)` case of
Bamler's Lemma 9.15(a) needs (adaptations A1 and A2 of
the project notes):

* `damped_ball_gradient_energy_le`, `bounded_subsolution_ball_gradient_energy_le`: Peng Lu's local
  gradient-energy bounds (`WeightedEnergy/BallGradientEnergy`, `…/BoundedBallGradientEnergy`).
  The originals already assume only a compact closed ball, not completeness, but they also assume
  `[PreconnectedSpace M]`; the copies here drop it. The distance cutoff is
  `exists_compact_ball_distance_cutoff` of `CompactBallMeanValue`.
* `geometric_local_mean_value`, `geometric_forced_mean_value`, `potential_gradient_mean_value`:
  the forward geometric mean value, its forced form and the gradient mean value with potential
  (`Moser/GeometricMeanValue`, `Moser/ForcedMeanValue`, `Hamilton/GradientMeanValue`), with the
  completeness of the reference metric `q` replaced by compactness of `B̄_q(o, 4r)` and without
  `[PreconnectedSpace M]`.

The statements are otherwise those of the originals; the proofs are the originals' with the
listed substitutions. All declarations live in `RicciFlow.Analysis.Parabolic.CompactBall`.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Geometry.Metric.Family RicciFlow.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.Energy
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.Analysis.Parabolic.CompactBall

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

section Energy

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- **Without `PreconnectedSpace`.** A copy of
`RicciFlow.Analysis.Parabolic.damped_ball_gradient_energy_le`,
with its call of the distance cutoff replaced by `exists_compact_ball_distance_cutoff`
(module `CompactBallMeanValue`).

The actual gradient energy on the inner ball and later slab is
controlled by the outer square mass. Both cutoffs are constructed from actual
distance and time; no injectivity or curvature derivatives enter the cost. -/
theorem damped_ball_gradient_energy_le
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {a b c C L θ : ℝ} (hac : a < c) (hcb : c ≤ b) (hg : LocallySmoothOn g (Icc a b))
    (hC : 0 < C) (hL : 1 ≤ L) (hθ : 0 ≤ θ)
    (o : M) {r ρ R : ℝ} (hr : 0 ≤ r) (hrρ : r < ρ) (hρR : ρ < R)
    (hK : IsCompact (riemannianClosedBallOf q o R))
    (u du : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Icc a b ×ˢ univ))
    (hdu : ContinuousOn (Function.uncurry du) (Ioo a b ×ˢ univ))
    (hd : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun r => u r x) (du t x) t)
    (hpos : ∀ t ∈ Icc a b, ∀ x, 0 < u t x)
    (hlower : ∀ t ∈ Icc a b, ∀ x ∈ riemannianClosedBallOf q o R, ∀ v : TangentSpace I x,
      q.inner x v v ≤ C * (g t).inner x v v)
    (hupper : ∀ t ∈ Icc a b, ∀ x ∈ riemannianClosedBallOf q o R, ∀ v : TangentSpace I x,
      (g t).inner x v v ≤ L * q.inner x v v)
    (hheat : ∀ t ∈ Ioo a b, ∀ x ∈ riemannianClosedBallOf q o R,
      du t x ≤ laplacian (LeviCivita (g t)) (g t) (u t) x - θ * u t x)
    (hvol : ∀ t ∈ Ioo a b, ∀ x ∈ riemannianClosedBallOf q o R,
      (1 / 2) * traceTimeDerivMetric I g t x ≤ θ) :
    (∫ t in c..b, ∫ x in riemannianClosedBallOf q o r, (g t).inner x
      (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x)
      ∂riemannianVolumeMeasure I M (g t)) ≤
      (C * (R - ρ)⁻¹ ^ 2 + timeCutoffDerivConstant / (c - a)) *
        (∫ t in a..b, ∫ x in riemannianClosedBallOf q o R, u t x ^ 2
          ∂riemannianVolumeMeasure I M (g t)) := by
  have hρ : 0 < ρ := hr.trans_lt hrρ
  obtain ⟨w, hw01, hwone, hwK, _, hw, _, hwgrad⟩ :=
    exists_compact_ball_distance_cutoff q o hρ.le hρR hK
  have hB : 0 ≤ C * (R - ρ)⁻¹ ^ 2 := mul_nonneg hC.le (sq_nonneg _)
  have hD : 0 ≤ timeCutoffDerivConstant / (c - a) :=
    div_nonneg timeCutoffDerivConstant_nonneg (sub_nonneg.mpr hac.le)
  have hgrad (t : ℝ) (ht : t ∈ Icc a b) (x : M) (hx : x ∈ tsupport w) :
      (g t).inner x (gradientFun (g t) w x) (gradientFun (g t) w x) ≤ C * (R - ρ)⁻¹ ^ 2 :=
    (inner_gradFun_le_of_metric_lower_bound q (g t) w x C (hlower t ht x (hwK hx))).trans
      (mul_le_mul_of_nonneg_left (hwgrad x) hC.le)
  have hVK : riemannianClosedBallOf q o r ⊆ riemannianClosedBallOf q o R :=
    fun _ hx => hx.trans (ENNReal.ofReal_le_ofReal (hrρ.trans hρR).le)
  have hV := hK.of_isClosed_subset
    (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf q o r) hVK
  have hU : IsOpen (riemannianBallOf q o ρ) :=
    isOpen_lt (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist q o)
      continuous_const
  apply damped_inner_gradient_energy_le q g hg (zero_lt_one.trans_le hL) hθ hB hD
    w hw (fun x => (hw01 x).1) (fun x => (hw01 x).2) hK hwK u du hu hdu hd hpos
    (fun t ht x hx => hlower t ht x (hwK hx))
    (fun t ht x hx => hupper t ht x (hwK hx))
    (fun t ht x hx => hheat t ht x (hwK hx))
    (fun t ht x hx => hvol t ht x (hwK hx)) hgrad
    (contDiff_timeCutoff a c).continuous.continuousOn
    (contDiff_timeCutoffDeriv a c).continuous.continuousOn
    (fun t _ => hasDerivAt_timeCutoff a c t) (timeCutoff_eq_zero a hac)
    (fun t _ => timeCutoff_mem_Icc a c t) (fun t _ => timeCutoffDeriv_le hac t)
    ⟨hac.le, hcb⟩ hU hV
    (fun _ hx => hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hρ).mpr hrρ)) ?_
    (fun _ ht => timeCutoff_eq_one_of_le hac ht.1)
  intro x hx
  exact hwone x hx.le

/-- **Without `PreconnectedSpace`.** A verbatim copy of
`RicciFlow.Analysis.Parabolic.bounded_subsolution_ball_gradient_energy_le`.

The actual gradient energy of a bounded nonnegative subsolution is
controlled explicitly by its amplitude, reference-ball volume, metric comparison
and radius/time gaps. No gradient estimate or injectivity lower bound is assumed. -/
theorem bounded_subsolution_ball_gradient_energy_le
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {a b c C L θ Q A : ℝ} (hac : a < c) (hcb : c ≤ b) (hg : LocallySmoothOn g (Icc a b))
    (hC : 0 < C) (hL : 1 ≤ L) (hθ : 0 ≤ θ) (hQ : 0 ≤ Q) (hA : 0 < A)
    (o : M) {r ρ R : ℝ} (hr : 0 ≤ r) (hrρ : r < ρ) (hρR : ρ < R)
    (hK : IsCompact (riemannianClosedBallOf q o R))
    (u du : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Icc a b ×ˢ univ))
    (hdu : ContinuousOn (Function.uncurry du) (Ioo a b ×ˢ univ))
    (hd : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun r => u r x) (du t x) t)
    (hpos : ∀ t ∈ Icc a b, ∀ x, 0 ≤ u t x)
    (hbound : ∀ t ∈ Icc a b, ∀ x ∈ riemannianClosedBallOf q o R, u t x ≤ A)
    (hlower : ∀ t ∈ Icc a b, ∀ x ∈ riemannianClosedBallOf q o R, ∀ v : TangentSpace I x,
      q.inner x v v ≤ C * (g t).inner x v v)
    (hupper : ∀ t ∈ Icc a b, ∀ x ∈ riemannianClosedBallOf q o R, ∀ v : TangentSpace I x,
      (g t).inner x v v ≤ L * q.inner x v v)
    (hheat : ∀ t ∈ Ioo a b, ∀ x ∈ riemannianClosedBallOf q o R,
      du t x ≤ laplacian (LeviCivita (g t)) (g t) (u t) x + Q * u t x)
    (hvol : ∀ t ∈ Ioo a b, ∀ x ∈ riemannianClosedBallOf q o R,
      (1 / 2) * traceTimeDerivMetric I g t x ≤ θ) :
    (∫ t in c..b, ∫ x in riemannianClosedBallOf q o r, (g t).inner x
      (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x)
      ∂riemannianVolumeMeasure I M (g t)) ≤
      Real.exp (2 * (Q + θ) * (b - a)) *
        (C * (R - ρ)⁻¹ ^ 2 + timeCutoffDerivConstant / (c - a)) *
        ((b - a) * Real.sqrt (L ^ Module.finrank ℝ E) * (2 * A) ^ 2 *
          (riemannianVolumeMeasure I M q).real (riemannianClosedBallOf q o R)) := by
  have hab : a ≤ b := hac.le.trans hcb
  have hℓ : 0 ≤ Q + θ := add_nonneg hQ hθ
  let v := fun t x => Real.exp (-(Q + θ) * (t - a)) * (A + u t x)
  let dv := fun t x => Real.exp (-(Q + θ) * (t - a)) *
    (du t x - (Q + θ) * (A + u t x))
  have he : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => Real.exp (-(Q + θ) * (z.1 - a))) :=
    Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul (contMDiff_fst.sub contMDiff_const))
  have hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry v) (Icc a b ×ˢ univ) :=
    he.contMDiffOn.mul (contMDiffOn_const.add hu)
  have hdv : ContinuousOn (Function.uncurry dv) (Ioo a b ×ˢ univ) :=
    he.continuous.continuousOn.mul (hdu.sub (continuousOn_const.mul
      (continuousOn_const.add (hu.continuousOn.mono
        (prod_mono Ioo_subset_Icc_self Subset.rfl)))))
  have hdv' (t : ℝ) (ht : t ∈ Ioo a b) (x : M) :
      HasDerivAt (fun s => v s x) (dv t x) t := by
    have he' := (((hasDerivAt_id t).sub_const a).const_mul (-(Q + θ))).exp
    simp only [id_eq, mul_one] at he'
    have hh := he'.mul ((hd t ht x).const_add A)
    dsimp only [v, dv]
    convert hh using 1
    ring_nf
  have hvpos (t : ℝ) (ht : t ∈ Icc a b) (x : M) : 0 < v t x :=
    mul_pos (Real.exp_pos _) (add_pos_of_pos_of_nonneg hA (hpos t ht x))
  have hs (t : ℝ) (ht : t ∈ Icc a b) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) :=
    hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun x => ⟨ht, mem_univ x⟩)
  have hvheat (t : ℝ) (ht : t ∈ Ioo a b) (x : M)
      (hx : x ∈ riemannianClosedBallOf q o R) :
      dv t x ≤ laplacian (LeviCivita (g t)) (g t) (v t) x - θ * v t x :=
    (positive_regularization_damped_subsolution (g t) u (hs t (Ioo_subset_Icc_self ht))
      (hd t ht x) (hpos t (Ioo_subset_Icc_self ht) x) hQ hA (hheat t ht x hx)).2.2
  have henergy := damped_ball_gradient_energy_le q g hac hcb hg hC hL hθ
    o hr hrρ hρR hK v dv hv hdv hdv' hvpos hlower hupper hvheat hvol
  have hvbound (t : ℝ) (ht : t ∈ Icc a b) (x : M)
      (hx : x ∈ riemannianClosedBallOf q o R) : |v t x| ≤ 2 * A := by
    rw [abs_of_pos (hvpos t ht x)]
    have hexp : Real.exp (-(Q + θ) * (t - a)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hℓ)
        (sub_nonneg.mpr ht.1))
    exact (mul_le_of_le_one_left (add_nonneg hA.le (hpos t ht x)) hexp).trans (by
      linarith only [hbound t ht x hx])
  have hmass := Integration.Measure.bounded_moving_cylinder_square_integral_le q g hab hg
    (zero_lt_one.trans_le hL) hK v
    (hv.continuousOn.mono (prod_mono_right (subset_univ _))) hvbound hupper
  have hcost : 0 ≤ C * (R - ρ)⁻¹ ^ 2 + timeCutoffDerivConstant / (c - a) :=
    add_nonneg (mul_nonneg hC.le (sq_nonneg _))
      (div_nonneg timeCutoffDerivConstant_nonneg (sub_pos.mpr hac).le)
  have hV := hK.of_isClosed_subset
    (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf q o r)
    (fun _ hx => hx.trans (ENNReal.ofReal_le_ofReal (hrρ.trans hρR).le))
  have hsub : Icc c b ⊆ Icc a b := Icc_subset_Icc_left hac.le
  have hremove := moving_gradient_energy_le_regularized_damped q g (a := a) (ε := A)
    hcb hℓ (hg.mono hsub) hV u (hu.mono (prod_mono_left hsub))
  exact hremove.trans (by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
      (henergy.trans (mul_le_mul_of_nonneg_left hmass hcost)) (Real.exp_pos _).le)

end Energy

/-- **Compact ball, no connectedness.** A copy of
`RicciFlow.Analysis.Parabolic.geometric_local_mean_value` with the completeness of `q` replaced by
compactness of `B̄_q(o, 4r)` and without `PreconnectedSpace`; the Sobolev input is
`local_sobolev_standard_scale_of_isCompact`.

Original derivative-independent evolving mean value. The geometric Sobolev
input is produced internally. All solution and coefficient bounds are local
to the given cylinder, the top time is included, and the nonnegative extended
integral permits infinite mass without a hidden integrability assumption. -/
theorem geometric_local_mean_value
    (q : SmoothRiemannianMetric I M)
    (hn : 2 ≤ Module.finrank ℝ E) (g : ℝ → SmoothRiemannianMetric I M)
    (o : M) {r b Λ κ θ Q H₀ : ℝ}
    (hr : 0 < r) (hscale : r ^ 2 ≤ H₀) (hΛ : 1 ≤ Λ)
    (hκ : 0 ≤ κ) (hθ : 0 ≤ θ) (hQ : 0 ≤ Q)
    (hK : IsCompact (riemannianClosedBallOf q o (4 * r)))
    (hRic : ricciBoundedBelowOn q (riemannianBallOf q o (4 * r)) (-κ))
    (hg : LocallySmoothOn g (Icc (b - 4 * r ^ 2) b))
    (u v : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Icc (b - 4 * r ^ 2) b ×ˢ riemannianBallOf q o (2 * r)))
    (hu0 : ∀ t ∈ Icc (b - 4 * r ^ 2) b,
      ∀ x ∈ riemannianBallOf q o (2 * r), 0 ≤ u t x)
    (hlower : ∀ t ∈ Icc (b - 4 * r ^ 2) b, ∀ x ∈ riemannianBallOf q o (2 * r),
      ∀ w : TangentSpace I x, q.inner x w w ≤ Λ * (g t).inner x w w)
    (hupper : ∀ t ∈ Icc (b - 4 * r ^ 2) b, ∀ x ∈ riemannianBallOf q o (2 * r),
      ∀ w : TangentSpace I x, (g t).inner x w w ≤ Λ * q.inner x w w)
    (hv : ∀ t ∈ Ioo (b - 4 * r ^ 2) b, ∀ x ∈ riemannianBallOf q o (2 * r),
      |v t x| ≤ Q)
    (hheat : ∀ t ∈ Ioo (b - 4 * r ^ 2) b, ∀ x ∈ riemannianBallOf q o (2 * r),
      deriv (fun s => u s x) t - laplacian (LeviCivita (g t)) (g t) (u t) x +
        v t x * u t x ≤ 0)
    (hvol : ∀ t ∈ Ioo (b - 4 * r ^ 2) b, ∀ x ∈ riemannianBallOf q o (2 * r),
      |(1 / 2) * traceTimeDerivMetric I g t x| ≤ θ) :
    ENNReal.ofReal (u b o) ≤
      ENNReal.ofReal (geometricMeanValueConstant (Module.finrank ℝ E) Λ
        (κ * H₀) (θ * H₀) (Q * H₀) /
          (r ^ 2 * (riemannianVolumeMeasure I M q).real (riemannianBallOf q o r))) *
        (∫⁻ t in Icc (b - 4 * r ^ 2) b, ∫⁻ x in riemannianBallOf q o (2 * r),
          ENNReal.ofReal (u t x) ∂riemannianVolumeMeasure I M (g t)) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hd := localSobolevDimension_bounds hn
  have hU : IsOpen (riemannianBallOf q o (2 * r)) :=
    isOpen_lt (continuous_riemannianEDist q o) continuous_const
  have hreg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u)
      (Ioo (b - 4 * r ^ 2) b ×ˢ riemannianBallOf q o (2 * r)) :=
    hu.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hat (t : ℝ) (ht : t ∈ Ioo (b - 4 * r ^ 2) b)
      (x : M) (hx : x ∈ riemannianBallOf q o (2 * r)) :
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (t, x) :=
    hreg.contMDiffAt ((isOpen_Ioo.prod hU).mem_nhds ⟨ht, hx⟩)
  have hdu : ContinuousOn (fun p : ℝ × M => deriv (fun s => u s p.2) p.1)
      (Ioo (b - 4 * r ^ 2) b ×ˢ riemannianBallOf q o (2 * r)) := by
    intro p hp
    exact (DifferentialGeometry.Geometry.contMDiffAt_deriv_fst
      (hat p.1 hp.1 p.2 hp.2)).continuousAt.continuousWithinAt
  have hderiv (t : ℝ) (ht : t ∈ Ioo (b - 4 * r ^ 2) b)
      (x : M) (hx : x ∈ riemannianBallOf q o (2 * r)) :
      HasDerivAt (fun s => u s x) (deriv (fun s => u s x) t) t := by
    have hs : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s => u s x) t :=
      (hat t ht x hx).comp t (contMDiffAt_id.prodMk contMDiffAt_const)
    exact (hs.contDiffAt.differentiableAt (by simp)).hasDerivAt
  rw [geometricMeanValueConstant_eq]
  apply local_standard_scale_nonnegative_mean_value q g (localSobolevDimension _) hd.1
    o hr hscale hΛ hθ hQ (uniformLocalSobolevCoefficient_pos _ _).le hg
    (hK.of_isClosed_subset
      (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf q o (2 * r))
      (riemannianClosedBallOf_mono q o (by linarith)))
    (fun f hf hfc hfs =>
      local_sobolev_standard_scale_of_isCompact q hn hκ hr hscale o hK hRic hf hfc hfs)
    u (fun t x => deriv (fun s => u s x) t) hu hdu hderiv hu0 hlower hupper
  · intro t ht x hx
    have hv' := (abs_le.mp (hv t ht x hx)).1
    have hu' := hu0 t ⟨ht.1.le, ht.2.le⟩ x hx
    nlinarith [hheat t ht x hx, mul_le_mul_of_nonneg_right hv' hu']
  · intro t ht x hx
    exact (le_abs_self _).trans (hvol t ht x hx)

/-- **Compact ball, no connectedness.** A copy of
`RicciFlow.Analysis.Parabolic.geometric_forced_mean_value` with the completeness of `q` replaced
by compactness of `B̄_q(o, 4r)` and without `PreconnectedSpace`.

Adding the nonnegative forcing bound gives an actual homogeneous
subsolution. The geometric mean value estimate retains the original closed
cylinder and requires no integrability assumption. -/
theorem geometric_forced_mean_value
    (q : SmoothRiemannianMetric I M)
    (hn : 2 ≤ Module.finrank ℝ E) (g : ℝ → SmoothRiemannianMetric I M)
    (o : M) {r b Λ κ θ C D H₀ : ℝ}
    (hr : 0 < r) (hscale : r ^ 2 ≤ H₀) (hΛ : 1 ≤ Λ)
    (hκ : 0 ≤ κ) (hθ : 0 ≤ θ) (hC : 1 ≤ C) (hD : 0 ≤ D)
    (hK : IsCompact (riemannianClosedBallOf q o (4 * r)))
    (hRic : ricciBoundedBelowOn q (riemannianBallOf q o (4 * r)) (-κ))
    (hg : LocallySmoothOn g (Icc (b - 4 * r ^ 2) b))
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Icc (b - 4 * r ^ 2) b ×ˢ univ))
    (hu0 : ∀ t ∈ Icc (b - 4 * r ^ 2) b,
      ∀ x ∈ riemannianBallOf q o (2 * r), 0 ≤ u t x)
    (hlower : ∀ t ∈ Icc (b - 4 * r ^ 2) b, ∀ x ∈ riemannianBallOf q o (2 * r),
      ∀ w : TangentSpace I x, q.inner x w w ≤ Λ * (g t).inner x w w)
    (hupper : ∀ t ∈ Icc (b - 4 * r ^ 2) b, ∀ x ∈ riemannianBallOf q o (2 * r),
      ∀ w : TangentSpace I x, (g t).inner x w w ≤ Λ * q.inner x w w)
    (hheat : ∀ t ∈ Ioo (b - 4 * r ^ 2) b, ∀ x ∈ riemannianBallOf q o (2 * r),
      deriv (fun s => u s x) t - laplacian (LeviCivita (g t)) (g t) (u t) x ≤
        C * u t x + D)
    (hvol : ∀ t ∈ Ioo (b - 4 * r ^ 2) b, ∀ x ∈ riemannianBallOf q o (2 * r),
      |(1 / 2) * traceTimeDerivMetric I g t x| ≤ θ) :
    ENNReal.ofReal (u b o) ≤
      ENNReal.ofReal (geometricMeanValueConstant (Module.finrank ℝ E) Λ
        (κ * H₀) (θ * H₀) (C * H₀) /
          (r ^ 2 * (riemannianVolumeMeasure I M q).real (riemannianBallOf q o r))) *
        (∫⁻ t in Icc (b - 4 * r ^ 2) b, ∫⁻ x in riemannianBallOf q o (2 * r),
          ENNReal.ofReal (D + u t x) ∂riemannianVolumeMeasure I M (g t)) := by
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hs (t : ℝ) (ht : t ∈ Icc (b - 4 * r ^ 2) b) :
      ContMDiff I 𝓘(ℝ, ℝ) 2 (u t) :=
    (hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
      (fun x => ⟨ht, mem_univ x⟩)).of_le (by simp)
  have he := geometric_local_mean_value q hn g o hr hscale hΛ hκ hθ hC0 hK hRic hg
    (fun t x => D + u t x) (fun _ _ => -C)
    ((contMDiffOn_const.add hu).mono (prod_mono_right (subset_univ _)))
    (fun t ht x hx => add_nonneg hD (hu0 t ht x hx)) hlower hupper
    (fun _ _ _ _ => by simpa only [abs_neg, abs_of_nonneg hC0] using (le_refl C))
    (by
      intro t ht x hx
      have hs' := hs t (Ioo_subset_Icc_self ht)
      rw [deriv_const_add, laplacian_add_const (LeviCivita (g t)) (g t) D
        (Filter.Eventually.of_forall (hs'.mdifferentiable (by norm_num)))
        ((gradientFun_contMDiffAt_one (g t) hs'.contMDiffAt).mdifferentiableAt one_ne_zero)]
      have hDC := mul_le_mul_of_nonneg_right hC hD
      nlinarith only [hheat t ht x hx, hDC]) hvol
  exact (ENNReal.ofReal_le_ofReal (by linarith : u b o ≤ D + u b o)).trans he

/-- **Compact ball, no connectedness.** A copy of
`RicciFlow.Analysis.Parabolic.potential_gradient_mean_value` with the completeness of `q` replaced
by compactness of `B̄_q(o, 4r)` and without `PreconnectedSpace`.

The actual gradient square of a signed heat solution with potential
satisfies the geometric mean value estimate. All amplitude and coefficient
bounds are local, and no gradient bound or energy estimate is assumed. -/
theorem potential_gradient_mean_value
    (q : SmoothRiemannianMetric I M)
    (hn : 2 ≤ Module.finrank ℝ E) (g : ℝ → SmoothRiemannianMetric I M)
    (o : M) {r b Λ κ θ K Q G A H₀ : ℝ}
    (hr : 0 < r) (hscale : r ^ 2 ≤ H₀) (hΛ : 1 ≤ Λ)
    (hκ : 0 ≤ κ) (hθ : 0 ≤ θ) (hK : 0 ≤ K) (hQ : 0 ≤ Q) (hG : 0 ≤ G)
    (hcpt : IsCompact (riemannianClosedBallOf q o (4 * r)))
    (hRic : ricciBoundedBelowOn q (riemannianBallOf q o (4 * r)) (-κ))
    (hg : LocallySmoothOn g (Icc (b - 4 * r ^ 2) b))
    (u v : ℝ → M → ℝ) (S : ℝ → (x : M) → Tensor0SSpace 2 I x)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Icc (b - 4 * r ^ 2) b ×ˢ univ))
    (hv : ∀ t ∈ Ioo (b - 4 * r ^ 2) b, MDifferentiable I 𝓘(ℝ, ℝ) (v t))
    (hmetric : ∀ t ∈ Ioo (b - 4 * r ^ 2) b,
      ∀ x ∈ riemannianBallOf q o (2 * r), ∀ V W : TangentSpace I x,
      HasDerivAt (fun s => (g s).inner x V W) (-2 * S t x (vec2 V W)) t)
    (heq : ∀ t ∈ Ioo (b - 4 * r ^ 2) b, ∀ x,
      HasDerivAt (fun s => u s x)
        (laplacian (metricCov (g t)) (g t) (u t) x - v t x * u t x) t)
    (hA : ∀ t ∈ Ioo (b - 4 * r ^ 2) b,
      ∀ x ∈ riemannianBallOf q o (2 * r), |u t x| ≤ A)
    (hcurv : ∀ t ∈ Ioo (b - 4 * r ^ 2) b,
      ∀ x ∈ riemannianBallOf q o (2 * r),
      S t x (vec2 (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x)) -
        metricRicciAt (g t) x
          (vec2 (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x)) ≤
        K * (g t).inner x (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x))
    (hvlower : ∀ t ∈ Ioo (b - 4 * r ^ 2) b,
      ∀ x ∈ riemannianBallOf q o (2 * r), -Q ≤ v t x)
    (hvgrad : ∀ t ∈ Ioo (b - 4 * r ^ 2) b,
      ∀ x ∈ riemannianBallOf q o (2 * r),
      (g t).inner x (gradientFun (g t) (v t) x) (gradientFun (g t) (v t) x) ≤ G)
    (hlower : ∀ t ∈ Icc (b - 4 * r ^ 2) b, ∀ x ∈ riemannianBallOf q o (2 * r),
      ∀ w : TangentSpace I x, q.inner x w w ≤ Λ * (g t).inner x w w)
    (hupper : ∀ t ∈ Icc (b - 4 * r ^ 2) b, ∀ x ∈ riemannianBallOf q o (2 * r),
      ∀ w : TangentSpace I x, (g t).inner x w w ≤ Λ * q.inner x w w)
    (hvol : ∀ t ∈ Ioo (b - 4 * r ^ 2) b, ∀ x ∈ riemannianBallOf q o (2 * r),
      |(1 / 2) * traceTimeDerivMetric I g t x| ≤ θ) :
    ENNReal.ofReal ((g b).inner o (gradientFun (g b) (u b) o) (gradientFun (g b) (u b) o)) ≤
      ENNReal.ofReal (geometricMeanValueConstant (Module.finrank ℝ E) Λ
        (κ * H₀) (θ * H₀) ((2 * K + 2 * Q + 1) * H₀) /
          (r ^ 2 * (riemannianVolumeMeasure I M q).real (riemannianBallOf q o r))) *
        (∫⁻ t in Icc (b - 4 * r ^ 2) b, ∫⁻ x in riemannianBallOf q o (2 * r),
          ENNReal.ofReal (G * A ^ 2 + (g t).inner x
            (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x))
          ∂riemannianVolumeMeasure I M (g t)) := by
  apply geometric_forced_mean_value q hn g o hr hscale hΛ hκ hθ
    (by linarith : 1 ≤ 2 * K + 2 * Q + 1) (mul_nonneg hG (sq_nonneg A)) hcpt hRic hg
    (fun t x => (g t).inner x (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x))
    (RicciFlow.Geometry.Operator.contMDiffOn_gradient_energy_of_joint_metric_within_normed
      g hg.contMDiffOn hu)
    (fun t _ x _ => metric_inner_self_nonneg (g t) x _) hlower hupper ?_ hvol
  intro t ht x hx
  have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) :=
    hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
      (fun y => ⟨Ioo_subset_Icc_self ht, mem_univ y⟩)
  exact potential_gradient_norm_evolution_le isOpen_Ioo ht g u (v t)
    ((hu.mono (prod_mono_left Ioo_subset_Icc_self)).of_le (by simp)) hs
    (hv t ht) x (S t x) (hmetric t ht x hx) (heq t ht) hG (hA t ht x hx)
    (hcurv t ht x hx) (hvlower t ht x hx) (hvgrad t ht x hx)

end RicciFlow.Analysis.Parabolic.CompactBall
