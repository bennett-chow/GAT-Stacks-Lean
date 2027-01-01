/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.WeightedEnergy.BallGradientEnergy
import RicciFlow.Analysis.Parabolic.Subsolution.DampedGradient
import RicciFlow.Analysis.Integration.Measure.BoundedMovingCylinder

/-! # Actual local gradient energy from a solution amplitude bound -/
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Geometry.Metric.Family
open DifferentialGeometry.Analysis.Parabolic.Energy
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Parabolic
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual gradient energy of a bounded nonnegative subsolution is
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

end RicciFlow.Analysis.Parabolic
