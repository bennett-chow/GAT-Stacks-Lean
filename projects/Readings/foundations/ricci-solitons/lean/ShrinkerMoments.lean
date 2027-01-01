/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Connection.GlobalParallelLineSplitting
import DifferentialGeometry.Geometry.Metric.RicciSoliton.PotentialSplitting
import DifferentialGeometry.Geometry.Metric.Product.Completeness
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
import DifferentialGeometry.Geometry.Operator.Pullback
import DifferentialGeometry.Geometry.Operator.Product
import DifferentialGeometry.Geometry.Connection.Cylinder
import DifferentialGeometry.Geometry.Curvature.Bochner.Scalar.CoordinateFormula
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import DifferentialGeometry.Geometry.Metric.RicciSoliton.PotentialGrowth
import DifferentialGeometry.Analysis.Integration.WeightedLaplacian
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import DifferentialGeometry.Geometry.Metric.RicciSoliton.GaussianHamiltonNormalization
import DifferentialGeometry.Geometry.Metric.RicciSoliton.GaussianRigidity

/-! # Equality in the drift spectrum of a complete normalized shrinker

The cutoff argument transfers the Laplacian to a function of the potential.
It gives the two global energy identities before any decay is imposed on
derivatives. A half eigenfunction supplies a global primitive for the
parallel unit field. The resulting product decomposes the whole eigenspace.

The section Flow adapts Ziyang Qin’s DifferentialGeometry under Apache 2.0.
Those portions retain their original license and attribution. See the notice
at that section and the accompanying DifferentialGeometry-LICENSE.txt and
DifferentialGeometry-NOTICE.txt, or https://www.apache.org/licenses/LICENSE-2.0.
-/

noncomputable section

open Bundle Filter Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace RicciFlow.Geometry.ShrinkerSpectrum

section Basics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] in
private lemma compact_mul (g : SmoothRiemannianMetric I M) (w : C^∞⟮I, M; ℝ⟯)
    (hw : HasCompactSupport (w : M → ℝ)) {d : M → ℝ} (hd : Continuous d) :
    Integrable (fun x => w x * d x) (riemannianVolumeMeasure I M g) :=
  Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
    (w.contMDiff.continuous.mul hd) (hw.mul_right)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] in
private lemma weight_cont (f : C^∞⟮I, M; ℝ⟯) : Continuous (fun x => Real.exp (-f x)) :=
  Real.continuous_exp.comp f.contMDiff.continuous.neg

/-- Green's identity for a single compact multiplier. -/
-- BEGIN SUPPORT green
theorem green (g : SmoothRiemannianMetric I M) (f w u : C^∞⟮I, M; ℝ⟯)
    (hw : HasCompactSupport (w : M → ℝ)) :
    (∫ x, w x * weightedLaplacian g f u x * Real.exp (-f x) ∂riemannianVolumeMeasure I M g) =
      ∫ x, u x * weightedLaplacian g f w x * Real.exp (-f x) ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let A := fun x => w x * weightedLaplacian g f u x * Real.exp (-f x)
  let B := fun x => g.inner x (gradFun g u x) (gradFun g w x) * Real.exp (-f x)
  have ha : Integrable A μ := by
    simp only [A, mul_assoc]
    exact compact_mul g w hw ((weightedLaplacian_contMDiff g f u).continuous.mul (weight_cont f))
  let V := gradG g u
  let e : M → ℝ := fun x => Real.exp (-f x)
  have he : ContMDiff I 𝓘(ℝ) ∞ e := Real.contDiff_exp.contMDiff.comp f.contMDiff.neg
  let X := smoothSmul (I := I) (e * (w : M → ℝ)) (he.mul w.contMDiff) V
  have hX : HasCompactSupport (X : ∀ x, TangentSpace I x) := by
    apply HasCompactSupport.of_support_subset_isCompact (hw : IsCompact (tsupport w))
    refine Subset.trans ?_ (subset_tsupport (w : M → ℝ))
    intro x hx
    by_contra h
    apply hx
    change (e x * w x) • V x = 0
    rw [Function.notMem_support.mp h, mul_zero, zero_smul]
  have heq : divergenceG g X = A + B := by
    funext x
    have he' : tangentSectionAction V e x = -e x * tangentSectionAction V f x := by
      have hm := mfderiv_exp_neg_toLinearMap (I := I) (f := (f : M → ℝ))
        (f.contMDiff.mdifferentiableAt (x := x) (by simp))
      exact congrArg (fun L : TangentSpace I x →ₗ[ℝ] ℝ => L (V x)) hm
    dsimp only [X, A, B, Pi.add_apply]
    rw [divergence_g_smoothSmul, tangentSectionAction_mul V he w.contMDiff, he',
      tangentSectionAction_eq_inner_grad_g g f V, tangentSectionAction_eq_inner_grad_g g w V]
    simp only [V, grad_g_apply, weightedLaplacian_apply, Pi.mul_apply, e]
    rw [← Δ_g_def g u x]
    simp only [g.symm x (gradFun g f x) (gradFun g u x)]
    ring
  have hD : Integrable (A + B) μ := by
    rw [← heq]
    exact Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
      (divergence_g_contMDiff g X).continuous (hasCompactSupport_divergence_g g hX)
  have hB : Integrable B μ := by simpa only [add_sub_cancel_left] using hD.sub ha
  have h := integral_divergence_eq_zero_of_hasCompactSupport g X hX
  rw [heq] at h
  change (∫ x, A x + B x ∂μ) = 0 at h
  rw [integral_add ha hB] at h
  rw [integral_mul_weightedLaplacian_eq_neg_integral_inner_grad g f u w hw]
  exact eq_neg_of_add_eq_zero_left h
-- END SUPPORT green
/-- The profile equals one up to level one and zero from level two. -/
private def profile (s : ℝ) := Real.smoothTransition (2 - s)

private lemma profile_smooth : ContDiff ℝ ∞ profile :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

private lemma profile_nonneg (s : ℝ) : 0 ≤ profile s := Real.smoothTransition.nonneg _

private lemma profile_le (s : ℝ) : profile s ≤ 1 := Real.smoothTransition.le_one _

private lemma profile_one {s : ℝ} (hs : s ≤ 1) : profile s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private lemma profile_zero {s : ℝ} (hs : 2 ≤ s) : profile s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private def cut (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x => profile (t⁻¹ * f x),
    profile_smooth.contMDiff.comp (contMDiff_const.mul f.contMDiff)⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [SigmaCompactSpace M] [IsManifold I ∞ M] in
private lemma cut_support {f : C^∞⟮I, M; ℝ⟯}
    (hp : IsProperMap (f : M → ℝ)) (hn : ∀ x, 0 ≤ f x) {t : ℝ} (ht : 0 < t) :
    HasCompactSupport (cut f t : M → ℝ) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (hp.isCompact_preimage (isCompact_Icc (a := 0) (b := 2 * t)))
  intro x hx
  refine ⟨hn x, le_of_not_gt fun h => hx ?_⟩
  exact profile_zero ((le_inv_mul_iff₀ ht).mpr (by linarith))

omit [SigmaCompactSpace M] in
/-- Composition rule for the drift Laplacian. -/
-- BEGIN SUPPORT chain
theorem chain (g : SmoothRiemannianMetric I M) (f v : C^∞⟮I, M; ℝ⟯)
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (x : M) :
    weightedLaplacian g f ⟨_, hη.contMDiff.comp v.contMDiff⟩ x =
      deriv η (v x) * weightedLaplacian g f v x +
        deriv (deriv η) (v x) * normGradSqFun g v x := by
  let w : C^∞⟮I, M; ℝ⟯ := ⟨_, hη.contMDiff.comp v.contMDiff⟩
  have hv := v.contMDiff.mdifferentiable (by simp)
  have hd := hη.differentiable (by simp)
  have hh : ContDiff ℝ ∞ (deriv η) := (contDiff_infty_iff_deriv.mp hη).2
  have ha := laplacian_comp (LeviCivita g) g hd (hh.differentiable (by simp) (v x)) hv
    ((gradientFun_contMDiffAt g (v.contMDiff x)).mdifferentiableAt (by simp))
  have ha' : ΔG g w x =
      deriv η (v x) * ΔG g v x + deriv (deriv η) (v x) * normGradSqFun g v x := by
    have hwn : laplacian (LeviCivita g) g w x = ΔG g w x :=
      laplacian_levi_eq g w.contMDiff x
    have hvn : laplacian (LeviCivita g) g v x = ΔG g v x :=
      laplacian_levi_eq g v.contMDiff x
    rw [← hwn, ← hvn]
    rw [Connection.gradient_eq_gradFun] at ha
    exact ha
  have hb := gradientFun_comp g (hd (v x)) (hv x)
  rw [Connection.gradient_eq_gradFun, Connection.gradient_eq_gradFun] at hb
  change gradFun g w x = _ at hb
  change weightedLaplacian g f w x = _
  rw [weightedLaplacian_apply, weightedLaplacian_apply, ha', hb, map_smul, smul_eq_mul]
  ring
-- END SUPPORT chain

omit [SigmaCompactSpace M] in
private lemma cut_lap (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (x : M) :
    weightedLaplacian g f (cut f t) x =
      deriv profile (t⁻¹ * f x) * (t⁻¹ * weightedLaplacian g f f x) +
        deriv (deriv profile) (t⁻¹ * f x) * (t⁻¹ * (t⁻¹ * normGradSqFun g f x)) := by
  have h := chain g f (t⁻¹ • f) profile_smooth x
  rw [weightedLaplacian_const_smul, normGradSqFun_def] at h
  have hh : gradFun g ((t⁻¹ • f : C^∞⟮I, M; ℝ⟯) : M → ℝ) x = t⁻¹ • gradFun g f x :=
    Operator.gradFun_const_smul g _ ((f.contMDiff x).mdifferentiableAt (by simp))
  have hn (z : TangentSpace I x) : g.inner x (t⁻¹ • z) (t⁻¹ • z) =
      t⁻¹ * (t⁻¹ * g.inner x z z) := by
    simp only [map_smul, smul_apply, smul_eq_mul]
  rw [hh, hn] at h
  exact h

private lemma flat {s c : ℝ} (h : profile =ᶠ[𝓝 s] fun _ => c) :
    deriv profile s = 0 ∧ deriv (deriv profile) s = 0 := by
  rw [h.deriv_eq, h.deriv.deriv_eq]
  simp

omit [SigmaCompactSpace M] in
private lemma cut_plateau (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (x : M)
    {t : ℝ} (ht : 0 < t) (hx : f x < t) :
    cut f t x = 1 ∧ weightedLaplacian g f (cut f t) x = 0 := by
  have hs : t⁻¹ * f x < 1 := (inv_mul_lt_iff₀ ht).mpr (by simpa using hx)
  have h : profile =ᶠ[𝓝 (t⁻¹ * f x)] fun _ => (1 : ℝ) :=
    (gt_mem_nhds hs).mono fun _ h => profile_one (le_of_lt h)
  exact ⟨profile_one hs.le, by rw [cut_lap, (flat h).1, (flat h).2, zero_mul, zero_mul, zero_add]⟩

private lemma double_bound :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Icc (0 : ℝ) 2,
      |deriv profile s| ≤ A ∧ |deriv (deriv profile) s| ≤ A := by
  have hd := (contDiff_infty_iff_deriv.mp profile_smooth).2
  have hd' := (contDiff_infty_iff_deriv.mp hd).2
  obtain ⟨a, ha⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 2) hd.continuous.continuousOn
  obtain ⟨b, hb⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 2) hd'.continuous.continuousOn
  refine ⟨max 0 (max a b), le_max_left _ _, fun s hs => ?_⟩
  rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
  exact ⟨(ha s hs).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (hb s hs).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

private lemma cut_bound {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (h : normalizedGradientRicciSoliton g f) :
    ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t → ∀ x, |weightedLaplacian g f (cut f t) x| ≤ C := by
  obtain ⟨A, ha, hd⟩ := double_bound
  let n : ℝ := (Module.finrank ℝ E : ℝ) / 2
  have hn : 0 ≤ n := by unfold n; positivity
  refine ⟨A * (n + 2) + A * 2, ?_⟩
  intro t ht x
  have ht0 : 0 < t := by linarith
  have ht1 : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
  have hp := normalizedGradientRicciSoliton_potential_nonneg h x
  rw [cut_lap]
  by_cases hs : t⁻¹ * f x ≤ 2
  · obtain ⟨h1, h2⟩ := hd _ ⟨by positivity, hs⟩
    have hy : normGradSqFun g f x ≤ f x := by
      rw [normGradSqFun_def, ← normalizedGradientRicciSoliton_potential_equation h x]
      exact le_add_of_nonneg_left (normalizedGradientRicciSoliton_scalar_nonneg h x)
    have hu : t⁻¹ * normGradSqFun g f x ≤ 2 :=
      (mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ t⁻¹)).trans hs
    have hv := normGradSqFun_nonneg g f x
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      apply mul_le_mul h1 _ (abs_nonneg _) ha
      rw [normalizedGradientRicciSoliton_weightedLaplacian_potential h, mul_sub]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by positivity : 0 ≤ t⁻¹ * n), abs_of_nonneg (by positivity)]
      exact add_le_add (mul_le_of_le_one_left hn ht1) hs
    · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ t⁻¹ * (t⁻¹ * normGradSqFun g f x))]
      exact mul_le_mul h2 ((mul_le_of_le_one_left (by positivity) ht1).trans hu)
        (by positivity) ha
  · have hz : profile =ᶠ[𝓝 (t⁻¹ * f x)] fun _ => (0 : ℝ) :=
      (lt_mem_nhds (lt_of_not_ge hs)).mono fun _ h => profile_zero (le_of_lt h)
    rw [(flat hz).1, (flat hz).2, zero_mul, zero_mul, zero_add, abs_zero]
    positivity

/-- The smooth squared gradient, bundled for taking its drift Laplacian. -/
def energy (g : SmoothRiemannianMetric I M) (u : C^∞⟮I, M; ℝ⟯) : C^∞⟮I, M; ℝ⟯ :=
  ⟨_, normGradSqFun_contMDiff g u.contMDiff⟩

/-- The squared Hilbert–Schmidt norm of the Hessian. -/
def hessianSq (g : SmoothRiemannianMetric I M) (u : C^∞⟮I, M; ℝ⟯) (x : M) : ℝ :=
  frobeniusSqGradVector g (fun y => gradFun g u y) x

omit [SigmaCompactSpace M] in
/-- Differentiating a gradient pairing gives one Hessian in each slot. -/
-- BEGIN SUPPORT drift_derivative
theorem drift_derivative (g : SmoothRiemannianMetric I M) (f u : C^∞⟮I, M; ℝ⟯)
    (x : M) (v : TangentSpace I x) :
    g.inner x v (gradFun g (fun y => g.inner y (gradFun g f y) (gradFun g u y)) x) =
      hessFun g f x v (gradFun g u x) + hessFun g u x v (gradFun g f x) := by
  rw [inner_gradFun_right, hessFun_eq_cov_local g isOpen_univ f.contMDiff.contMDiffOn
    (mem_univ x), hessFun_eq_cov_local g isOpen_univ u.contMDiff.contMDiffOn (mem_univ x)]
  rw [(LeviCivita_isMetricCompatible g).apply
    ((gradFun_contMDiff_total_section g f.contMDiff x).mdifferentiableAt (by simp))
    ((gradFun_contMDiff_total_section g u.contMDiff x).mdifferentiableAt (by simp)) v,
    g.symm x (gradFun g f x)]
-- END SUPPORT drift_derivative

variable [NeZero (Module.finrank ℝ E)]

omit [SigmaCompactSpace M] in
/-- Weighted Bochner identity with arbitrary smooth weight. -/
-- BEGIN SUPPORT weighted_bochner
theorem weighted_bochner (g : SmoothRiemannianMetric I M) (f u : C^∞⟮I, M; ℝ⟯) (x : M) :
    weightedLaplacian g f (energy g u) x / 2 =
      hessianSq g u x + g.inner x (gradFun g u x) (gradFun g (weightedLaplacian g f u) x) +
        (ricciTensor g x (gradFun g u x) (gradFun g u x) +
          hessFun g f x (gradFun g u x) (gradFun g u x)) := by
  have hD := drift_derivative g f u x (gradFun g u x)
  have hN := drift_derivative g u u x (gradFun g f x)
  rw [hessFun_symm_of_boundaryless g u.contMDiff x (gradFun g f x) (gradFun g u x)] at hN
  have hp : ContMDiff I 𝓘(ℝ) ∞ (fun y => g.inner y (gradFun g f y) (gradFun g u y)) :=
    contMDiff_g_inner_of_smooth_sections g (gradG g f) (gradG g u)
  have hb := bochner_pointwise_grad_normSq_of_boundaryless g u.contMDiff x
  change ΔG g (energy g u) x = 2 * hessianSq g u x +
    2 * ricciTensor g x (gradFun g u x) (gradFun g u x) +
    2 * g.inner x (gradFun g u x) (gradFun g (ΔG g u) x) at hb
  have he : g.inner x (gradFun g f x) (gradFun g (energy g u) x) =
      _ + _ := hN
  rw [weightedLaplacian_apply, hb, he]
  unfold weightedLaplacian
  rw [Connection.gradFun_sub g ((Δ_g_contMDiff g u x).mdifferentiableAt (by simp))
    ((hp x).mdifferentiableAt (by simp)), map_sub, hD]
  ring
-- END SUPPORT weighted_bochner

omit [SigmaCompactSpace M] in
/-- The eigenfunction equation converts the first-order term into a multiple of the energy. -/
-- BEGIN SUPPORT eigen_bochner
theorem eigen_bochner {g : SmoothRiemannianMetric I M} {f u : C^∞⟮I, M; ℝ⟯}
    {lam : ℝ} (h : gradientRicciSoliton g f 1)
    (hu : ∀ x, weightedLaplacian g f u x = -lam * u x) (x : M) :
    weightedLaplacian g f (energy g u) x / 2 =
      hessianSq g u x - (lam - 1 / 2) * energy g u x := by
  have eq : weightedLaplacian g f u = (-lam) • (u : M → ℝ) := funext hu
  rw [weighted_bochner, h x, eq, Operator.gradFun_const_smul g _
    ((u.contMDiff x).mdifferentiableAt (by simp)), map_smul, smul_eq_mul]
  change _ = hessianSq g u x - (lam - 1 / 2) * g.inner x (gradFun g u x) (gradFun g u x)
  ring
-- END SUPPORT eigen_bochner

omit [SigmaCompactSpace M] [T2Space M] [NeZero (Module.finrank ℝ E)] in
/-- Vanishing means the gradient is parallel, in every direction. -/
-- BEGIN SUPPORT hessian_zero
theorem hessian_zero (g : SmoothRiemannianMetric I M) (u : C^∞⟮I, M; ℝ⟯) (x : M) :
    hessianSq g u x = 0 ↔ ∀ v : TangentSpace I x, LeviCivita g (gradG g u) x v = 0 := by
  rw [hessianSq, frobeniusSqGradVector_eq_zero_iff]
  exact ContinuousLinearMap.ext_iff
-- END SUPPORT hessian_zero

variable [ConnectedSpace M]

omit [NeZero (Module.finrank ℝ E)] [ConnectedSpace M] [FiniteDimensional ℝ E]
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] in
private lemma plateau_limit {μ : Measure M} {d : M → ℝ} (hd : Integrable d μ)
    (w : ℝ → M → ℝ) (hw : ∀ t, Continuous (w t)) (C a : ℝ)
    (hC : ∀ t : ℝ, 1 ≤ t → ∀ x, |w t x| ≤ C)
    (ha : ∀ x, ∀ᶠ t in atTop, w t x = a) :
    Tendsto (fun t => ∫ x, w t x * d x ∂μ) atTop (𝓝 (a * ∫ x, d x ∂μ)) := by
  rw [← integral_const_mul]
  apply tendsto_integral_filter_of_dominated_convergence (fun x => C * ‖d x‖)
  · exact Eventually.of_forall fun t => (hw t).aestronglyMeasurable.mul hd.aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop 1] with t ht
    exact ae_of_all _ fun x => by
      rw [norm_mul, Real.norm_eq_abs (w t x)]
      exact mul_le_mul_of_nonneg_right (hC t ht x) (norm_nonneg _)
  · exact hd.norm.const_mul C
  · exact ae_of_all _ fun x => tendsto_const_nhds.congr'
      ((ha x).mono fun t ht => by dsimp only; rw [ht])

private lemma exhaust {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (h : normalizedGradientRicciSoliton g f) {d : M → ℝ} (hd : Continuous d)
    (hn : ∀ x, 0 ≤ d x) (a : ℝ)
    (hl : Tendsto (fun t => ∫ x, cut f t x * d x ∂riemannianVolumeMeasure I M g)
      atTop (𝓝 a)) :
    Integrable d (riemannianVolumeMeasure I M g) ∧
      (∫ x, d x ∂riemannianVolumeMeasure I M g) = a := by
  let μ := riemannianVolumeMeasure I M g
  let S := fun t : ℝ => {x | f x ≤ t}
  have hf := f.contMDiff.continuous.measurable
  have hs : ∀ t, MeasurableSet (S t) := fun t => measurableSet_le hf measurable_const
  have hcov : AECover μ atTop S := ⟨ae_of_all _ fun x => eventually_ge_atTop (f x), hs⟩
  have hp := normalizedGradientRicciSoliton_potential_isProperMap h
  have hb := normalizedGradientRicciSoliton_potential_nonneg h
  have hcut (t : ℝ) (ht : 0 < t) : Integrable (fun x => cut f t x * d x) μ :=
    compact_mul g _ (cut_support hp hb ht) hd
  have hsame (t r : ℝ) (hr : 0 < r) (htr : t ≤ r) :
      Set.EqOn d (fun x => cut f r x * d x) (S t) := by
    intro x hx
    have ha : cut f r x = 1 := profile_one
      ((inv_mul_le_iff₀ hr).mpr (by simpa using (show f x ≤ t from hx).trans htr))
    dsimp only
    rw [ha, one_mul]
  have hi : Integrable d μ := by
    apply hcov.integrable_of_integral_bounded_of_nonneg_ae (a + 1) _
      (ae_of_all _ hn)
    · filter_upwards [eventually_gt_atTop 0, hl.eventually (gt_mem_nhds (lt_add_one a))]
        with t ht hlt
      rw [setIntegral_congr_fun (hs t) (hsame t t ht le_rfl)]
      exact (setIntegral_le_integral (hcut t ht)
        (ae_of_all _ fun x => mul_nonneg (profile_nonneg _) (hn x))).trans (le_of_lt hlt)
    · intro t
      have hr : 0 < max t 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      exact (hcut _ hr).integrableOn.congr_fun (hsame t _ hr (le_max_left _ _)).symm (hs t)
  have limit := plateau_limit hi (fun t x => cut f t x)
    (fun t => (cut f t).contMDiff.continuous) 1 1
    (fun _ _ _ => (abs_of_nonneg (profile_nonneg _)).le.trans (profile_le _))
    (fun x => by
      filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (f x)] with t ht hx
      exact (cut_plateau g f x ht hx).1)
  rw [one_mul] at limit
  exact ⟨hi, tendsto_nhds_unique limit hl⟩

/-- A nonnegative source has finite mass and its total mass is forced by the
integrable term. Neither the gradient of v nor the source is assumed integrable. -/
-- BEGIN SUPPORT balance
theorem balance {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (h : normalizedGradientRicciSoliton g f) (v : C^∞⟮I, M; ℝ⟯)
    {D : M → ℝ} {b : ℝ}
    (hi : Integrable (fun x => v x * Real.exp (-f x)) (riemannianVolumeMeasure I M g))
    (hn : ∀ x, 0 ≤ D x)
    (he : ∀ x, weightedLaplacian g f v x / 2 = D x - b * v x) :
    Integrable (fun x => D x * Real.exp (-f x)) (riemannianVolumeMeasure I M g) ∧
      (∫ x, D x * Real.exp (-f x) ∂riemannianVolumeMeasure I M g) =
        b * ∫ x, v x * Real.exp (-f x) ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let d := fun x => D x * Real.exp (-f x)
  let w := fun x => v x * Real.exp (-f x)
  have hc : Continuous D := by
    have eq : D = fun x => weightedLaplacian g f v x / 2 + b * v x :=
      funext fun x => by rw [he, sub_add_cancel]
    rw [eq]
    exact ((weightedLaplacian_contMDiff g f v).continuous.div_const _).add
      (continuous_const.mul v.contMDiff.continuous)
  have hd : Continuous d := hc.mul (weight_cont f)
  have hw : Continuous w := v.contMDiff.continuous.mul (weight_cont f)
  apply exhaust h hd (fun x => mul_nonneg (hn x) (Real.exp_pos _).le)
  obtain ⟨C, hC⟩ := cut_bound h
  have hz := plateau_limit hi (fun t => weightedLaplacian g f (cut f t))
    (fun t => (weightedLaplacian_contMDiff g f (cut f t)).continuous)
    C 0 hC (fun x => by
      filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (f x)] with t ht hx
      exact (cut_plateau g f x ht hx).2)
  have ho := plateau_limit hi (fun t x => cut f t x)
    (fun t => (cut f t).contMDiff.continuous) 1 1
    (fun _ _ _ => (abs_of_nonneg (profile_nonneg _)).le.trans (profile_le _))
    (fun x => by
      filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (f x)] with t ht hx
      exact (cut_plateau g f x ht hx).1)
  have htend := (hz.div_const 2).add (ho.const_mul b)
  rw [zero_mul, zero_div, one_mul, zero_add] at htend
  refine htend.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hk := cut_support (normalizedGradientRicciSoliton_potential_isProperMap h)
    (normalizedGradientRicciSoliton_potential_nonneg h) ht
  have eq :
      (∫ x, weightedLaplacian g f (cut f t) x * w x ∂μ) =
        ∫ x, cut f t x * weightedLaplacian g f v x * Real.exp (-f x) ∂μ := by
    rw [green g f (cut f t) v hk]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by dsimp only [w]; ring
  change (∫ x, weightedLaplacian g f (cut f t) x * w x ∂μ) / 2 +
    b * (∫ x, cut f t x * w x ∂μ) = ∫ x, cut f t x * d x ∂μ
  rw [eq, ← eq_sub_iff_add_eq, ← integral_div, ← integral_const_mul,
    ← integral_sub (compact_mul g _ hk hd) ((compact_mul g _ hk hw).const_mul b)]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only [d, w]
  rw [show weightedLaplacian g f v x = 2 * (D x - b * v x) by linarith [he x]]
  ring
-- END SUPPORT balance

/-- The first application to u² obtains finite energy from the original L² hypothesis. -/
-- BEGIN SUPPORT energy_identity
theorem energy_identity {g : SmoothRiemannianMetric I M} {f u : C^∞⟮I, M; ℝ⟯}
    {lam : ℝ} (h : normalizedGradientRicciSoliton g f)
    (hi : Integrable (fun x => u x ^ 2 * Real.exp (-f x)) (riemannianVolumeMeasure I M g))
    (hu : ∀ x, weightedLaplacian g f u x = -lam * u x) :
    Integrable (fun x => energy g u x * Real.exp (-f x)) (riemannianVolumeMeasure I M g) ∧
      (∫ x, energy g u x * Real.exp (-f x) ∂riemannianVolumeMeasure I M g) =
        lam * ∫ x, u x ^ 2 * Real.exp (-f x) ∂riemannianVolumeMeasure I M g := by
  simp only [sq] at hi ⊢
  refine balance h (u * u) (D := fun x => energy g u x) (b := lam) hi
    (fun x => normGradSqFun_nonneg g u x) ?_
  intro x
  rw [weightedLaplacian_mul, hu]
  change _ = g.inner x (gradFun g u x) (gradFun g u x) - lam * (u x * u x)
  ring
-- END SUPPORT energy_identity

/-- The second application gives both Hessian integrability and the exact identity. -/
-- BEGIN SUPPORT integrated_bochner
theorem integrated_bochner {g : SmoothRiemannianMetric I M} {f u : C^∞⟮I, M; ℝ⟯}
    {lam : ℝ} (h : normalizedGradientRicciSoliton g f)
    (hi : Integrable (fun x => u x ^ 2 * Real.exp (-f x)) (riemannianVolumeMeasure I M g))
    (hu : ∀ x, weightedLaplacian g f u x = -lam * u x) :
    Integrable (fun x => hessianSq g u x * Real.exp (-f x)) (riemannianVolumeMeasure I M g) ∧
      (∫ x, hessianSq g u x * Real.exp (-f x) ∂riemannianVolumeMeasure I M g) =
        (lam - 1 / 2) * ∫ x, energy g u x * Real.exp (-f x) ∂riemannianVolumeMeasure I M g := by
  exact balance h (energy g u) (energy_identity h hi hu).1
    (fun x => frobeniusSq_grad_vector_nonneg g _ x) (eigen_bochner h.2.1 hu)
-- END SUPPORT integrated_bochner

private local instance once : IsManifold I 1 M :=
  IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] in
private lemma positive_somewhere (g : SmoothRiemannianMetric I M) {u : C^∞⟮I, M; ℝ⟯}
    (hn : ∃ p q, u p ≠ u q) : ∃ p, 0 < energy g u p := by
  by_contra! hz
  have hd : ∀ x, mfderiv I 𝓘(ℝ) u x = 0 := fun x =>
    normGradSqFun_eq_zero_iff.mp (le_antisymm (hz x) (normGradSqFun_nonneg g u x))
  have hc := isLocallyConstant_of_mfderiv_eq_zero (u.contMDiff.mdifferentiable (by simp)) hd
  obtain ⟨p, q, hpq⟩ := hn
  exact hpq (hc.apply_eq_of_preconnectedSpace p q)

/-- Sharp bound for nonconstant smooth weighted L² eigenfunctions. Equality is
equivalent to parallelism of the gradient on the original manifold. -/
-- BEGIN SUPPORT rigidity
theorem rigidity {g : SmoothRiemannianMetric I M} {f u : C^∞⟮I, M; ℝ⟯}
    {lam : ℝ} (h : normalizedGradientRicciSoliton g f)
    (hi : Integrable (fun x => u x ^ 2 * Real.exp (-f x)) (riemannianVolumeMeasure I M g))
    (hu : ∀ x, weightedLaplacian g f u x = -lam * u x)
    (hn : ∃ p q, u p ≠ u q) :
    1 / 2 ≤ lam ∧ (lam = 1 / 2 ↔
      ∀ x, ∀ v : TangentSpace I x, LeviCivita g (gradG g u) x v = 0) := by
  let μ := riemannianVolumeMeasure I M g
  let _ : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  let d := fun x => hessianSq g u x * Real.exp (-f x)
  let E₀ := ∫ x, energy g u x * Real.exp (-f x) ∂μ
  have ep : 0 < E₀ := by
    obtain ⟨p, hp⟩ := positive_somewhere g hn
    exact integral_pos_of_integrable_nonneg_nonzero
      ((energy g u).contMDiff.continuous.mul (weight_cont f)) (energy_identity h hi hu).1
      (fun x => mul_nonneg (normGradSqFun_nonneg g u x) (Real.exp_pos _).le)
      (mul_pos hp (Real.exp_pos _)).ne'
  have hd : 0 ≤ d := fun x =>
    mul_nonneg (frobeniusSq_grad_vector_nonneg g _ x) (Real.exp_pos _).le
  obtain ⟨hdint, heq⟩ := integrated_bochner h hi hu
  change (∫ x, d x ∂μ) = (lam - 1 / 2) * E₀ at heq
  have hpos : 0 ≤ (lam - 1 / 2) * E₀ := heq ▸ integral_nonneg hd
  refine ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_left hpos ep), ?_⟩
  constructor
  · intro he x
    rw [← hessian_zero]
    by_contra hne
    have hc : Continuous d := by
      have eq : hessianSq g u = fun y =>
          weightedLaplacian g f (energy g u) y / 2 + (lam - 1 / 2) * energy g u y :=
        funext fun y => by rw [eigen_bochner h.2.1 hu, sub_add_cancel]
      unfold d
      rw [eq]
      exact (((weightedLaplacian_contMDiff g f (energy g u)).continuous.div_const _).add
        (continuous_const.mul (energy g u).contMDiff.continuous)).mul (weight_cont f)
    have hp := integral_pos_of_integrable_nonneg_nonzero (μ := μ) (x := x) hc hdint hd
      (mul_ne_zero hne (Real.exp_ne_zero _))
    rw [heq, he, sub_self, zero_mul] at hp
    exact lt_irrefl _ hp
  · intro hp
    have hz : d = 0 := funext fun x => by
      dsimp only [d]
      rw [(hessian_zero g u x).mpr (hp x), zero_mul]
      rfl
    simp only [hz, Pi.zero_apply, integral_zero] at heq
    exact sub_eq_zero.mp ((mul_eq_zero.mp heq.symm).resolve_right ep.ne')
-- END SUPPORT rigidity

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
/-- The squared length of a parallel gradient is constant. -/
-- BEGIN SUPPORT constant_energy
theorem constant_energy (g : SmoothRiemannianMetric I M) (u : C^∞⟮I, M; ℝ⟯)
    (hp : ∀ x, ∀ v : TangentSpace I x, LeviCivita g (gradG g u) x v = 0) (x y : M) :
    energy g u x = energy g u y := by
  have hd (z : M) : mfderiv I 𝓘(ℝ) (energy g u) z = 0 := by
    ext v
    have h := Connection.mvfderiv_inner_self g
      (gradFun_contMDiff_total_section g u.contMDiff) z v
    change mvfderiv (I := I) (energy g u) z v =
      2 * g.inner z (LeviCivita g (gradG g u) z v) (gradFun g u z) at h
    rw [hp, map_zero, zero_apply, mul_zero, mvfderiv_real_eq_mfderiv] at h
    exact h
  exact (isLocallyConstant_of_mfderiv_eq_zero
    ((energy g u).contMDiff.mdifferentiable (by simp)) hd).apply_eq_of_preconnectedSpace x y
-- END SUPPORT constant_energy

omit [ConnectedSpace M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] in
/-- The parallel gradient has zero divergence. Thus the eigenfunction determines
the center of the Gaussian coordinate. -/
-- BEGIN SUPPORT center
theorem center (g : SmoothRiemannianMetric I M) (f u : C^∞⟮I, M; ℝ⟯)
    (hp : ∀ x, ∀ v : TangentSpace I x, LeviCivita g (gradG g u) x v = 0)
    (hu : ∀ x, weightedLaplacian g f u x = -(1 / 2) * u x) (x : M) :
    g.inner x (gradFun g f x) (gradFun g u x) = u x / 2 := by
  have hz : ΔG g u x = 0 := by
    rw [Δ_g_def, ← divergence_levi_eq, divergence_eq]
    have he : LeviCivita g (gradG g u).toFun x = 0 := ContinuousLinearMap.ext (hp x)
    rw [he]
    exact map_zero _
  have he := hu x
  rw [weightedLaplacian_apply, hz] at he
  linarith
-- END SUPPORT center

/-- Normalize by one positive constant. There is no additive translation of u. -/
-- BEGIN SUPPORT unit_height
theorem unit_height {g : SmoothRiemannianMetric I M} {f u : C^∞⟮I, M; ℝ⟯}
    (h : normalizedGradientRicciSoliton g f)
    (hi : Integrable (fun x => u x ^ 2 * Real.exp (-f x)) (riemannianVolumeMeasure I M g))
    (hu : ∀ x, weightedLaplacian g f u x = -(1 / 2) * u x)
    (hn : ∃ p q, u p ≠ u q) :
    ∃ a : ℝ, 0 < a ∧
      let s := a • u
      (∀ x, energy g s x = 1) ∧
      (∀ x, ∀ v : TangentSpace I x, LeviCivita g (gradG g s) x v = 0) ∧
      (∀ x, g.inner x (gradFun g f x) (gradFun g s x) = s x / 2) := by
  have hp := (rigidity h hi hu hn).2.mp rfl
  obtain ⟨p, he⟩ := positive_somewhere g hn
  let a := (Real.sqrt (energy g u p))⁻¹
  have ha := Real.sqrt_pos_of_pos he
  let s := a • u
  have hg : (fun x => gradFun g s x) = a • fun x => gradFun g u x := by
    funext x
    exact Operator.gradFun_const_smul g a ((u.contMDiff x).mdifferentiableAt (by simp))
  have hpar (x : M) (v : TangentSpace I x) : LeviCivita g (gradG g s) x v = 0 := by
    change LeviCivita g (fun y => gradFun g s y) x v = 0
    rw [hg, (LeviCivita g).isCovariantDerivativeOnUniv.smul_const a
      ((gradFun_contMDiff_total_section g u.contMDiff x).mdifferentiableAt (by simp))]
    change a • LeviCivita g (gradG g u) x v = 0
    rw [hp, smul_zero]
  refine ⟨a, inv_pos.mpr ha, ?_, hpar, center g f s hpar ?_⟩
  · intro x
    have hs : energy g s x = a * (a * energy g u x) := by
      change g.inner x (gradFun g s x) (gradFun g s x) = _
      rw [congrFun hg x]
      simp only [Pi.smul_apply, map_smul, smul_apply, smul_eq_mul]
      rfl
    rw [hs, constant_energy g u hp x p, ← mul_assoc, ← sq]
    unfold a
    rw [inv_pow, Real.sq_sqrt he.le, inv_mul_cancel₀ he.ne']
  · intro x
    dsimp only [s]
    rw [weightedLaplacian_const_smul, hu]
    change _ = -(1 / 2) * (a * u x)
    ring
-- END SUPPORT unit_height

open DifferentialGeometry.Analysis.ODE

omit [I.Boundaryless] [T2Space M] [ConnectedSpace M] [SigmaCompactSpace M]
  [NeZero (Module.finrank ℝ E)] in
/-- Read off the potential along an orbit starting at the zero level. -/
-- BEGIN SUPPORT gaussian_along
theorem gaussian_along (g : SmoothRiemannianMetric I M)
    (f s : C^∞⟮I, M; ℝ⟯) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hc : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ X)
    (hs : ∀ x, ∀ v : TangentSpace I x, mvfderiv (I := I) s x v = g.inner x (X x) v)
    (hx : ∀ x, g.inner x (X x) (X x) = 1)
    (hf : ∀ x, g.inner x (gradFun g f x) (X x) = s x / 2)
    (y : M) (hy : s y = 0) (t : ℝ) :
    f (curveAt X hc y t) = f y + t ^ 2 / 4 := by
  let γ : ℝ → M := curveAt X hc y
  have hg : IsMIntegralCurve γ X := curveAt_integralCurve X hc y
  have hr (r : ℝ) : HasDerivAt (fun z => f (γ z)) (r / 2) r := by
    have hd := Analysis.Calculus.hasDerivAt_comp_mfderiv_along I (f : M → ℝ) γ r
      ((f.contMDiff (γ r)).mdifferentiableAt (by simp)) (hg r).mdifferentiableAt
    have hv : mfderiv 𝓘(ℝ) I γ r (Analysis.Calculus.realTangentOne r) = X (γ r) := by
      rw [(hg r).mfderiv]
      exact one_smul ℝ (X (γ r))
    apply hd.congr_deriv
    rw [hv]
    change mfderiv I 𝓘(ℝ) f (γ r) (X (γ r)) = _
    rw [← inner_gradFun, hf]
    dsimp only [γ]
    rw [globalIntegralCurve_potential_eq_add g X hc s s.contMDiff hs hx, hy, zero_add]
  let P : ℝ → ℝ := fun z => f (γ z) - z ^ 2 / 4
  have hP (z : ℝ) : HasDerivAt P 0 z := by
    have hq : HasDerivAt (fun r : ℝ => r ^ 2 / 4) (z / 2) z := by
      convert ((hasDerivAt_id' z).pow 2).div_const 4 using 1
      ring
    have hz := (hr z).sub hq
    rw [sub_self] at hz
    exact hz
  have he := is_const_of_deriv_eq_zero (fun z => (hP z).differentiableAt)
    (fun z => (hP z).deriv) t 0
  dsimp only [P, γ] at he
  rw [curveAt_zero] at he
  linarith
-- END SUPPORT gaussian_along

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]
  [ConnectedSpace M] in
private lemma cut_slope (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    {t : ℝ} (ht : 0 < t) (x : M) :
    g.inner x (gradFun g f x) (gradFun g (cut f t) x) ≤ 0 := by
  have hd : Antitone profile := fun a b hab =>
    Real.smoothTransition.monotone (sub_le_sub_left hab 2)
  have hc := gradientFun_comp g (profile_smooth.differentiable (by simp) (t⁻¹ * f x))
    (((t⁻¹ • f : C^∞⟮I, M; ℝ⟯).contMDiff x).mdifferentiableAt (by simp))
  rw [Connection.gradient_eq_gradFun, Connection.gradient_eq_gradFun] at hc
  have he : gradFun g (cut f t) x =
      deriv profile (t⁻¹ * f x) • (t⁻¹ • gradFun g f x) :=
    hc.trans (congrArg (fun z => deriv profile (t⁻¹ * f x) • z)
      (Operator.gradFun_const_smul g _ ((f.contMDiff x).mdifferentiableAt (by simp))))
  rw [he, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  exact mul_nonpos_of_nonpos_of_nonneg hd.deriv_nonpos
    (mul_nonneg (by positivity) (normGradSqFun_nonneg g f x))

private lemma cut_sign {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (h : normalizedGradientRicciSoliton g f) {t : ℝ} (ht : 0 < t) :
    0 ≤ ∫ x, cut f t x * weightedLaplacian g f f x * Real.exp (-f x)
      ∂riemannianVolumeMeasure I M g := by
  have hc := cut_support (normalizedGradientRicciSoliton_potential_isProperMap h)
    (normalizedGradientRicciSoliton_potential_nonneg h) ht
  rw [green g f _ _ hc, integral_mul_weightedLaplacian_eq_neg_integral_inner_grad g f f _ hc]
  exact neg_nonneg.mpr (integral_nonpos fun x =>
    mul_nonpos_of_nonpos_of_nonneg (cut_slope g f ht x) (Real.exp_pos _).le)

/-- A single compact core controls the total weighted mass and first moment. -/
-- BEGIN SUPPORT first_moment
theorem first_moment {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (h : normalizedGradientRicciSoliton g f) :
    Integrable (fun x => (1 + f x) * Real.exp (-f x)) (riemannianVolumeMeasure I M g) := by
  let μ := riemannianVolumeMeasure I M g
  let n : ℝ := Module.finrank ℝ E
  let A := n + 1
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have ha : 0 < A := by dsimp only [A]; positivity
  let w := fun x => (1 + f x) * Real.exp (-f x)
  let d := fun x => A * Real.exp (-f x)
  have hf := normalizedGradientRicciSoliton_potential_nonneg h
  have hp := normalizedGradientRicciSoliton_potential_isProperMap h
  have hw : Continuous w := (continuous_const.add f.contMDiff.continuous).mul (weight_cont f)
  have hw0 (x : M) : 0 ≤ w x := mul_nonneg (by linarith [hf x]) (Real.exp_pos _).le
  have hi := compact_mul g (cut f A) (cut_support hp hf ha)
    (show Continuous d from continuous_const.mul (weight_cont f))
  let S := fun t : ℝ => {x | f x ≤ t}
  have hs : ∀ t, MeasurableSet (S t) :=
    fun _ => measurableSet_le f.contMDiff.continuous.measurable measurable_const
  have hcov : AECover μ atTop S := ⟨ae_of_all _ fun x => eventually_ge_atTop (f x), hs⟩
  have hr (t : ℝ) : IntegrableOn w (S t) μ := by
    let r := max t 1
    have hpos : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hi' := compact_mul g _ (cut_support hp hf hpos) hw
    apply hi'.integrableOn.congr_fun _ (hs t)
    intro x hx
    have he : cut f r x = 1 := profile_one
      ((inv_mul_le_iff₀ hpos).mpr (by
        simpa only [mul_one] using (show f x ≤ t from hx).trans (le_max_left t 1)))
    dsimp only
    rw [he, one_mul]
  apply hcov.integrable_of_integral_bounded_of_nonneg_ae
    (∫ x, cut f A x * d x ∂μ) hr (ae_of_all _ hw0)
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hc := cut_support hp hf ht
  have ht' := compact_mul g (cut f t) hc hw
  let L := fun x => cut f t x * weightedLaplacian g f f x * Real.exp (-f x)
  have hl : Integrable L μ := by
    simp only [L, mul_assoc]
    exact compact_mul g _ hc ((weightedLaplacian_contMDiff g f f).continuous.mul (weight_cont f))
  have bound (x : M) : cut f t x * w x + 2 * L x ≤ cut f A x * d x := by
    have h0 : 0 ≤ cut f t x := profile_nonneg _
    have h1 : cut f t x ≤ 1 := profile_le _
    have hb : cut f t x * (A - f x) ≤ cut f A x * A := by
      by_cases hx : f x ≤ A
      · have hk : cut f A x = 1 := profile_one ((inv_mul_le_iff₀ ha).mpr (by simpa using hx))
        rw [hk, one_mul]
        exact (mul_le_of_le_one_left (sub_nonneg.mpr hx) h1).trans (sub_le_self _ (hf x))
      · exact (mul_nonpos_of_nonneg_of_nonpos h0 (sub_nonpos.mpr (le_of_not_ge hx))).trans
          (mul_nonneg (profile_nonneg _) ha.le)
    dsimp only [w, L, d]
    rw [normalizedGradientRicciSoliton_weightedLaplacian_potential h]
    dsimp only [A, n] at *
    linarith only [mul_le_mul_of_nonneg_right hb (Real.exp_pos (-f x)).le]
  have hle := integral_mono (ht'.add (hl.const_mul 2)) hi bound
  simp only [Pi.add_apply] at hle
  rw [integral_add ht' (hl.const_mul 2), integral_const_mul] at hle
  have hnn : 0 ≤ ∫ x, L x ∂μ := cut_sign h ht
  refine (setIntegral_mono_on (hr t) ht'.integrableOn (hs t) ?_).trans
    ((setIntegral_le_integral ht' (ae_of_all _ fun x =>
      mul_nonneg (profile_nonneg _) (hw0 x))).trans ?_)
  · intro x hx
    have hk : cut f t x = 1 := profile_one
      ((inv_mul_le_iff₀ ht).mpr (by simpa using (show f x ≤ t from hx)))
    rw [hk, one_mul]
  · exact le_trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) hnn)) hle
-- END SUPPORT first_moment

/-- Integrate a drift equation whose gradient is a multiple of the gradient of
the potential. Only this multiple and the signed input need an integrable
majorant. In particular this gains one power of the potential at a time. -/
-- BEGIN SUPPORT potential_test
theorem potential_test {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (h : normalizedGradientRicciSoliton g f) (v : C^∞⟮I, M; ℝ⟯)
    {a b D : M → ℝ}
    (ha : Integrable (fun x => a x * Real.exp (-f x)) (riemannianVolumeMeasure I M g))
    (hb : Integrable (fun x => b x * Real.exp (-f x)) (riemannianVolumeMeasure I M g))
    (hc : Continuous D) (hn : ∀ x, 0 ≤ D x)
    (hg : ∀ x, gradFun g v x = a x • gradFun g f x)
    (he : ∀ x, weightedLaplacian g f v x = b x - D x) :
    Integrable (fun x => D x * Real.exp (-f x)) (riemannianVolumeMeasure I M g) ∧
      (∫ x, D x * Real.exp (-f x) ∂riemannianVolumeMeasure I M g) =
        ∫ x, b x * Real.exp (-f x) ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let z (t : ℝ) (x : M) := g.inner x (gradFun g f x) (gradFun g (cut f t) x)
  have hz (t : ℝ) : Continuous (z t) :=
    (contMDiff_g_inner_of_smooth_sections g (gradG g f) (gradG g (cut f t))).continuous
  have slope (t : ℝ) (x : M) :
      z t x = deriv profile (t⁻¹ * f x) * (t⁻¹ * normGradSqFun g f x) := by
    have e := gradientFun_comp g (profile_smooth.differentiable (by simp) (t⁻¹ * f x))
      (((t⁻¹ • f : C^∞⟮I, M; ℝ⟯).contMDiff x).mdifferentiableAt (by simp))
    rw [Connection.gradient_eq_gradFun, Connection.gradient_eq_gradFun] at e
    have d : gradFun g (cut f t) x =
        deriv profile (t⁻¹ * f x) • (t⁻¹ • gradFun g f x) :=
      e.trans (congrArg (fun w => deriv profile (t⁻¹ * f x) • w)
        (Operator.gradFun_const_smul g _ ((f.contMDiff x).mdifferentiableAt (by simp))))
    unfold z
    rw [d, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rfl
  obtain ⟨C, hC, bound⟩ := double_bound
  have hzlim := plateau_limit ha z hz (C * 2) 0 (fun t ht x => by
    have ht' : 0 < t := by linarith
    have hx := normalizedGradientRicciSoliton_potential_nonneg h x
    rw [slope]
    by_cases hs : t⁻¹ * f x ≤ 2
    · have hy : normGradSqFun g f x ≤ f x := by
        rw [normGradSqFun_def, ← normalizedGradientRicciSoliton_potential_equation h x]
        exact le_add_of_nonneg_left (normalizedGradientRicciSoliton_scalar_nonneg h x)
      have h0 := normGradSqFun_nonneg g f x
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ t⁻¹ * normGradSqFun g f x)]
      exact mul_le_mul (bound _ ⟨by positivity, hs⟩).1
        ((mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ t⁻¹)).trans hs)
        (by positivity) hC
    · have hf : profile =ᶠ[𝓝 (t⁻¹ * f x)] fun _ => (0 : ℝ) :=
        (lt_mem_nhds (lt_of_not_ge hs)).mono fun _ h => profile_zero (le_of_lt h)
      rw [(flat hf).1, zero_mul, abs_zero]
      positivity) (fun x => by
        filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (f x)] with t ht hx
        have hs : t⁻¹ * f x < 1 := (inv_mul_lt_iff₀ ht).mpr (by simpa using hx)
        have hf : profile =ᶠ[𝓝 (t⁻¹ * f x)] fun _ => (1 : ℝ) :=
          (gt_mem_nhds hs).mono fun _ h => profile_one (le_of_lt h)
        rw [slope, (flat hf).1, zero_mul])
  have hblim := plateau_limit hb (fun t x => cut f t x)
    (fun t => (cut f t).contMDiff.continuous) 1 1
    (fun _ _ _ => (abs_of_nonneg (profile_nonneg _)).le.trans (profile_le _))
    (fun x => by
      filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (f x)] with t ht hx
      exact (cut_plateau g f x ht hx).1)
  rw [zero_mul] at hzlim
  rw [one_mul] at hblim
  refine exhaust h (hc.mul (weight_cont f)) (fun x => mul_nonneg (hn x) (Real.exp_pos _).le) _ ?_
  rw [← add_zero (∫ x, b x * Real.exp (-f x) ∂μ)]
  apply (hblim.add hzlim).congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hs := cut_support (normalizedGradientRicciSoliton_potential_isProperMap h)
    (normalizedGradientRicciSoliton_potential_nonneg h) ht
  have hi := compact_mul g _ hs (hc.mul (weight_cont f))
  have hL := compact_mul g _ hs
    ((weightedLaplacian_contMDiff g f v).continuous.mul (weight_cont f))
  have eq := green g f _ v hs
  rw [integral_mul_weightedLaplacian_eq_neg_integral_inner_grad g f v _ hs] at eq
  have hb' : (fun x => cut f t x * (b x * Real.exp (-f x))) =
      (fun x => cut f t x * (weightedLaplacian g f v x * Real.exp (-f x))) +
      (fun x => cut f t x * (D x * Real.exp (-f x))) := by
    funext x
    simp only [Pi.add_apply, he]
    ring
  simp only [Pi.mul_apply] at hi hL
  rw [hb', integral_add' hL hi]
  simp only [Pi.mul_apply, ← mul_assoc]
  rw [eq]
  have hz' (x : M) : g.inner x (gradFun g v x) (gradFun g (cut f t) x) =
      z t x * a x := by
    rw [hg, map_smul, smul_apply, smul_eq_mul, mul_comm]
  simp only [hz']
  ring
-- END SUPPORT potential_test

/-- Parallel gradients with the additive constant fixed by the potential.
On a normalized shrinker these are exactly the smooth weighted L² half modes. -/
def heights (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) :
    Submodule ℝ C^∞⟮I, M; ℝ⟯ where
  carrier := {u | (∀ x, ∀ v : TangentSpace I x, LeviCivita g (gradG g u) x v = 0) ∧
    ∀ x, g.inner x (gradFun g f x) (gradFun g u x) = u x / 2}
  zero_mem' := by
    have hzero : (fun x => gradFun g (0 : C^∞⟮I, M; ℝ⟯) x) = 0 :=
      funext fun x => Operator.gradFun_const g 0 x
    constructor
    · intro x v
      change LeviCivita g (fun y => gradFun g (0 : C^∞⟮I, M; ℝ⟯) y) x v = 0
      rw [hzero, (LeviCivita g).isCovariantDerivativeOnUniv.zero]
      rfl
    · intro x
      rw [congrFun hzero x]
      simp
  add_mem' := by
    intro u w hu hw
    have he : (fun x => gradFun g (u + w : C^∞⟮I, M; ℝ⟯) x) =
        (fun x => gradFun g u x) + fun x => gradFun g w x :=
      funext fun x => Operator.gradFun_add g ((u.contMDiff x).mdifferentiableAt (by simp))
        ((w.contMDiff x).mdifferentiableAt (by simp))
    constructor
    · intro x v
      change LeviCivita g (fun y => gradFun g (u + w : C^∞⟮I, M; ℝ⟯) y) x v = 0
      rw [he, (LeviCivita g).isCovariantDerivativeOnUniv.add
        ((gradFun_contMDiff_total_section g u.contMDiff x).mdifferentiableAt (by simp))
        ((gradFun_contMDiff_total_section g w.contMDiff x).mdifferentiableAt (by simp))]
      change LeviCivita g (gradG g u) x v + LeviCivita g (gradG g w) x v = 0
      rw [hu.1, hw.1, zero_add]
    · intro x
      rw [congrFun he x, Pi.add_apply, map_add, hu.2 x, hw.2 x]
      change _ = (u x + w x) / 2
      ring
  smul_mem' := by
    intro a u hu
    have he : (fun x => gradFun g (a • u : C^∞⟮I, M; ℝ⟯) x) = a • fun x => gradFun g u x :=
      funext fun x => Operator.gradFun_const_smul g a ((u.contMDiff x).mdifferentiableAt (by simp))
    constructor
    · intro x v
      change LeviCivita g (fun y => gradFun g (a • u : C^∞⟮I, M; ℝ⟯) y) x v = 0
      rw [he, (LeviCivita g).isCovariantDerivativeOnUniv.smul_const a
        ((gradFun_contMDiff_total_section g u.contMDiff x).mdifferentiableAt (by simp))]
      change a • LeviCivita g (gradG g u) x v = 0
      rw [hu.1, smul_zero]
    · intro x
      rw [congrFun he x, Pi.smul_apply, map_smul, hu.2 x, smul_eq_mul]
      change _ = a * u x / 2
      ring

omit [ConnectedSpace M] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] in
private lemma height_data {g : SmoothRiemannianMetric I M} {f u : C^∞⟮I, M; ℝ⟯}
    (h : u ∈ heights g f) :
    (∀ x, ∀ v : TangentSpace I x, LeviCivita g (gradG g u) x v = 0) ∧
    ∀ x, g.inner x (gradFun g f x) (gradFun g u x) = u x / 2 := h

/-- The geometric space is exactly the smooth weighted L² eigenspace, including zero. -/
-- BEGIN SUPPORT height_iff
theorem height_iff {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (h : normalizedGradientRicciSoliton g f) (u : C^∞⟮I, M; ℝ⟯) :
    u ∈ heights g f ↔
      Integrable (fun x => u x ^ 2 * Real.exp (-f x)) (riemannianVolumeMeasure I M g) ∧
      ∀ x, weightedLaplacian g f u x = -(1 / 2) * u x := by
  constructor
  · intro hmem
    obtain ⟨hp, hc⟩ := height_data hmem
    obtain ⟨p⟩ := (inferInstance : Nonempty M)
    constructor
    · have hdom := (first_moment h).const_mul (4 * energy g u p)
      apply hdom.mono'
        (((u.contMDiff.continuous.pow 2).mul (weight_cont f)).aestronglyMeasurable)
      refine ae_of_all _ fun x => ?_
      change ‖u x ^ 2 * Real.exp (-f x)‖ ≤ 4 * energy g u p * ((1 + f x) * Real.exp (-f x))
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le), ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      have hcs := SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq g x
        (gradFun g f x) (gradFun g u x)
      rw [hc] at hcs
      change (u x / 2) ^ 2 ≤ normGradSqFun g f x * energy g u x at hcs
      have hy : normGradSqFun g f x ≤ f x := by
        rw [normGradSqFun_def, ← normalizedGradientRicciSoliton_potential_equation h x]
        exact le_add_of_nonneg_left (normalizedGradientRicciSoliton_scalar_nonneg h x)
      have he : 0 ≤ energy g u x := normGradSqFun_nonneg g u x
      rw [constant_energy g u hp p x]
      nlinarith [mul_le_mul_of_nonneg_right hy he]
    · intro x
      have hz : ΔG g u x = 0 := by
        rw [Δ_g_def, ← divergence_levi_eq, divergence_eq]
        have he : LeviCivita g (gradG g u).toFun x = 0 := ContinuousLinearMap.ext (hp x)
        rw [he]
        exact map_zero _
      rw [weightedLaplacian_apply, hz, hc]
      ring
  · rintro ⟨hi, hu⟩
    by_cases hn : ∃ p q, u p ≠ u q
    · have hp := (rigidity h hi hu hn).2.mp rfl
      exact ⟨hp, center g f u hp hu⟩
    push Not at hn
    obtain ⟨p⟩ := (inferInstance : Nonempty M)
    have he : u = ContMDiffMap.const (I := I) (I' := 𝓘(ℝ)) (M := M) (u p) := by
      ext x
      exact hn x p
    have hz : u = 0 := by
      ext x
      have h0 := hu x
      rw [he, weightedLaplacian_const] at h0
      change (0 : ℝ) = -(1 / 2) * u p at h0
      change u x = 0
      rw [hn x p]
      linarith
    rw [hz]
    exact Submodule.zero_mem _

-- END SUPPORT height_iff

/-- Evaluation of the gradient at one point on the space of heights. -/
def evaluation (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (p : M) :
    heights g f →ₗ[ℝ] TangentSpace I p where
  toFun u := gradFun g (u.val : M → ℝ) p
  map_add' u v := Operator.gradFun_add g ((u.val.contMDiff p).mdifferentiableAt (by simp))
    ((v.val.contMDiff p).mdifferentiableAt (by simp))
  map_smul' c u := Operator.gradFun_const_smul g c ((u.val.contMDiff p).mdifferentiableAt (by simp))

omit [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] in
/-- The value of one gradient determines the entire centered height. -/
-- BEGIN SUPPORT injective
theorem injective (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (p : M) :
    Function.Injective (evaluation g f p) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u h
  change gradFun g u.val p = 0 at h
  obtain ⟨hp, hc⟩ := height_data u.property
  have hz : energy g u.val p = 0 := by
    change g.inner p (gradFun g u.val p) (gradFun g u.val p) = 0
    rw [h, map_zero]
  apply Subtype.ext
  ext x
  have hg : gradFun g u.val x = 0 :=
    gradFun_eq_zero_of_mfderiv_eq_zero g u.val (normGradSqFun_eq_zero_iff.mp
      ((constant_energy g u.val hp x p).trans hz))
  have he := hc x
  rw [hg, map_zero] at he
  change u.val x = 0
  linarith
-- END SUPPORT injective

omit [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] in
/-- The half eigenspace is finite dimensional and has dimension at most n. -/
-- BEGIN SUPPORT multiplicity
theorem multiplicity (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) :
    FiniteDimensional ℝ (heights g f) ∧
      Module.finrank ℝ (heights g f) ≤ Module.finrank ℝ E := by
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  exact ⟨FiniteDimensional.of_injective (evaluation g f p) (injective g f p),
    LinearMap.finrank_le_finrank_of_injective (injective g f p)⟩
-- END SUPPORT multiplicity

omit [ConnectedSpace M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] in
/-- A tensor test for the height equations, convenient for isometries and products. -/
-- BEGIN SUPPORT height_test
theorem height_test (g : SmoothRiemannianMetric I M) (f u : C^∞⟮I, M; ℝ⟯) :
    u ∈ heights g f ↔
      (∀ x, ∀ v w : TangentSpace I x, hessFun g u x v w = 0) ∧
      ∀ x, g.inner x (gradFun g f x) (gradFun g u x) = u x / 2 := by
  constructor
  · intro hu
    obtain ⟨hp, hc⟩ := height_data hu
    refine ⟨?_, hc⟩
    intro x v w
    rw [hessFun_eq_cov_local g isOpen_univ u.contMDiff.contMDiffOn (mem_univ x)]
    change g.inner x (LeviCivita g (gradG g u) x v) w = _
    rw [hp, map_zero, zero_apply]
  · rintro ⟨hp, hc⟩
    refine ⟨?_, hc⟩
    intro x v
    by_contra h
    have hz := hp x v (LeviCivita g (gradG g u) x v)
    rw [hessFun_eq_cov_local g isOpen_univ u.contMDiff.contMDiffOn (mem_univ x)] at hz
    exact (g.pos x _ h).ne' hz
-- END SUPPORT height_test

omit [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] in
/-- Inner products of height gradients can be computed at any single point. -/
-- BEGIN SUPPORT pairing
theorem pairing {g : SmoothRiemannianMetric I M} {f u v : C^∞⟮I, M; ℝ⟯}
    (hu : u ∈ heights g f) (hv : v ∈ heights g f) (x y : M) :
    g.inner x (gradFun g u x) (gradFun g v x) =
      g.inner y (gradFun g u y) (gradFun g v y) := by
  let w (z : M) := g.inner z (gradFun g u z) (gradFun g v z)
  have hw : ContMDiff I 𝓘(ℝ) ∞ w :=
    contMDiff_g_inner_of_smooth_sections g (gradG g u) (gradG g v)
  have hd (z : M) : mfderiv I 𝓘(ℝ) w z = 0 := by
    ext a
    have he := drift_derivative g u v z a
    rw [((height_test g f u).mp hu).1, ((height_test g f v).mp hv).1, add_zero,
      inner_gradFun_right] at he
    exact he
  exact (isLocallyConstant_of_mfderiv_eq_zero (hw.mdifferentiable (by simp)) hd
    ).apply_eq_of_preconnectedSpace x y
-- END SUPPORT pairing

end Basics

section Maps
open DifferentialGeometry.Geometry.Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]

/-- Isometries transport heights when they also transport the potential. -/
-- BEGIN SUPPORT pull_height
theorem pull_height {g : SmoothRiemannianMetric I M} {k : SmoothRiemannianMetric J N}
    {f u : C^∞⟮I, M; ℝ⟯} {ψ : C^∞⟮J, N; ℝ⟯} (F : N ≃ₘ⟮J, I⟯ M)
    (hg : Diffeomorph.pullbackMetricCross g F = k) (hf : ∀ y, f (F y) = ψ y)
    (hu : u ∈ heights g f) : u.comp F.toContMDiffMap ∈ heights k ψ := by
  have hψ : ψ = f.comp F.toContMDiffMap := by ext y; exact (hf y).symm
  rw [← hg, hψ, height_test]
  obtain ⟨hh, hc⟩ := (height_test g f u).mp hu
  constructor
  · intro y v w
    rw [hessFun_pullbackCross, hh]
  · intro y
    have hd (v : C^∞⟮I, M; ℝ⟯) :
        mfderiv J I F y (gradFun (Diffeomorph.pullbackMetricCross g F)
          (v.comp F.toContMDiffMap) y) = gradFun g v (F y) := by
      have hgrad := gradientFun_pullbackCross g F (v : M → ℝ) y
        ((v.contMDiff (F y)).mdifferentiableAt (by simp))
      rw [Connection.gradient_eq_gradFun, Connection.gradient_eq_gradFun] at hgrad
      change gradFun _ (v.comp F.toContMDiffMap) y = _ at hgrad
      rw [hgrad, ← F.mfderivToContinuousLinearEquiv_coe (by simp)]
      exact ContinuousLinearEquiv.apply_symm_apply _ _
    rw [Diffeomorph.pullbackMetricCross_inner, hd, hd]
    exact hc _

-- END SUPPORT pull_height

omit [I.Boundaryless] in
private lemma along_line (g : SmoothRiemannianMetric I M)
    (v : C^∞⟮I.prod 𝓘(ℝ), M × ℝ; ℝ⟯) (x : M) (t : ℝ) :
    HasDerivAt (fun r => v (x, r))
      ((cylinderMetric g).inner (x, t) (gradFun (cylinderMetric g) v (x, t))
        (gradFun (cylinderMetric g) Prod.snd (x, t))) t := by
  have hd : MDifferentiableAt 𝓘(ℝ) (I.prod 𝓘(ℝ)) (fun r => (x, r)) t :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have h := Analysis.Calculus.hasDerivAt_comp_mfderiv_along (I.prod 𝓘(ℝ)) (v : M × ℝ → ℝ)
    (fun r => (x, r)) t ((v.contMDiff (x, t)).mdifferentiableAt (by simp)) hd
  apply h.congr_deriv
  rw [inner_gradFun, gradFun_height_eq_cylinderAxis, mfderiv_prod_right]
  rfl

/-- In the product potential, the actual real coordinate is a centered height. -/
-- BEGIN SUPPORT vertical
theorem vertical (k : SmoothRiemannianMetric I M) (ψ : C^∞⟮I, M; ℝ⟯)
    (f : C^∞⟮I.prod 𝓘(ℝ), M × ℝ; ℝ⟯) (hf : ∀ y t, f (y, t) = ψ y + t ^ 2 / 4) :
    (⟨Prod.snd, contMDiff_snd⟩ : C^∞⟮I.prod 𝓘(ℝ), M × ℝ; ℝ⟯) ∈
      heights (k.prod (euclideanMetric (E := ℝ))) f := by
  apply (height_test (k.prod (euclideanMetric (E := ℝ))) f _).mpr
  refine ⟨hessFun_height_cylinderMetric k, ?_⟩
  rintro ⟨y, t⟩
  have hs := along_line k f y t
  have hd : HasDerivAt (fun r : ℝ => f (y, r)) (t / 2) t := by
    simp only [hf]
    convert (((hasDerivAt_id' t).pow 2).div_const 4).const_add (ψ y) using 1
    ring
  exact hs.unique hd
-- END SUPPORT vertical

/-- Extend a function constantly along the line. -/
def horizontal (u : C^∞⟮I, M; ℝ⟯) : C^∞⟮I.prod 𝓘(ℝ), M × ℝ; ℝ⟯ :=
  ⟨fun x => u x.1, u.contMDiff.comp contMDiff_fst⟩

/-- Heights constant on the lines are exactly heights of the other factor. -/
-- BEGIN SUPPORT horizontal_iff
theorem horizontal_iff (k : SmoothRiemannianMetric I M) (ψ v : C^∞⟮I, M; ℝ⟯)
    (f : C^∞⟮I.prod 𝓘(ℝ), M × ℝ; ℝ⟯) (hf : ∀ y t, f (y, t) = ψ y + t ^ 2 / 4) :
    horizontal v ∈ heights (k.prod (euclideanMetric (E := ℝ))) f ↔
      v ∈ heights k ψ := by
  let l := euclideanMetric (E := ℝ)
  let q : C^∞⟮𝓘(ℝ), ℝ; ℝ⟯ := ⟨fun t => t ^ 2 / 4, by rw [contMDiff_iff_contDiff]; fun_prop⟩
  let z : C^∞⟮𝓘(ℝ), ℝ; ℝ⟯ := 0
  have hz : ∀ t, ∀ a b : TangentSpace 𝓘(ℝ) t, hessFun l z t a b = 0 :=
    ((height_test l q z).mp (Submodule.zero_mem _)).1
  have hv : (horizontal v : M × ℝ → ℝ) = fun p => v p.1 + z p.2 := by
    funext p
    exact (add_zero (v p.1)).symm
  have hf' : (f : M × ℝ → ℝ) = fun p => ψ p.1 + q p.2 := funext fun p => hf p.1 p.2
  have hh (p : M × ℝ) (a b : TangentSpace (I.prod 𝓘(ℝ)) p) :
      hessFun (k.prod l) (horizontal v) p a b = hessFun k v p.1 a.1 b.1 := by
    rw [hv, Operator.hessFun_prod k l v z]
    exact (congrArg (_ + ·) (hz p.2 a.2 b.2)).trans (add_zero _)
  have hd (p : M × ℝ) : (k.prod l).inner p
      (gradFun (k.prod l) f p) (gradFun (k.prod l) (horizontal v) p) =
      k.inner p.1 (gradFun k ψ p.1) (gradFun k v p.1) := by
    rw [hf', hv, Operator.gradFun_prod k l ψ q, Operator.gradFun_prod k l v z]
    have hzero : gradFun l z p.2 = 0 := Operator.gradFun_const l 0 p.2
    refine (k.prod_inner l p (gradFun k ψ p.1, gradFun l q p.2)
      (gradFun k v p.1, gradFun l z p.2)).trans ?_
    change k.inner p.1 (gradFun k ψ p.1) (gradFun k v p.1) +
      l.inner p.2 (gradFun l q p.2) (gradFun l z p.2) = _
    rw [hzero, map_zero, add_zero]
  rw [height_test, height_test]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · intro y a b
      exact (hh (y, 0) (a, 0) (b, 0)).symm.trans (h1 _ _ _)
    · intro y
      exact (hd (y, 0)).symm.trans (h2 _)
  · rintro ⟨h1, h2⟩
    exact ⟨fun p a b => (hh p a b).trans (h1 _ _ _), fun p => (hd p).trans (h2 _)⟩
-- END SUPPORT horizontal_iff

/-- A height on a Gaussian product has a single slope on every line. Its intercept
is a height on the residual shrinker. -/
-- BEGIN SUPPORT decompose
theorem decompose [ConnectedSpace M] (k : SmoothRiemannianMetric I M) (ψ : C^∞⟮I, M; ℝ⟯)
    (f v : C^∞⟮I.prod 𝓘(ℝ), M × ℝ; ℝ⟯) (hf : ∀ y t, f (y, t) = ψ y + t ^ 2 / 4)
    (hv : v ∈ heights (k.prod (euclideanMetric (E := ℝ))) f) :
    ∃ (w : heights k ψ) (c : ℝ), ∀ y t, v (y, t) = w.val y + c * t := by
  let z : C^∞⟮I.prod 𝓘(ℝ), M × ℝ; ℝ⟯ := ⟨Prod.snd, contMDiff_snd⟩
  have hz := vertical k ψ f hf
  let p := (Classical.arbitrary M, (0 : ℝ))
  let g := cylinderMetric k
  let c := g.inner p (gradFun g v p) (gradFun g z p)
  let w : C^∞⟮I, M; ℝ⟯ :=
    ⟨fun y => v (y, 0), v.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)⟩
  have he (y : M) (t : ℝ) : v (y, t) = w y + c * t := by
    have hd (r : ℝ) : HasDerivAt (fun a => v (y, a) - c * a) 0 r := by
      have h : HasDerivAt (fun a => v (y, a)) c r :=
        (along_line k v y r).congr_deriv (pairing hv hz (y, r) p)
      have h' := h.sub ((hasDerivAt_id' r).const_mul c)
      rw [mul_one, sub_self] at h'
      exact h'
    have h := is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt)
      (fun r => (hd r).deriv) t 0
    rw [mul_zero, sub_zero] at h
    exact sub_eq_iff_eq_add.mp h
  have hw : horizontal w = v - c • z := by
    ext ⟨y, t⟩
    change w y = v (y, t) - c * t
    rw [he, add_sub_cancel_right]
  refine ⟨⟨w, (horizontal_iff k ψ w f hf).mp ?_⟩, c, he⟩
  rw [hw]
  exact Submodule.sub_mem _ hv (Submodule.smul_mem _ c hz)
-- END SUPPORT decompose

/-- The direct sum is geometric. Its inverse reads off the restriction to the
zero slice and the common vertical slope. -/
-- BEGIN SUPPORT eigenspaces
theorem eigenspaces [ConnectedSpace N] {g : SmoothRiemannianMetric I M}
    {k : SmoothRiemannianMetric J N} {f : C^∞⟮I, M; ℝ⟯} {ψ : C^∞⟮J, N; ℝ⟯}
    (F : (N × ℝ) ≃ₘ⟮J.prod 𝓘(ℝ), I⟯ M)
    (hg : Diffeomorph.pullbackMetricCross g F = k.prod (euclideanMetric (E := ℝ)))
    (hf : ∀ y t, f (F (y, t)) = ψ y + t ^ 2 / 4) :
    ∃ e : (heights k ψ × ℝ) ≃ₗ[ℝ] heights g f,
      ∀ (w : heights k ψ) (c : ℝ) y t, (e (w, c)).val (F (y, t)) = w.val y + c * t := by
  let φ := f.comp F.toContMDiffMap
  have hφ : ∀ y t, φ (y, t) = ψ y + t ^ 2 / 4 := hf
  let z : C^∞⟮J.prod 𝓘(ℝ), N × ℝ; ℝ⟯ := ⟨Prod.snd, contMDiff_snd⟩
  let L : heights k ψ × ℝ →ₗ[ℝ] heights g f :=
    { toFun := fun w => ⟨(horizontal w.1.val + w.2 • z).comp F.symm.toContMDiffMap, by
        apply pull_height (f := φ) F.symm (Diffeomorph.pullbackMetricCross_symm_eq_iff.mp hg)
        · intro x
          exact congrArg f (F.apply_symm_apply x)
        · exact Submodule.add_mem _ ((horizontal_iff k ψ w.1.val φ hφ).mpr w.1.property)
            (Submodule.smul_mem _ w.2 (vertical k ψ φ hφ))⟩
      map_add' := by
        rintro ⟨u, a⟩ ⟨v, b⟩
        apply Subtype.ext
        ext x
        let p := F.symm x
        change u.val p.1 + v.val p.1 + (a + b) * p.2 =
          u.val p.1 + a * p.2 + (v.val p.1 + b * p.2)
        ring
      map_smul' := by
        rintro a ⟨u, b⟩
        apply Subtype.ext
        ext x
        let p := F.symm x
        change a * u.val p.1 + a * b * p.2 = a * (u.val p.1 + b * p.2)
        ring }
  have he (w : heights k ψ) (c : ℝ) (y : N) (t : ℝ) :
      (L (w, c)).val (F (y, t)) = w.val y + c * t := by
    change w.val (F.symm (F (y, t))).1 + c * (F.symm (F (y, t))).2 = _
    rw [F.symm_apply_apply]
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    rintro ⟨w, c⟩ h
    have hz (y : N) (t : ℝ) := he w c y t
    simp only [h] at hz
    have hw (y : N) : w.val y = 0 := by
      have ht : (0 : ℝ) = w.val y + c * 0 := hz y 0
      simpa using ht.symm
    apply Prod.ext
    · apply Subtype.ext
      ext y
      exact hw y
    · obtain ⟨y⟩ := (inferInstance : Nonempty N)
      have ht : (0 : ℝ) = w.val y + c * 1 := hz y 1
      simpa [hw] using ht.symm
  have hs : Function.Surjective L := by
    intro u
    obtain ⟨w, c, h⟩ := decompose k ψ φ _ hφ
      (pull_height F hg (ψ := φ) (fun _ => rfl) u.property)
    refine ⟨(w, c), Subtype.ext ?_⟩
    ext x
    obtain ⟨⟨y, t⟩, rfl⟩ := F.surjective x
    exact (he w c y t).trans (h y t).symm
  exact ⟨LinearEquiv.ofBijective L ⟨hi, hs⟩, he⟩
-- END SUPPORT eigenspaces
end Maps

/- Adapted from DifferentialGeometry, Geometry/Connection/GlobalParallelLineSplitting.lean
(lines 434–998, revision 10ddf1ae376ca4679fbeca5631e37de9f1a32342).
Copyright 2026 The DifferentialGeometry contributors, Apache License 2.0.
The supplied primitive fixes the zero level. The proof no longer needs simple
connectivity, and retains the flow map and the connected level.
-/
section Flow

universe uE uH uM
open DifferentialGeometry.Topology.Morse
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [T2Space M]

private theorem mfderiv_globalIntegralCurve_joint_apply
    [CompleteSpace E]
    (X : Cₛ^∞⟮I; E, TangentSpace I⟯)
    (hcomplete : ∀ x : M, ∃ gamma : ℝ → M,
      And (gamma 0 = x) (IsMIntegralCurve gamma X))
    (t : ℝ) (x : M) (r : ℝ) (v : TangentSpace I x) :
    (mfderiv (𝓘(ℝ, ℝ).prod I) I
      (fun p : ℝ × M =>
        DifferentialGeometry.Analysis.ODE.curveAt X hcomplete p.2 p.1) (t, x))
      (show TangentSpace (𝓘(ℝ, ℝ).prod I) (t, x) from (r, v)) =
        r • X (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete x t) +
          (mfderiv I I
            (fun y : M => DifferentialGeometry.Analysis.ODE.curveAt X hcomplete y t) x) v := by
  let Phi : ℝ × M → M := fun p =>
    DifferentialGeometry.Analysis.ODE.curveAt X hcomplete p.2 p.1
  have hPhi : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ Phi :=
    DifferentialGeometry.Analysis.ODE.contMDiff_globalFlow_joint_of_complete
      X X.contMDiff hcomplete
  have hPhiMD : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) I Phi (t, x) :=
    (hPhi (t, x)).mdifferentiableAt (by simp)
  have htime :
      (mfderiv 𝓘(ℝ, ℝ) I (fun u : ℝ => Phi (u, x)) t) r =
        r • X (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete x t) := by
    have hcurve :=
      DifferentialGeometry.Analysis.ODE.curveAt_integralCurve X hcomplete x t
    rw [hcurve.mfderiv]
    rfl
  change (mfderiv (𝓘(ℝ, ℝ).prod I) I Phi (t, x))
      (show TangentSpace (𝓘(ℝ, ℝ).prod I) (t, x) from (r, v)) = _
  rw [mfderiv_prod_eq_add_apply hPhiMD, htime]

private theorem mfderiv_globalIntegralCurve_product_apply
    [CompleteSpace E]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    (X : Cₛ^∞⟮I; E, TangentSpace I⟯)
    (hcomplete : ∀ x : M, ∃ gamma : ℝ → M,
      And (gamma 0 = x) (IsMIntegralCurve gamma X))
    (Y : N → M) (hY : ContMDiff J I ∞ Y)
    (y : N) (t : ℝ) (u : TangentSpace J y) (r : ℝ) :
    (mfderiv (J.prod 𝓘(ℝ, ℝ)) I
      (fun z : N × ℝ =>
        DifferentialGeometry.Analysis.ODE.curveAt X hcomplete (Y z.1) z.2) (y, t))
      (show TangentSpace (J.prod 𝓘(ℝ, ℝ)) (y, t) from (u, r)) =
        r • X (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete (Y y) t) +
          (mfderiv I I
            (fun z : M => DifferentialGeometry.Analysis.ODE.curveAt X hcomplete z t) (Y y))
            ((mfderiv J I Y y) u) := by
  let Phi : ℝ × M → M := fun p =>
    DifferentialGeometry.Analysis.ODE.curveAt X hcomplete p.2 p.1
  let input : N × ℝ → ℝ × M := fun z => (z.2, Y z.1)
  have hPhi : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ Phi :=
    DifferentialGeometry.Analysis.ODE.contMDiff_globalFlow_joint_of_complete
      X X.contMDiff hcomplete
  have hinput : ContMDiff (J.prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod I) ∞ input :=
    contMDiff_snd.prodMk (hY.comp contMDiff_fst)
  have hPhiMD : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) I Phi (t, Y y) :=
    (hPhi (t, Y y)).mdifferentiableAt (by simp)
  have hinputMD : MDifferentiableAt (J.prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, ℝ).prod I) input (y, t) :=
    (hinput (y, t)).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp
    (I := J.prod 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ).prod I) (I'' := I)
    (f := input) (g := Phi) (y, t) hPhiMD hinputMD
  have hinputApply :
      (mfderiv (J.prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod I) input (y, t))
          (show TangentSpace (J.prod 𝓘(ℝ, ℝ)) (y, t) from (u, r)) =
        (r, (mfderiv J I Y y) u) := by
    have hYProdMD : MDifferentiableAt (J.prod 𝓘(ℝ, ℝ)) I
        (fun z : N × ℝ => Y z.1) (y, t) :=
      ((hY.comp contMDiff_fst) (y, t)).mdifferentiableAt (by simp)
    have hderiv :
        mfderiv (J.prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod I) input (y, t) =
          (mfderiv (J.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
            (fun z : N × ℝ => z.2) (y, t)).prod
          (mfderiv (J.prod 𝓘(ℝ, ℝ)) I
            (fun z : N × ℝ => Y z.1) (y, t)) :=
      mfderiv_prodMk mdifferentiableAt_snd
        hYProdMD
    rw [hderiv]
    apply Prod.ext
    · rw [mfderiv_snd]
      rfl
    · have hYcomp :
          mfderiv (J.prod 𝓘(ℝ, ℝ)) I
              (fun z : N × ℝ => Y z.1) (y, t) =
            (mfderiv J I Y y).comp
              (mfderiv (J.prod 𝓘(ℝ, ℝ)) J (fun z : N × ℝ => z.1) (y, t)) :=
        mfderiv_comp (y, t)
          ((hY y).mdifferentiableAt (by simp)) mdifferentiableAt_fst
      rw [hYcomp, mfderiv_fst]
      rfl
  change (mfderiv (J.prod 𝓘(ℝ, ℝ)) I (Phi ∘ input) (y, t))
      (show TangentSpace (J.prod 𝓘(ℝ, ℝ)) (y, t) from (u, r)) = _
  rw [hcomp]
  change (mfderiv (𝓘(ℝ, ℝ).prod I) I Phi (t, Y y))
      ((mfderiv (J.prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod I) input (y, t))
        (show TangentSpace (J.prod 𝓘(ℝ, ℝ)) (y, t) from (u, r))) = _
  rw [hinputApply]
  exact mfderiv_globalIntegralCurve_joint_apply
    X hcomplete t (Y y) r ((mfderiv J I Y y) u)

private theorem globalIntegralCurve_metric_pairing_eq
    [CompleteSpace E]
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, TangentSpace I⟯)
    (hcomplete : ∀ x : M, ∃ gamma : ℝ → M,
      And (gamma 0 = x) (IsMIntegralCurve gamma X))
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hdf : ∀ x, ∀ v : TangentSpace I x,
      mvfderiv (I := I) f x v = g.inner x (X x) v)
    (hunit : ∀ x, g.inner x (X x) (X x) = 1)
    (t : ℝ) (x : M) (v : TangentSpace I x) :
    g.inner (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete x t)
        (X (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete x t))
        ((mfderiv I I
          (fun y : M => DifferentialGeometry.Analysis.ODE.curveAt X hcomplete y t) x) v) =
      g.inner x (X x) v := by
  let Phi : M → M := fun y =>
    DifferentialGeometry.Analysis.ODE.curveAt X hcomplete y t
  have hPhi : ContMDiff I I ∞ Phi := by
    intro y
    exact DifferentialGeometry.Analysis.ODE.contMDiffAt_globalFlow_of_complete
      X X.contMDiff hcomplete t y
  have hPhiMD : MDifferentiableAt I I Phi x :=
    (hPhi x).mdifferentiableAt (by simp)
  have hfMD : MDifferentiableAt I 𝓘(ℝ, ℝ) f (Phi x) :=
    (hf (Phi x)).mdifferentiableAt (by simp)
  have hcomp := mvfderiv_comp_apply (I := I) (I' := I)
    (f := Phi) (g := f) x hfMD hPhiMD v
  have hfun : (f ∘ Phi) = fun y : M => f y + t := by
    funext y
    exact globalIntegralCurve_potential_eq_add
      g X hcomplete f hf hdf hunit t y
  have heq : mvfderiv (I := I) (f ∘ Phi) x v =
      mvfderiv (I := I) (fun y : M => f y + t) x v := by
    rw [hfun]
  have hrhs :
      mvfderiv (I := I) (fun y : M => f y + t) x v =
        mvfderiv (I := I) f x v := by
    change mvfderiv (I := I) (f + fun _ : M => t) x v = _
    rw [mvfderiv_add
      ((hf x).mdifferentiableAt (by simp)) mdifferentiableAt_const,
      mvfderiv_const]
    simp
  calc
    g.inner (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete x t)
        (X (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete x t))
        ((mfderiv I I
          (fun y : M => DifferentialGeometry.Analysis.ODE.curveAt X hcomplete y t) x) v) =
        mvfderiv (I := I) f (Phi x) ((mfderiv I I Phi x) v) := by
      rw [hdf]
    _ = mvfderiv (I := I) (f ∘ Phi) x v := hcomp.symm
    _ = mvfderiv (I := I) (fun y : M => f y + t) x v := heq
    _ = mvfderiv (I := I) f x v := hrhs
    _ = g.inner x (X x) v := hdf x v


/-- Flow out the prescribed zero level. No choice of a primitive or of
an origin is needed, and the manifold need not be simply connected. -/
-- BEGIN SUPPORT level_product
theorem level_product
    {m : ℕ}
    {H : Type uH} [TopologicalSpace H]
    {I : ModelWithCorners ℝ
      (DifferentialGeometry.Topology.Morse.MorseModel (m + 1)) H}
    [I.Boundaryless]
    {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M]
    [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
    [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete (I := I) g)
    (X : Cₛ^∞⟮I; DifferentialGeometry.Topology.Morse.MorseModel (m + 1),
      TangentSpace I⟯)
    (hunit : ∀ x, g.inner x (X x) (X x) = 1)
    (hparallel : ∀ x, ∀ v : TangentSpace I x,
      (LeviCivita (I := I) g) X x v = 0)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hdf : ∀ x, ∀ v : TangentSpace I x, mvfderiv (I := I) f x v = g.inner x (X x) v) :
      ∃ hcs : ChartedSpace
          (DifferentialGeometry.Topology.Morse.MorseModel m)
          (DifferentialGeometry.Topology.Morse.LevelSetSpace (M := M) f 0),
        let _ := hcs
        ∃ hmanifold : IsManifold
            (𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m))
            (↑(⊤ : ℕ∞) : WithTop ℕ∞)
            (DifferentialGeometry.Topology.Morse.LevelSetSpace (M := M) f 0),
          let _ := hmanifold
          ∃ hσ : SigmaCompactSpace
              (DifferentialGeometry.Topology.Morse.LevelSetSpace (M := M) f 0),
            let _ := hσ
            ∃ h : SmoothRiemannianMetric
                (𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m))
                (DifferentialGeometry.Topology.Morse.LevelSetSpace (M := M) f 0),
              And (RiemannianMetricComplete
                (I := 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m)) h)
              (∃ F : Diffeomorph
              ((𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m)).prod 𝓘(ℝ, ℝ)) I
              (DifferentialGeometry.Topology.Morse.LevelSetSpace (M := M) f 0 × ℝ) M
              (↑(⊤ : ℕ∞) : WithTop ℕ∞),
            And
              (∀ (y : DifferentialGeometry.Topology.Morse.LevelSetSpace (M := M) f 0)
                  (t : ℝ),
                F (y, t) =
                  DifferentialGeometry.Analysis.ODE.curveAt X
                    (exists_globalIntegralCurve_of_unit_section g hg X hunit)
                    (show M from y.1) t)
              (And
                (∀ (y : DifferentialGeometry.Topology.Morse.LevelSetSpace (M := M) f 0)
                    (t r : ℝ),
                  (mfderiv
                    ((𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m)).prod
                      𝓘(ℝ, ℝ)) I
                    (fun z :
                      DifferentialGeometry.Topology.Morse.LevelSetSpace (M := M) f 0 × ℝ =>
                        F z) (y, t))
                    (show TangentSpace
                      ((𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m)).prod
                        𝓘(ℝ, ℝ)) (y, t) from (0, r)) =
                      r • X (F (y, t)))
                (And
                  (ConnectedSpace
                    (DifferentialGeometry.Topology.Morse.LevelSetSpace (M := M) f 0))
                    (∀ (y : DifferentialGeometry.Topology.Morse.LevelSetSpace (M := M) f 0)
                        (t : ℝ)
                        (u v : TangentSpace
                          (𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m)) y)
                        (r q : ℝ),
                      g.inner (F (y, t))
                          ((mfderiv
                            ((𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m)).prod
                              𝓘(ℝ, ℝ)) I
                            (fun z :
                              DifferentialGeometry.Topology.Morse.LevelSetSpace (M := M) f 0 × ℝ =>
                                F z) (y, t))
                            (show TangentSpace
                              ((𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m)).prod
                                𝓘(ℝ, ℝ)) (y, t) from (u, r)))
                          ((mfderiv
                            ((𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m)).prod
                              𝓘(ℝ, ℝ)) I
                            (fun z :
                              DifferentialGeometry.Topology.Morse.LevelSetSpace (M := M) f 0 × ℝ =>
                                F z) (y, t))
                            (show TangentSpace
                              ((𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m)).prod
                                𝓘(ℝ, ℝ)) (y, t) from (v, q))) =
                        h.inner y u v + r * q)))) := by
  have hreg : ∀ x, f x = 0 →
      ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x := by
    intro x _ hx
    unfold DifferentialGeometry.Topology.Morse.IsCriticalPointAt at hx
    have hxX := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (X x)) hx
    change mvfderiv (I := I) f x (X x) = 0 at hxX
    rw [hdf x (X x), hunit x] at hxX
    norm_num at hxX
  let hcs := DifferentialGeometry.Topology.Morse.manifoldLevelSetChartedSpace
    I f 0 hf hreg
  let _ := hcs
  have hmanifold : IsManifold
      (𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m))
      (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (DifferentialGeometry.Topology.Morse.LevelSetSpace (M := M) f 0) :=
    DifferentialGeometry.Topology.Morse.manifoldLevelSetIsManifold
      I f 0 hf hreg
  let _ := hmanifold
  have hclosed : IsClosed {x : M | f x = 0} :=
    isClosed_eq hf.continuous continuous_const
  let hσ : SigmaCompactSpace
      (DifferentialGeometry.Topology.Morse.LevelSetSpace (M := M) f 0) :=
    hclosed.sigmaCompactSpace
  let _ := hσ
  refine ⟨hcs, hmanifold, hσ, ?_⟩
  let hcomplete := exists_globalIntegralCurve_of_unit_section g hg X hunit
  let forward :
      DifferentialGeometry.Topology.Morse.LevelSetSpace (M := M) f 0 × ℝ → M :=
    fun p => DifferentialGeometry.Analysis.ODE.curveAt X hcomplete p.1.1 p.2
  have hflowPotential : ∀ t x,
      f (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete x t) = f x + t := by
    intro t x
    exact globalIntegralCurve_potential_eq_add
      g X hcomplete f hf hdf hunit t x
  let backward : M →
      DifferentialGeometry.Topology.Morse.LevelSetSpace (M := M) f 0 × ℝ :=
    fun p =>
      (⟨DifferentialGeometry.Analysis.ODE.curveAt X hcomplete p (-f p), by
        rw [hflowPotential]
        ring⟩, f p)
  have hX1 : CMDiff 1
      (fun x : M => (⟨x, X x⟩ : TangentBundle I M)) :=
    X.contMDiff.of_le (by norm_num)
  have hleft : ∀ p, backward (forward p) = p := by
    rintro ⟨y, t⟩
    apply Prod.ext
    · apply Subtype.ext
      change DifferentialGeometry.Analysis.ODE.curveAt X hcomplete
          (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete y.1 t)
          (-f (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete y.1 t)) = y.1
      rw [hflowPotential t y.1, y.2]
      simp only [zero_add]
      rw [← DifferentialGeometry.Analysis.ODE.curveAt_add X hX1 hcomplete]
      simpa using DifferentialGeometry.Analysis.ODE.curveAt_zero X hcomplete y.1
    · change f (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete y.1 t) = t
      rw [hflowPotential t y.1, y.2, zero_add]
  have hright : ∀ p, forward (backward p) = p := by
    intro p
    change DifferentialGeometry.Analysis.ODE.curveAt X hcomplete
        (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete p (-f p)) (f p) = p
    rw [← DifferentialGeometry.Analysis.ODE.curveAt_add X hX1 hcomplete]
    simpa using DifferentialGeometry.Analysis.ODE.curveAt_zero X hcomplete p
  have hflow : ContMDiff (𝓘(ℝ, ℝ).prod I) I
      (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × M =>
        DifferentialGeometry.Analysis.ODE.curveAt X hcomplete p.2 p.1) := by
    let _ : CompleteSpace
        (DifferentialGeometry.Topology.Morse.MorseModel (m + 1)) :=
      FiniteDimensional.complete ℝ
        (DifferentialGeometry.Topology.Morse.MorseModel (m + 1))
    exact DifferentialGeometry.Analysis.ODE.contMDiff_globalFlow_joint_of_complete
      X X.contMDiff hcomplete
  have hinclusion : ContMDiff
      (𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m)) I
      (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun y : DifferentialGeometry.Topology.Morse.LevelSetSpace (M := M) f 0 => y.1) :=
    DifferentialGeometry.Topology.Morse.contMDiff_levelSetInclusion
      I f 0 hf hreg
  have hforward : ContMDiff
      ((𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m)).prod 𝓘(ℝ, ℝ)) I
      (↑(⊤ : ℕ∞) : WithTop ℕ∞) forward := by
    have hinput : ContMDiff
        ((𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m)).prod 𝓘(ℝ, ℝ))
        (𝓘(ℝ, ℝ).prod I) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
        (fun p : DifferentialGeometry.Topology.Morse.LevelSetSpace (M := M) f 0 × ℝ =>
          (p.2, p.1.1)) :=
      contMDiff_snd.prodMk (hinclusion.comp contMDiff_fst)
    exact hflow.comp hinput
  let base : M → M := fun p =>
    DifferentialGeometry.Analysis.ODE.curveAt X hcomplete p (-f p)
  have hbase : ContMDiff I I (↑(⊤ : ℕ∞) : WithTop ℕ∞) base := by
    have hinput : ContMDiff I (𝓘(ℝ, ℝ).prod I)
        (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun p : M => (-f p, p)) :=
      hf.neg.prodMk contMDiff_id
    exact hflow.comp hinput
  have hbaseLevel : ∀ p, f (base p) = 0 := by
    intro p
    change f (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete p (-f p)) = 0
    rw [hflowPotential]
    ring
  have hbaseFactor : ContMDiff I
      (𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m))
      (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : M =>
        (⟨base p, hbaseLevel p⟩ :
          DifferentialGeometry.Topology.Morse.LevelSetSpace (M := M) f 0)) :=
    DifferentialGeometry.Topology.Morse.contMDiff_levelSet_factor
      I f 0 hf hreg base hbase hbaseLevel
  have hbackward : ContMDiff I
      ((𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m)).prod 𝓘(ℝ, ℝ))
      (↑(⊤ : ℕ∞) : WithTop ℕ∞) backward := by
    exact hbaseFactor.prodMk hf
  let e :
      DifferentialGeometry.Topology.Morse.LevelSetSpace (M := M) f 0 × ℝ ≃ M :=
    { toFun := forward
      invFun := backward
      left_inv := hleft
      right_inv := hright }
  let F : Diffeomorph
      ((𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m)).prod 𝓘(ℝ, ℝ)) I
      (DifferentialGeometry.Topology.Morse.LevelSetSpace (M := M) f 0 × ℝ) M
      (↑(⊤ : ℕ∞) : WithTop ℕ∞) :=
    { toEquiv := e
      contMDiff_toFun := hforward
      contMDiff_invFun := hbackward }
  let G := Diffeomorph.pullbackMetricCross g F
  let h := G.sliceFst 0
  have hGcomplete : RiemannianMetricComplete
      (I := (𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m)).prod 𝓘(ℝ, ℝ)) G :=
    RiemannianMetricComplete.pullbackCross g F hg
  have hhcomplete : RiemannianMetricComplete
      (I := 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m)) h :=
    RiemannianMetricComplete.sliceFst G 0 hGcomplete
  refine ⟨h, hhcomplete, F, ?_, ?_, ?_, ?_⟩
  · intro y t
    rfl
  · intro y t r
    let J := 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m)
    let inclusion :
        DifferentialGeometry.Topology.Morse.LevelSetSpace (M := M) f 0 → M :=
      fun z => z.1
    have hdirection := mfderiv_globalIntegralCurve_product_apply
      X hcomplete inclusion hinclusion y t 0 r
    have hzero : (mfderiv J I inclusion y) 0 = 0 :=
      map_zero (mfderiv J I inclusion y)
    rw [hzero, map_zero, add_zero] at hdirection
    exact hdirection
  · let p : M → DifferentialGeometry.Topology.Morse.LevelSetSpace (M := M) f 0 :=
      fun x => (F.symm x).1
    have hp : Function.Surjective p := by
      intro y
      exact ⟨F (y, 0), by simp [p]⟩
    exact hp.connectedSpace (continuous_fst.comp F.toHomeomorph.symm.continuous)
  · intro y t u v r q
    let J := 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m)
    let inclusion :
        DifferentialGeometry.Topology.Morse.LevelSetSpace (M := M) f 0 → M :=
      fun z => z.1
    let Phi : M → M := fun z =>
      DifferentialGeometry.Analysis.ODE.curveAt X hcomplete z t
    let du : TangentSpace I y.1 := (mfderiv J I inclusion y) u
    let dv : TangentSpace I y.1 := (mfderiv J I inclusion y) v
    let z : TangentSpace I
        (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete y.1 t) :=
      X (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete y.1 t)
    let A : TangentSpace I
        (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete y.1 t) :=
      (mfderiv I I Phi y.1) du
    let B : TangentSpace I
        (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete y.1 t) :=
      (mfderiv I I Phi y.1) dv
    have hinclusionMD : MDifferentiableAt J I inclusion y :=
      (hinclusion y).mdifferentiableAt (by simp)
    have hfMD : MDifferentiableAt I 𝓘(ℝ, ℝ) f y.1 :=
      (hf y.1).mdifferentiableAt (by simp)
    have hchainU := mvfderiv_comp_apply (I := I) (I' := J)
      (f := inclusion) (g := f) y hfMD hinclusionMD u
    have hchainV := mvfderiv_comp_apply (I := I) (I' := J)
      (f := inclusion) (g := f) y hfMD hinclusionMD v
    have hlevelU : mvfderiv (I := J) (f ∘ inclusion) y u = 0 := by
      have hfun : (f ∘ inclusion) = fun _ => (0 : ℝ) := by
        funext w
        exact w.2
      rw [hfun, mvfderiv_const]
      rfl
    have hlevelV : mvfderiv (I := J) (f ∘ inclusion) y v = 0 := by
      have hfun : (f ∘ inclusion) = fun _ => (0 : ℝ) := by
        funext w
        exact w.2
      rw [hfun, mvfderiv_const]
      rfl
    rw [hchainU] at hlevelU
    rw [hchainV] at hlevelV
    have horthU : g.inner y.1 (X y.1) du = 0 := by
      rw [← hdf]
      exact hlevelU
    have horthV : g.inner y.1 (X y.1) dv = 0 := by
      rw [← hdf]
      exact hlevelV
    have hpair :
        g.inner (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete y.1 t) A B =
          g.inner y.1 du dv := by
      exact globalIntegralCurve_inner_eq_of_parallel_section
        g X hcomplete hparallel t y.1 du dv
    have hzA :
        g.inner (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete y.1 t) z A = 0 := by
      have hpairing := globalIntegralCurve_metric_pairing_eq
        g X hcomplete f hf hdf hunit t y.1 du
      simpa [z, A, Phi] using hpairing.trans horthU
    have hzB :
        g.inner (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete y.1 t) z B = 0 := by
      have hpairing := globalIntegralCurve_metric_pairing_eq
        g X hcomplete f hf hdf hunit t y.1 dv
      simpa [z, B, Phi] using hpairing.trans horthV
    have hAz :
        g.inner (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete y.1 t) A z = 0 := by
      rw [g.symm]
      exact hzA
    have hunitFlow :
        g.inner (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete y.1 t) z z = 1 := by
      exact hunit _
    have hdu := mfderiv_globalIntegralCurve_product_apply
      X hcomplete inclusion hinclusion y t u r
    have hdv := mfderiv_globalIntegralCurve_product_apply
      X hcomplete inclusion hinclusion y t v q
    change g.inner (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete y.1 t)
      ((mfderiv (J.prod 𝓘(ℝ, ℝ)) I forward (y, t))
        (show TangentSpace (J.prod 𝓘(ℝ, ℝ)) (y, t) from (u, r)))
      ((mfderiv (J.prod 𝓘(ℝ, ℝ)) I forward (y, t))
        (show TangentSpace (J.prod 𝓘(ℝ, ℝ)) (y, t) from (v, q))) =
      h.inner y u v + r * q
    rw [hdu, hdv]
    change g.inner (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete y.1 t)
      (r • z + A) (q • z + B) = _
    have hexpand :
        g.inner (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete y.1 t)
            (r • z + A) (q • z + B) =
          r * q * g.inner
              (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete y.1 t) z z +
            r * g.inner
              (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete y.1 t) z B +
            q * g.inner
              (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete y.1 t) A z +
            g.inner
              (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete y.1 t) A B := by
      simp [smul_eq_mul]
      ring
    have hh : h.inner y u v = g.inner y.1 du dv := by
      have hflowZero :
          (fun w : M =>
            DifferentialGeometry.Analysis.ODE.curveAt X hcomplete w 0) = id := by
        funext w
        exact DifferentialGeometry.Analysis.ODE.curveAt_zero X hcomplete w
      have hduZero := mfderiv_globalIntegralCurve_product_apply
        X hcomplete inclusion hinclusion y 0 u 0
      have hdvZero := mfderiv_globalIntegralCurve_product_apply
        X hcomplete inclusion hinclusion y 0 v 0
      calc
        h.inner y u v =
            G.inner (y, 0)
              (show TangentSpace (J.prod 𝓘(ℝ, ℝ)) (y, 0) from (u, 0))
              (show TangentSpace (J.prod 𝓘(ℝ, ℝ)) (y, 0) from (v, 0)) := by
          exact SmoothRiemannianMetric.sliceFst_inner G 0 y u v
        _ = g.inner (F (y, 0))
            ((mfderiv (J.prod 𝓘(ℝ, ℝ)) I (fun w => F w) (y, 0))
              (show TangentSpace (J.prod 𝓘(ℝ, ℝ)) (y, 0) from (u, 0)))
            ((mfderiv (J.prod 𝓘(ℝ, ℝ)) I (fun w => F w) (y, 0))
              (show TangentSpace (J.prod 𝓘(ℝ, ℝ)) (y, 0) from (v, 0))) := by
          exact Diffeomorph.pullbackMetricCross_inner g F (y, 0)
            (show TangentSpace (J.prod 𝓘(ℝ, ℝ)) (y, 0) from (u, 0))
            (show TangentSpace (J.prod 𝓘(ℝ, ℝ)) (y, 0) from (v, 0))
        _ = g.inner y.1 du dv := by
          change g.inner
            (DifferentialGeometry.Analysis.ODE.curveAt X hcomplete y.1 0)
            ((mfderiv (J.prod 𝓘(ℝ, ℝ)) I forward (y, 0))
              (show TangentSpace (J.prod 𝓘(ℝ, ℝ)) (y, 0) from (u, 0)))
            ((mfderiv (J.prod 𝓘(ℝ, ℝ)) I forward (y, 0))
              (show TangentSpace (J.prod 𝓘(ℝ, ℝ)) (y, 0) from (v, 0))) =
              g.inner y.1 du dv
          rw [hduZero, hdvZero, hflowZero, mfderiv_id]
          simp only [zero_smul, zero_add]
          rw [DifferentialGeometry.Analysis.ODE.curveAt_zero]
          rfl
    rw [hexpand, hunitFlow, hzB, hAz, hpair, hh]
    ring

-- END SUPPORT level_product

end Flow

open DifferentialGeometry.Topology.Morse

section Product

variable {m : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

/-- The equality eigenfunction itself, multiplied by a positive constant, is the
real coordinate of a global isometry. The zero slice is a complete normalized
shrinker. The isometry splits the potential with exactly this origin. -/
-- BEGIN SUPPORT splitting
theorem splitting {g : SmoothRiemannianMetric I M} {f u : C^∞⟮I, M; ℝ⟯}
    (h : normalizedGradientRicciSoliton g f)
    (hi : Integrable (fun x => u x ^ 2 * Real.exp (-f x)) (riemannianVolumeMeasure I M g))
    (hu : ∀ x, weightedLaplacian g f u x = -(1 / 2) * u x)
    (hn : ∃ p q, u p ≠ u q) :
    ∃ a : ℝ, 0 < a ∧
      let s := a • u
      let N := LevelSetSpace (M := M) (s : M → ℝ) 0
      let J := 𝓘(ℝ, MorseModel m)
      ∃ (_ : ChartedSpace (MorseModel m) N) (_ : IsManifold J ∞ N)
        (_ : SigmaCompactSpace N) (k : SmoothRiemannianMetric J N)
        (ψ : C^∞⟮J, N; ℝ⟯) (F : (N × ℝ) ≃ₘ⟮J.prod 𝓘(ℝ), I⟯ M),
        ConnectedSpace N ∧ normalizedGradientRicciSoliton k ψ ∧
        Diffeomorph.pullbackMetricCross g F = k.prod (euclideanMetric (E := ℝ)) ∧
        (∀ y : N, F (y, 0) = y.1) ∧
        (∀ y : N, ∀ t : ℝ, a * u (F (y, t)) = t) ∧
        (∀ y : N, ∀ t : ℝ, f (F (y, t)) = ψ y + t ^ 2 / 4) := by
  let _ : NeZero (Module.finrank ℝ (MorseModel (m + 1))) := ⟨by simp [MorseModel]⟩
  obtain ⟨a, ha, hunit, hpar, hcenter⟩ := unit_height h hi hu hn
  let s := a • u
  let X := gradG g s
  have hds (x : M) (v : TangentSpace I x) : mvfderiv (I := I) s x v = g.inner x (X x) v := by
    rw [mvfderiv_real_eq_mfderiv, ← inner_gradFun]
    rfl
  obtain ⟨hc, hm, hσ, k, hk, F, hF, _, hconn, hmetric⟩ :=
    level_product g h.1 X hunit hpar s s.contMDiff hds
  let N := LevelSetSpace (M := M) (s : M → ℝ) 0
  let J := 𝓘(ℝ, MorseModel m)
  let _ : ChartedSpace (MorseModel m) N := hc
  let _ : IsManifold J ∞ N := hm
  let _ : SigmaCompactSpace N := hσ
  let _ : ConnectedSpace N := hconn
  have he : Diffeomorph.pullbackMetricCross g F = k.prod (euclideanMetric (E := ℝ)) := by
    apply SmoothRiemannianMetric.ext_inner
    intro z v w
    rw [Diffeomorph.pullbackMetricCross_inner, SmoothRiemannianMetric.prod_inner]
    have hflat : (euclideanMetric (E := ℝ)).inner z.2 v.2 w.2 = v.2 * w.2 := by
      change inner ℝ v.2 w.2 = _
      rw [RCLike.inner_apply]
      simp
      ring
    rw [hflat]
    exact hmetric z.1 z.2 v.1 w.1 v.2 w.2
  let φ := f.comp F.toContMDiffMap
  have hprod : normalizedGradientRicciSoliton (k.prod (euclideanMetric (E := ℝ))) φ := by
    rw [← he, Diffeomorph.pullbackMetricCross_eq_localPullMetric]
    exact normalizedGradientRicciSoliton_localPullMetric h F.isLocalDiffeomorph
      (by rw [← Diffeomorph.pullbackMetricCross_eq_localPullMetric, he]
          exact RiemannianMetricComplete.prod hk euclideanMetric_complete)
  obtain ⟨b, ψ, hψ, hbase⟩ :=
    normalizedGradientRicciSoliton_prod_real_line_potential_splitting hprod
  refine ⟨a, ha, hc, hm, hσ, k, ψ, F, hconn, hbase, he, ?_, ?_, ?_⟩
  · intro y
    rw [hF, Analysis.ODE.curveAt_zero]
  · intro y t
    change s (F (y, t)) = t
    rw [hF, globalIntegralCurve_potential_eq_add g X _ s s.contMDiff hds hunit, y.property,
      zero_add]
  · intro y t
    have hv (r : ℝ) : f (F (y, r)) = f y.1 + r ^ 2 / 4 := by
      rw [hF]
      exact gaussian_along g f s X _ hds hunit hcenter y.1 y.property r
    have hc' (r : ℝ) : f (F (y, r)) = ψ y + (1 / 4) * (r - b) ^ 2 := hψ (y, r)
    have hb : b = 0 := by nlinarith [hv 0, hv 1, hc' 0, hc' 1]
    rw [hc', hb]
    ring
-- END SUPPORT splitting

end Product


section Iteration

universe u
variable {n : ℕ} {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (MorseModel n) H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- A nested isometric product by exactly r Gaussian lines. At each step
the isometry identifies all centered heights, and at the end none remain
except zero. This records the actual steps without reassociating products. -/
def GaussianFactors (r : ℕ)
    {n : ℕ} {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (MorseModel n) H} [I.Boundaryless]
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M]
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) : Prop :=
  match r with
  | 0 => Subsingleton (heights g f)
  | r + 1 => ∃ m : ℕ, m + 1 = n ∧
      let J := 𝓘(ℝ, MorseModel m)
      ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace (MorseModel m) N)
        (_ : IsManifold J ∞ N) (_ : T2Space N) (_ : SigmaCompactSpace N)
        (k : SmoothRiemannianMetric J N) (ψ : C^∞⟮J, N; ℝ⟯)
        (F : (N × ℝ) ≃ₘ⟮J.prod 𝓘(ℝ), I⟯ M),
        ConnectedSpace N ∧ normalizedGradientRicciSoliton k ψ ∧
        Diffeomorph.pullbackMetricCross g F = k.prod (euclideanMetric (E := ℝ)) ∧
        (∀ y t, f (F (y, t)) = ψ y + t ^ 2 / 4) ∧
        (∃ e : (heights k ψ × ℝ) ≃ₗ[ℝ] heights g f,
          ∀ (w : heights k ψ) (c : ℝ) y t, (e (w, c)).val (F (y, t)) = w.val y + c * t) ∧
        GaussianFactors r k ψ

/-- Split off as many Gaussian lines as the multiplicity dictates. -/
-- BEGIN SUPPORT maximal
theorem maximal [SigmaCompactSpace M] [ConnectedSpace M] {g : SmoothRiemannianMetric I M}
    {f : C^∞⟮I, M; ℝ⟯} (h : normalizedGradientRicciSoliton g f) :
    GaussianFactors (Module.finrank ℝ (heights g f)) g f := by
  generalize hr : Module.finrank ℝ (heights g f) = r
  induction r generalizing n H M with
  | zero =>
    let _ := (multiplicity g f).1
    rw [GaussianFactors]
    exact Module.finrank_zero_iff.mp hr
  | succ r ih =>
    cases n with
    | zero =>
      have hb := (multiplicity g f).2
      simp [hr, MorseModel] at hb
    | succ m =>
      let _ := (multiplicity g f).1
      let _ : NeZero (Module.finrank ℝ (MorseModel (m + 1))) := ⟨by simp [MorseModel]⟩
      obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
        (show 0 < Module.finrank ℝ (heights g f) by omega)
      obtain ⟨hi, hu⟩ := (height_iff h v.val).mp v.property
      have hn : ∃ p q, v.val p ≠ v.val q := by
        by_contra! hc
        obtain ⟨p⟩ := (inferInstance : Nonempty M)
        have he : v.val = ContMDiffMap.const (I := I) (I' := 𝓘(ℝ)) (M := M) (v.val p) := by
          ext x
          exact hc x p
        apply hv
        apply Subtype.ext
        ext x
        have hz := hu x
        rw [he, weightedLaplacian_const] at hz
        change (0 : ℝ) = -(1 / 2) * v.val p at hz
        change v.val x = 0
        rw [hc x p]
        linarith
      obtain ⟨a, _, chart, manifold, sigma, k, ψ, F, conn, hψ, hg, _, _, hf⟩ :=
        splitting h hi hu hn
      obtain ⟨e, he⟩ := eigenspaces F hg hf
      let _ := (multiplicity k ψ).1
      have hd := e.finrank_eq.trans hr
      rw [Module.finrank_prod, Module.finrank_self] at hd
      rw [GaussianFactors]
      exact ⟨m, rfl, _, _, chart, manifold, _, sigma, k, ψ, F, conn, hψ, hg, hf,
        ⟨e, he⟩, ih hψ (Nat.succ.inj hd)⟩
-- END SUPPORT maximal

end Iteration

end RicciFlow.Geometry.ShrinkerSpectrum

end

/-!
# Moments of a shrinking potential and its Gaussian directions

Moments are obtained successively by cutting off the *previous* power.
The contribution of centered heights to the variance is computed on the
manifold before any integration over a product.
-/

noncomputable section

open Bundle Filter Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
open RicciFlow.Geometry.ShrinkerSpectrum

namespace RicciFlow.Geometry.ShrinkerMoments

section Basics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [NeZero (Module.finrank ℝ E)] [ConnectedSpace M]
variable {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}


/-- Unnormalized weighted integral. -/
def total (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (u : M → ℝ) : ℝ :=
  ∫ x, u x * Real.exp (-f x) ∂riemannianVolumeMeasure I M g

/-- Average for the probability proportional to the soliton weight. -/
def avg (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (u : M → ℝ) : ℝ :=
  total g f u / total g f 1

/-- Variance in that probability. -/
def variance (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (u : M → ℝ) : ℝ :=
  avg g f fun x => (u x - avg g f u) ^ 2

/-- Absolute integrability for the soliton weight. -/
def HasMean (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (u : M → ℝ) : Prop :=
  Integrable (fun x => u x * Real.exp (-f x)) (riemannianVolumeMeasure I M g)

omit [NeZero (Module.finrank ℝ E)] [ConnectedSpace M] [I.Boundaryless]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M] in
private lemma weight (f : C^∞⟮I, M; ℝ⟯) : Continuous (fun x => Real.exp (-f x)) :=
  Real.continuous_exp.comp f.contMDiff.continuous.neg

omit [NeZero (Module.finrank ℝ E)] [ConnectedSpace M] [I.Boundaryless] in
private lemma minor {u v : M → ℝ} (hu : HasMean g f u) (hv : Continuous v)
    (hp : ∀ x, 0 ≤ v x) (hle : ∀ x, v x ≤ u x) : HasMean g f v :=
  Integrable.mono_nonneg hu (hv.mul (weight f)).aestronglyMeasurable
    (ae_of_all _ fun x => mul_nonneg (hp x) (Real.exp_pos _).le)
    (ae_of_all _ fun x => mul_le_mul_of_nonneg_right (hle x) (Real.exp_pos _).le)

omit [NeZero (Module.finrank ℝ E)] [ConnectedSpace M] [I.Boundaryless] in
private lemma add_avg {u v : M → ℝ} (hu : HasMean g f u) (hv : HasMean g f v) :
    avg g f (fun x => u x + v x) = avg g f u + avg g f v := by
  unfold avg total
  simp only [add_mul]
  rw [integral_add hu hv, add_div]

omit [NeZero (Module.finrank ℝ E)] [ConnectedSpace M] [I.Boundaryless] in
private lemma mul_avg (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (c : ℝ) (u : M → ℝ) :
    avg g f (fun x => c * u x) = c * avg g f u := by
  unfold avg total
  simp only [mul_assoc]
  rw [integral_const_mul, mul_div_assoc]

omit [NeZero (Module.finrank ℝ E)] [ConnectedSpace M] in
private lemma scalar_cont (h : normalizedGradientRicciSoliton g f) :
    Continuous (metricScalarAt g) := by
  have e : metricScalarAt g = fun x => f x - energy g f x := by
    funext x
    exact eq_sub_of_add_eq (h.2.2 x)
  rw [e]
  exact f.contMDiff.continuous.sub (energy g f).contMDiff.continuous

-- BEGIN READER moment_step
theorem moment_step (h : normalizedGradientRicciSoliton g f) (j : ℕ)
    (hj : HasMean g f (fun x => f x ^ j)) :
    HasMean g f (fun x => f x ^ (j + 1)) ∧
    HasMean g f (fun x => (j : ℝ) * f x ^ (j - 1) * metricScalarAt g x) ∧
    avg g f (fun x => f x ^ (j + 1)) +
      avg g f (fun x => (j : ℝ) * f x ^ (j - 1) * metricScalarAt g x) =
        ((Module.finrank ℝ E : ℝ) / 2 + j) * avg g f (fun x => f x ^ j) := by
  let k : ℝ := (Module.finrank ℝ E : ℝ) / 2
  let η := fun s : ℝ => s ^ (j + 1) / (j + 1 : ℝ)
  have hη : ContDiff ℝ ∞ η := by unfold η; fun_prop
  have d : deriv η = fun s => s ^ j := by
    funext s
    refine ((hasDerivAt_pow (j + 1) s).div_const (j + 1 : ℝ)).deriv.trans ?_
    push_cast
    field_simp
  let v : C^∞⟮I, M; ℝ⟯ := ⟨_, hη.contMDiff.comp f.contMDiff⟩
  have hg (x : M) : gradFun g v x = f x ^ j • gradFun g f x := by
    have e := gradientFun_comp g (hη.differentiable (by simp) (f x))
      ((f.contMDiff x).mdifferentiableAt (by simp))
    rw [Connection.gradient_eq_gradFun, Connection.gradient_eq_gradFun, d] at e
    exact e
  let u := fun x => f x ^ (j + 1)
  let r := fun x => (j : ℝ) * f x ^ (j - 1) * metricScalarAt g x
  have he (x : M) : weightedLaplacian g f v x =
      (k + j) * f x ^ j - (u x + r x) := by
    have hv := chain g f f hη x
    rw [d, (hasDerivAt_pow j (f x)).deriv,
      normalizedGradientRicciSoliton_weightedLaplacian_potential h] at hv
    refine hv.trans ?_
    have e : normGradSqFun g f x = f x - metricScalarAt g x :=
      eq_sub_of_add_eq' (h.2.2 x)
    rw [e]
    unfold u r k
    cases j with
    | zero => simp
    | succ j => simp only [Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one]; ring
  have hf := normalizedGradientRicciSoliton_potential_nonneg h
  have hu : Continuous u := f.contMDiff.continuous.pow _
  have hr : Continuous r :=
    (continuous_const.mul (f.contMDiff.continuous.pow _)).mul (scalar_cont h)
  have hp (x) : 0 ≤ u x := pow_nonneg (hf x) _
  have hq (x) : 0 ≤ r x := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hf x) _))
    (normalizedGradientRicciSoliton_scalar_nonneg h x)
  have hb : HasMean g f (fun x => (k + j) * f x ^ j) := by
    unfold HasMean
    simp only [mul_assoc]
    exact Integrable.const_mul hj _
  obtain ⟨hi, hi'⟩ := potential_test h v hj hb (hu.add hr)
    (fun x => add_nonneg (hp x) (hq x)) hg he
  have ha := minor (g := g) (f := f) (u := fun x => u x + r x) hi hu hp
    (fun x => le_add_of_nonneg_right (hq x))
  have hR := minor (g := g) (f := f) (u := fun x => u x + r x) hi hr hq
    (fun x => le_add_of_nonneg_left (hp x))
  refine ⟨ha, hR, ?_⟩
  rw [← add_avg ha hR, ← mul_avg]
  exact congrArg (· / total g f 1) hi'
-- END READER moment_step


/-- All nonnegative integer moments exist, including mass at degree zero. -/
-- BEGIN READER moments
theorem moments (h : normalizedGradientRicciSoliton g f) (j : ℕ) :
    HasMean g f (fun x => f x ^ j) := by
  induction j with
  | zero =>
    simpa only [pow_zero] using minor (g := g) (f := f) (u := fun x => 1 + f x)
      (first_moment h) (continuous_const (y := (1 : ℝ))) (fun _ => zero_le_one)
      (fun x => le_add_of_nonneg_right (normalizedGradientRicciSoliton_potential_nonneg h x))
  | succ j ih => exact (moment_step h j ih).1
-- END READER moments

/-- The measure being normalized has strictly positive mass. -/
-- BEGIN READER mass_pos
theorem mass_pos (h : normalizedGradientRicciSoliton g f) : 0 < total g f 1 := by
  let μ := riemannianVolumeMeasure I M g
  let _ : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  have hm : HasMean g f (fun _ => 1) := by simpa only [pow_zero] using moments h 0
  change 0 < total g f (fun _ => 1)
  exact integral_pos_of_integrable_nonneg_nonzero (μ := μ) (x := x)
    (continuous_const.mul (weight f)) hm (fun y => mul_nonneg zero_le_one (Real.exp_pos _).le)
    (mul_ne_zero one_ne_zero (Real.exp_ne_zero _))
-- END READER mass_pos

/-- The recurrence includes the mean at zero and the scalar correction at every
positive order. The natural subtraction at zero is harmless. -/
-- BEGIN READER recurrence
theorem recurrence (h : normalizedGradientRicciSoliton g f) (j : ℕ) :
    HasMean g f (fun x => (j : ℝ) * f x ^ (j - 1) * metricScalarAt g x) ∧
    avg g f (fun x => f x ^ (j + 1)) +
      avg g f (fun x => (j : ℝ) * f x ^ (j - 1) * metricScalarAt g x) =
        ((Module.finrank ℝ E : ℝ) / 2 + j) * avg g f (fun x => f x ^ j) := by
  exact (moment_step h j (moments h j)).2
-- END READER recurrence

-- BEGIN READER mean_const
theorem mean_const (h : normalizedGradientRicciSoliton g f) (c : ℝ) :
    avg g f (fun _ => c) = c := by
  have ho : avg g f 1 = 1 := div_self (mass_pos h).ne'
  simpa only [Pi.one_apply, mul_one, ho, show (fun _ : M => (1 : ℝ)) = 1 from rfl] using
    mul_avg g f c 1
-- END READER mean_const

/-- The mean is half the dimension with the Hamilton normalization. -/
-- BEGIN READER mean
theorem mean (h : normalizedGradientRicciSoliton g f) :
    avg g f f = (Module.finrank ℝ E : ℝ) / 2 := by
  simpa only [Nat.cast_zero, zero_mul, add_zero, zero_add, pow_one, pow_zero,
    mean_const h, mul_one] using (recurrence h 0).2
-- END READER mean

private lemma first (h : normalizedGradientRicciSoliton g f) : HasMean g f f := by
  simpa only [pow_one] using moments h 1

private lemma curvature (h : normalizedGradientRicciSoliton g f) :
    HasMean g f (metricScalarAt g) := by
  simpa using (recurrence h 1).1


omit [NeZero (Module.finrank ℝ E)] [ConnectedSpace M] [SigmaCompactSpace M]
  [I.Boundaryless] [T2Space M] in
private lemma subtract_constant (g : SmoothRiemannianMetric I M) (v : C^∞⟮I, M; ℝ⟯)
    (c : ℝ) (x : M) :
    gradFun g (v - ContMDiffMap.const c : C^∞⟮I, M; ℝ⟯) x = gradFun g v x := by
  have h0 : gradFun g (ContMDiffMap.const c : C^∞⟮I, M; ℝ⟯) x = 0 :=
    Operator.gradFun_const g c x
  rw [sub_eq_add_neg, ← neg_one_smul ℝ (ContMDiffMap.const c : C^∞⟮I, M; ℝ⟯)]
  refine (Operator.gradFun_add g ((v.contMDiff x).mdifferentiableAt (by simp))
    ((((-1 : ℝ) • ContMDiffMap.const c : C^∞⟮I, M; ℝ⟯).contMDiff x).mdifferentiableAt
      (by simp))).trans ?_
  have hs : gradFun g ((-1 : ℝ) • ContMDiffMap.const c : C^∞⟮I, M; ℝ⟯) x =
      (-1 : ℝ) • gradFun g (ContMDiffMap.const c : C^∞⟮I, M; ℝ⟯) x :=
    Operator.gradFun_const_smul g _ (((ContMDiffMap.const c : C^∞⟮I, M; ℝ⟯).contMDiff
      x).mdifferentiableAt (by simp))
  rw [hs, h0, smul_zero, add_zero]

private lemma square (h : normalizedGradientRicciSoliton g f)
    (v : C^∞⟮I, M; ℝ⟯) (c : ℝ) (hv : ∀ x, 0 ≤ v x) (hf : ∀ x, v x ≤ f x) :
    HasMean g f (fun x => (v x - c) ^ 2) := by
  have hi : HasMean g f (fun x => 2 * f x ^ 2 + 2 * c ^ 2) := by
    have h₂ := moments h 2
    have h₀ := moments h 0
    unfold HasMean at *
    simp only [pow_zero, one_mul] at h₀
    simp only [add_mul, mul_assoc 2 (f _ ^ 2)]
    exact (h₂.const_mul 2).add (h₀.const_mul _)
  apply minor hi ((v.contMDiff.continuous.sub continuous_const).pow 2) (fun _ => sq_nonneg _)
  intro x
  change (v x - c) ^ 2 ≤ _
  nlinarith only [sq_le_sq₀ (hv x) ((hv x).trans (hf x)) |>.mpr (hf x), sq_nonneg (v x + c)]

/-- Apply the eigenvalue-one energy and Bochner identities to an affine drift
equation dominated by the potential, allowing constant solutions. -/
-- BEGIN READER fluctuation
theorem fluctuation (h : normalizedGradientRicciSoliton g f)
    (v : C^∞⟮I, M; ℝ⟯) {c : ℝ} (hc : 0 ≤ c) (hv : ∀ x, 0 ≤ v x) (hf : ∀ x, v x ≤ f x)
    (he : ∀ x, weightedLaplacian g f v x = c - v x) :
    avg g f v = c ∧ HasMean g f (fun x => (v x - c) ^ 2) ∧
    HasMean g f (energy g v) ∧ HasMean g f (hessianSq g v) ∧
    variance g f v = avg g f (energy g v) ∧
    avg g f (energy g v) = 2 * avg g f (hessianSq g v) := by
  have hi := minor (first h) v.contMDiff.continuous hv hf
  have hm := (balance h v (D := fun _ => c / 2) (b := 1 / 2) hi
    (fun _ => div_nonneg hc (by norm_num))
    (fun x => by rw [he]; ring)).2
  have hmean : avg g f v = c := by
    have e : avg g f (fun _ => c / 2) = 1 / 2 * avg g f v := by
      unfold avg total
      rw [hm, mul_div_assoc]
    rw [mean_const h] at e
    linarith
  let u := v - (ContMDiffMap.const c : C^∞⟮I, M; ℝ⟯)
  have hu (x) : weightedLaplacian g f u x = -(1 : ℝ) * u x := by
    rw [weightedLaplacian_sub_const, he]
    change c - v x = -1 * (v x - c)
    ring
  have hsq := square h v c hv hf
  have hgrad : (fun x => gradFun g u x) = fun x => gradFun g v x :=
    funext (subtract_constant g v c)
  have hE : energy g u = energy g v := by
    ext x
    change normGradSqFun g u x = normGradSqFun g v x
    rw [normGradSqFun_def, normGradSqFun_def, subtract_constant]
  have hH : hessianSq g u = hessianSq g v := by unfold hessianSq; rw [hgrad]
  obtain ⟨ie, ee⟩ := energy_identity (u := u) h hsq hu
  obtain ⟨ih, eh⟩ := integrated_bochner (u := u) h hsq hu
  rw [hE] at ie ee eh
  rw [hH] at ih eh
  refine ⟨hmean, hsq, ie, ih, ?_, ?_⟩
  · rw [variance, hmean]
    unfold avg total
    rw [ee, one_mul]
    rfl
  · unfold avg total
    rw [eh]
    ring
-- END READER fluctuation


/-- Variance measures both gradient energy and the scalar deficit. -/
-- BEGIN READER potential_variance
theorem potential_variance (h : normalizedGradientRicciSoliton g f) :
    variance g f f = avg g f (energy g f) ∧
    variance g f f = (Module.finrank ℝ E : ℝ) / 2 - avg g f (metricScalarAt g) := by
  obtain ⟨hm, _, hi, _, he, _⟩ := fluctuation h f (by positivity)
    (normalizedGradientRicciSoliton_potential_nonneg h) (fun _ => le_rfl)
    (normalizedGradientRicciSoliton_weightedLaplacian_potential h)
  refine ⟨he, eq_sub_of_add_eq' ?_⟩
  rw [he, ← add_avg (curvature h) hi, ← hm]
  exact congrArg (avg g f) (funext h.2.2)
-- END READER potential_variance

private lemma eq_mean (h : normalizedGradientRicciSoliton g f) (v : C^∞⟮I, M; ℝ⟯)
    (hi : HasMean g f (fun x => (v x - avg g f v) ^ 2)) :
    variance g f v = 0 ↔ ∀ x, v x = avg g f v := by
  let μ := riemannianVolumeMeasure I M g
  let _ : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  constructor
  · intro hz x
    by_contra hn
    have hm : 0 < variance g f v := by
      apply div_pos _ (mass_pos h)
      exact integral_pos_of_integrable_nonneg_nonzero (μ := μ) (x := x)
        (((v.contMDiff.continuous.sub continuous_const).pow 2).mul (weight f)) hi
        (fun y => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
        (mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hn)) (Real.exp_ne_zero _))
    exact hm.ne' hz
  · intro hv
    unfold variance
    have ht : (fun x => (v x - avg g f v) ^ 2) = fun _ => (0 : ℝ) :=
      funext fun x => by rw [hv x, sub_self]; norm_num
    rw [ht, mean_const h]

end Basics


section Directions
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯} {r : ℕ}
variable [ConnectedSpace M]

/-- An orthonormal family for the gradient pairing, in the entire manifold. -/
def IsFrame (u : Fin r → heights g f) : Prop :=
  ∀ (x : M) (i j : Fin r),
    g.inner x (gradFun g (u i).val x) (gradFun g (u j).val x) = if i = j then 1 else 0

omit [SigmaCompactSpace M] in
/-- Choose a frame at a single point and use parallelism to transport its inner products. -/
-- BEGIN READER full_frame
theorem full_frame (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) :
    ∃ u : Fin (Module.finrank ℝ (heights g f)) → heights g f, IsFrame u := by
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  let m := g.toRiemannianMetric
  let cd := m.toCore p
  let nag : NormedAddCommGroup (TangentSpace I p) :=
    cd.toNormedAddCommGroupOfTopology (m.continuousAt p) (m.isVonNBounded p)
  let ips : InnerProductSpace ℝ (TangentSpace I p) :=
    InnerProductSpace.ofCoreOfTopology cd (m.continuousAt p) (m.isVonNBounded p)
  let e := LinearEquiv.ofInjective (evaluation g f p) (injective g f p)
  let b := (stdOrthonormalBasis ℝ (LinearMap.range (evaluation g f p))).reindex
    (finCongr e.finrank_eq.symm)
  refine ⟨fun i => e.symm (b i), ?_⟩
  intro x i j
  rw [pairing (e.symm (b i)).property (e.symm (b j)).property x p]
  change inner ℝ (e (e.symm (b i))) (e (e.symm (b j))) = _
  rw [e.apply_symm_apply, e.apply_symm_apply]
  exact b.inner_eq_ite i j
-- END READER full_frame

/-- The part of the potential contributed by these heights. -/
def quadratic (u : Fin r → heights g f) : C^∞⟮I, M; ℝ⟯ :=
  ∑ i, (1 / 4 : ℝ) • ((u i).val * (u i).val)

omit [ConnectedSpace M] [SigmaCompactSpace M] [I.Boundaryless] [T2Space M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma sum_apply (v : Fin r → C^∞⟮I, M; ℝ⟯) (s : Finset (Fin r)) (x : M) :
    (∑ i ∈ s, v i) x = ∑ i ∈ s, v i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]; rfl

omit [ConnectedSpace M] [SigmaCompactSpace M] [T2Space M] in
/-- Evaluation of the finite sum of squares. -/
-- BEGIN READER quadratic_apply
theorem quadratic_apply (u : Fin r → heights g f) (x : M) :
    quadratic u x = ∑ i, (u i).val x ^ 2 / 4 := by
  unfold quadratic
  rw [sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  change 1 / 4 * ((u i).val x * (u i).val x) = _
  ring
-- END READER quadratic_apply


omit [ConnectedSpace M] [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
private lemma grad_sum (g : SmoothRiemannianMetric I M) (v : Fin r → C^∞⟮I, M; ℝ⟯)
    (s : Finset (Fin r)) (x : M) :
    gradFun g (∑ i ∈ s, v i : C^∞⟮I, M; ℝ⟯) x = ∑ i ∈ s, gradFun g (v i) x := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact Operator.gradFun_const g 0 x
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    exact Operator.gradFun_add g (((v i).contMDiff x).mdifferentiableAt (by simp))
      ((((∑ j ∈ s, v j : C^∞⟮I, M; ℝ⟯).contMDiff x)).mdifferentiableAt (by simp))

omit [ConnectedSpace M] [SigmaCompactSpace M] [T2Space M] in
/-- The projected gradient, in the original tangent space. -/
-- BEGIN READER projection
theorem projection (u : Fin r → heights g f) (x : M) :
    gradFun g (quadratic u) x =
      ∑ i, ((u i).val x / 2) • gradFun g (u i).val x := by
  unfold quadratic
  rw [grad_sum]
  apply Finset.sum_congr rfl
  intro i _
  let v := (u i).val
  have he := gradientFun_comp g (show DifferentiableAt ℝ
    (fun y : ℝ => (1 / 4 : ℝ) * (y * y)) (v x) by fun_prop)
    ((v.contMDiff x).mdifferentiableAt (by simp))
  rw [Connection.gradient_eq_gradFun, Connection.gradient_eq_gradFun] at he
  have hd : HasDerivAt (fun y : ℝ => (1 / 4 : ℝ) * (y * y)) (v x / 2) (v x) := by
    convert ((hasDerivAt_id' (v x)).mul (hasDerivAt_id' (v x))).const_mul (1 / 4) using 1
    ring
  rw [hd.deriv] at he
  exact he
-- END READER projection

omit [ConnectedSpace M] [SigmaCompactSpace M] [T2Space M] in
private lemma pair_q {u : Fin r → heights g f} (hu : IsFrame u) (x : M) (i : Fin r) :
    g.inner x (gradFun g (u i).val x) (gradFun g (quadratic u) x) = (u i).val x / 2 := by
  rw [projection, map_sum]
  simp only [map_smul, hu x, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

omit [ConnectedSpace M] [SigmaCompactSpace M] [T2Space M] in
private lemma pair_sum {u : Fin r → heights g f} (v : C^∞⟮I, M; ℝ⟯) (x : M)
    (hv : ∀ i, g.inner x (gradFun g v x) (gradFun g (u i).val x) = (u i).val x / 2) :
    g.inner x (gradFun g v x) (gradFun g (quadratic u) x) = quadratic u x := by
  rw [projection, map_sum, quadratic_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, smul_eq_mul, hv]
  ring

omit [ConnectedSpace M] [SigmaCompactSpace M] in
/-- Orthogonal decomposition of the energy, without product coordinates. -/
-- BEGIN READER pythagoras
theorem pythagoras {u : Fin r → heights g f} (hu : IsFrame u) (x : M) :
    energy g (f - quadratic u) x + quadratic u x = energy g f x := by
  let Q := quadratic u
  have hQ : gradFun g (f - Q : C^∞⟮I, M; ℝ⟯) x =
      gradFun g f x - gradFun g Q x := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ Q, sub_eq_add_neg]
    refine (Operator.gradFun_add g ((f.contMDiff x).mdifferentiableAt (by simp))
      ((((-1 : ℝ) • Q).contMDiff x).mdifferentiableAt (by simp))).trans ?_
    exact congrArg (gradFun g f x + ·)
      ((Operator.gradFun_const_smul g (-1 : ℝ) ((Q.contMDiff x).mdifferentiableAt
        (by simp))).trans (neg_one_smul ℝ _))
  have ha := pair_sum (u := u) f x (fun i => ((height_test g f _).mp (u i).property).2 x)
  have hb := pair_sum (u := u) Q x (fun i => (g.symm x _ _).trans (pair_q hu x i))
  change g.inner x (gradFun g (f - Q : C^∞⟮I, M; ℝ⟯) x)
    (gradFun g (f - Q : C^∞⟮I, M; ℝ⟯) x) + quadratic u x = _
  rw [hQ]
  simp only [map_sub, sub_apply]
  unfold Q at *
  rw [g.symm x (gradFun g (quadratic u) x) (gradFun g f x), ha, hb]
  change _ = g.inner x (gradFun g f x) (gradFun g f x)
  ring
-- END READER pythagoras


omit [ConnectedSpace M] [SigmaCompactSpace M] [T2Space M] in
private lemma drift_sum (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (v : Fin r → C^∞⟮I, M; ℝ⟯) (s : Finset (Fin r)) (x : M) :
    weightedLaplacian g f (∑ i ∈ s, v i) x =
      ∑ i ∈ s, weightedLaplacian g f (v i) x := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact weightedLaplacian_const g f 0 x
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, weightedLaplacian_add, ih]

variable [NeZero (Module.finrank ℝ E)]

/-- The quadratic component has affine drift, including for the empty frame. -/
-- BEGIN READER quadratic_drift
theorem quadratic_drift (h : normalizedGradientRicciSoliton g f) {u : Fin r → heights g f}
    (hu : IsFrame u) (x : M) :
    weightedLaplacian g f (quadratic u) x = r / 2 - quadratic u x := by
  rw [quadratic_apply]
  unfold quadratic
  rw [drift_sum]
  have e : (r : ℝ) / 2 = ∑ _i : Fin r, (1 / 2 : ℝ) := by simp; ring
  rw [e, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have he := ((height_iff h _).mp (u i).property).2 x
  rw [weightedLaplacian_const_smul, weightedLaplacian_mul, he, hu x i i, ite_eq_left rfl]
  ring
-- END READER quadratic_drift

/-- Remove the chosen flat part before integrating. -/
-- BEGIN READER remainder_drift
theorem remainder_drift (h : normalizedGradientRicciSoliton g f) {u : Fin r → heights g f}
    (hu : IsFrame u) (x : M) :
    weightedLaplacian g f (f - quadratic u) x =
      ((Module.finrank ℝ E : ℝ) - r) / 2 - (f x - quadratic u x) := by
  rw [sub_eq_add_neg f, ← neg_one_smul ℝ (quadratic u), weightedLaplacian_add,
    weightedLaplacian_const_smul, normalizedGradientRicciSoliton_weightedLaplacian_potential h,
    quadratic_drift h hu]
  ring
-- END READER remainder_drift

omit [ConnectedSpace M] [NeZero (Module.finrank ℝ E)] in
private lemma bounded_part (h : normalizedGradientRicciSoliton g f)
    {u : Fin r → heights g f} (hu : IsFrame u) (x : M) :
    0 ≤ quadratic u x ∧ quadratic u x ≤ f x := by
  constructor
  · rw [quadratic_apply]
    exact Finset.sum_nonneg fun _ _ => by positivity
  · have e := pythagoras hu x
    have h0 : 0 ≤ energy g (f - quadratic u) x := normGradSqFun_nonneg g _ _
    have hf : metricScalarAt g x + energy g f x = f x := h.2.2 x
    linarith only [e, h0, hf, normalizedGradientRicciSoliton_scalar_nonneg h x]

private lemma part_mean (h : normalizedGradientRicciSoliton g f)
    {u : Fin r → heights g f} (hu : IsFrame u) :
    HasMean g f (quadratic u) ∧ avg g f (quadratic u) = r / 2 ∧
      0 ≤ ((Module.finrank ℝ E : ℝ) - r) / 2 := by
  have lo (x) := (bounded_part h hu x).1
  have hi (x) := (bounded_part h hu x).2
  have hq := minor (first h) (quadratic u).contMDiff.continuous lo hi
  have he := (fluctuation h _ (by positivity) lo hi (quadratic_drift h hu)).1
  refine ⟨hq, he, ?_⟩
  have hm : avg g f (quadratic u) ≤ avg g f f :=
    div_le_div_of_nonneg_right (integral_mono hq (first h)
      (fun x => mul_le_mul_of_nonneg_right (hi x) (Real.exp_pos _).le)) (mass_pos h).le
  rw [he, mean h] at hm
  linarith


/-- The three exact readings of the deficit. No maximality assumption on the
chosen frame and no integration over a product are needed. -/
-- BEGIN READER deficit
theorem deficit (h : normalizedGradientRicciSoliton g f) {u : Fin r → heights g f}
    (hu : IsFrame u) :
    let w := f - quadratic u
    let c := ((Module.finrank ℝ E : ℝ) - r) / 2
    avg g f w = c ∧
    variance g f f - r / 2 = variance g f w ∧
    variance g f w = avg g f (energy g w) ∧
    avg g f (energy g w) = 2 * avg g f (hessianSq g w) ∧
    (variance g f f = r / 2 ↔ ∀ x, w x = c) := by
  intro w c
  obtain ⟨hq, hq', hc⟩ := part_mean h hu
  have hp (x) : 0 ≤ w x := sub_nonneg.mpr (bounded_part h hu x).2
  have hl (x) : w x ≤ f x := sub_le_self _ (bounded_part h hu x).1
  obtain ⟨hw, hs, he, _, hv, hb⟩ := fluctuation h w hc hp hl (remainder_drift h hu)
  have eq : variance g f f - r / 2 = variance g f w := by
    rw [(potential_variance h).1, hv]
    have hE : (fun x => energy g w x + quadratic u x) = (energy g f : M → ℝ) :=
      funext (pythagoras hu)
    rw [← hE, add_avg he hq, hq', add_sub_cancel_right]
  refine ⟨hw, eq, hv, hb, ?_⟩
  rw [← sub_eq_zero, eq, eq_mean h w (by rw [hw]; exact hs), hw]
-- END READER deficit

/-- The number of Gaussian factors is bounded by twice the variance. At equality
the scalar curvature is constant with the indicated value, and conversely. -/
-- BEGIN READER count
theorem count (h : normalizedGradientRicciSoliton g f) :
    let q : ℝ := Module.finrank ℝ (heights g f)
    q / 2 ≤ variance g f f ∧
    (variance g f f = q / 2 ↔ ∀ x, metricScalarAt g x = ((Module.finrank ℝ E : ℝ) - q) / 2) := by
  intro q
  obtain ⟨u, hu⟩ := full_frame g f
  obtain ⟨_, eq, _, _, iff⟩ := deficit h hu
  constructor
  · rw [← sub_nonneg, eq]
    exact div_nonneg (integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
      (mass_pos h).le
  constructor
  · intro he x
    let c := ((Module.finrank ℝ E : ℝ) - q) / 2
    have hw : f - quadratic u = (ContMDiffMap.const c : C^∞⟮I, M; ℝ⟯) :=
      ContMDiffMap.ext (iff.mp he)
    have hp := pythagoras hu x
    rw [hw] at hp
    have hz : energy g (ContMDiffMap.const c) x = 0 := by
      change g.inner x (gradFun g (fun _ => c) x) (gradFun g (fun _ => c) x) = 0
      rw [Operator.gradFun_const, map_zero]
    rw [hz, zero_add] at hp
    have ht : metricScalarAt g x + energy g f x = f x := h.2.2 x
    rw [← hp] at ht
    exact (eq_sub_of_add_eq ht).trans (iff.mp he x)
  · intro hs
    rw [(potential_variance h).2, show metricScalarAt g = _ from funext hs, mean_const h]
    ring
-- END READER count

end Directions


section Products

open DifferentialGeometry.Topology.Morse

universe u
variable {n : ℕ} {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (MorseModel n) H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- A compact Einstein end factor with its constant normalized potential,
followed by r Gaussian lines. Every splitting specifies the global smooth
isometry and the potential, with all additive constants fixed. -/
-- BEGIN READER EinsteinProduct
def EinsteinProduct (r : ℕ)
    {n : ℕ} {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (MorseModel n) H} [I.Boundaryless]
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) : Prop :=
  match r with
  | 0 => CompactSpace M ∧ (∀ x, f x = (n : ℝ) / 2) ∧
      ∀ x, ∀ v w : TangentSpace I x, ricciTensor g x v w = (1 / 2 : ℝ) * g.inner x v w
  | r + 1 => ∃ m : ℕ, m + 1 = n ∧
      let J := 𝓘(ℝ, MorseModel m)
      ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace (MorseModel m) N)
        (_ : IsManifold J ∞ N) (_ : T2Space N) (_ : SigmaCompactSpace N)
        (k : SmoothRiemannianMetric J N) (ψ : C^∞⟮J, N; ℝ⟯)
        (F : (N × ℝ) ≃ₘ⟮J.prod 𝓘(ℝ), I⟯ M),
        ConnectedSpace N ∧ normalizedGradientRicciSoliton k ψ ∧
        Diffeomorph.pullbackMetricCross g F = k.prod (euclideanMetric (E := ℝ)) ∧
        (∀ y t, f (F (y, t)) = ψ y + t ^ 2 / 4) ∧ EinsteinProduct r k ψ
-- END READER EinsteinProduct

variable {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}

private lemma line_scalar {m : ℕ} {N : Type u} [TopologicalSpace N]
    [ChartedSpace (MorseModel m) N] [IsManifold 𝓘(ℝ, MorseModel m) ∞ N] [T2Space N]
    {k : SmoothRiemannianMetric 𝓘(ℝ, MorseModel m) N}
    (F : (N × ℝ) ≃ₘ⟮𝓘(ℝ, MorseModel m).prod 𝓘(ℝ), I⟯ M)
    (hg : Diffeomorph.pullbackMetricCross g F = k.prod (euclideanMetric (E := ℝ)))
    (y : N) (t : ℝ) : metricScalarAt g (F (y, t)) = metricScalarAt k y := by
  have e : localPullMetric g F F.isLocalDiffeomorph = Diffeomorph.pullbackMetricCross g F := by
    apply SmoothRiemannianMetric.ext_inner
    intro p v w
    rw [localPullMetric_inner, Diffeomorph.pullbackMetricCross_inner]
  rw [← metricScalarAt_localPull g F F.isLocalDiffeomorph, e, hg,
    metricScalarAt_productMetric, euclideanMetric_scalarCurvature, add_zero]

variable [ConnectedSpace M] [SigmaCompactSpace M]

private lemma core (h : normalizedGradientRicciSoliton g f)
    (hs : ∀ x, metricScalarAt g x = (n : ℝ) / 2) : EinsteinProduct 0 g f := by
  have hp : CompactSpace M ∧ ∀ x, f x = (n : ℝ) / 2 := by
    by_cases hz : Module.finrank ℝ (MorseModel n) = 0
    · let _ : Subsingleton (MorseModel n) := Module.finrank_zero_iff.mp hz
      let _ : Subsingleton H := I.injective.subsingleton
      let _ : DiscreteTopology M := ChartedSpace.discreteTopology H M
      let _ : Subsingleton M := subsingleton_of_preconnected_totallyDisconnected
      refine ⟨Subsingleton.compactSpace, fun x => ?_⟩
      have hg : gradFun g f x = 0 :=
        @Subsingleton.elim (MorseModel n) _ _ _
      have he := h.2.2 x
      rw [normGradSqFun_def, hg, map_zero, add_zero, hs] at he
      exact he.symm
    let _ : NeZero (Module.finrank ℝ (MorseModel n)) := ⟨hz⟩
    have hd : Module.finrank ℝ (MorseModel n) = n := by simp [MorseModel]
    have hv : variance g f f = 0 := by
      rw [(potential_variance h).2, hd, show metricScalarAt g = _ from funext hs,
        mean_const h, sub_self]
    have he := (eq_mean h f (square h f _ (normalizedGradientRicciSoliton_potential_nonneg h)
      (fun _ => le_rfl))).mp hv
    rw [mean h, hd] at he
    have hc := (normalizedGradientRicciSoliton_potential_isProperMap h).isCompact_preimage
      (isCompact_singleton (x := (n : ℝ) / 2))
    have eu : (f : M → ℝ) ⁻¹' {(n : ℝ) / 2} = univ := Set.eq_univ_of_forall he
    rw [eu] at hc
    exact ⟨isCompact_univ_iff.mp hc, he⟩
  rw [EinsteinProduct]
  refine ⟨hp.1, hp.2, ?_⟩
  intro x v w
  have hh := ((height_test g f 0).mp (Submodule.zero_mem _)).1 x v w
  have he : (f : M → ℝ) = fun y => (0 : C^∞⟮I, M; ℝ⟯) y + (n : ℝ) / 2 := by
    funext y
    simpa using hp.2 y
  have hr := h.2.1 x v w
  rw [he, Operator.hessFun_add_const, hh, add_zero] at hr
  exact hr


private lemma assemble {r : ℕ} (h : normalizedGradientRicciSoliton g f)
    (hf : GaussianFactors r g f) (hs : ∀ x, metricScalarAt g x = ((n : ℝ) - r) / 2) :
    EinsteinProduct r g f := by
  induction r generalizing n H M with
  | zero => exact core h (by simpa using hs)
  | succ r ih =>
    rw [GaussianFactors] at hf
    obtain ⟨m, hd, N, top, chart, man, sep, sigma, k, ψ, F, conn, hψ, hg, hp, _, hrest⟩ := hf
    rw [EinsteinProduct]
    refine ⟨m, hd, N, top, chart, man, sep, sigma, k, ψ, F, conn, hψ, hg, hp, ih hψ hrest ?_⟩
    intro y
    rw [← line_scalar F hg y 0, hs, ← hd]
    push_cast
    ring

private lemma product_scalar {r : ℕ} (h : normalizedGradientRicciSoliton g f)
    (hp : EinsteinProduct r g f) :
    ∀ x, metricScalarAt g x = ((n : ℝ) - r) / 2 := by
  induction r generalizing n H M with
  | zero =>
    rw [EinsteinProduct] at hp
    intro x
    have e : f = (ContMDiffMap.const ((n : ℝ) / 2) : C^∞⟮I, M; ℝ⟯) :=
      ContMDiffMap.ext hp.2.1
    have hg : gradFun g f x = 0 := by
      rw [e]
      exact Operator.gradFun_const g _ x
    have hs := h.2.2 x
    rw [normGradSqFun_def, hg, map_zero, add_zero, hp.2.1] at hs
    simpa using hs
  | succ r ih =>
    rw [EinsteinProduct] at hp
    obtain ⟨m, hd, N, top, chart, man, sep, sigma, k, ψ, F, conn, hψ, hg, _, hrest⟩ := hp
    intro x
    obtain ⟨⟨y, t⟩, rfl⟩ := F.surjective x
    change metricScalarAt g (F (y, t)) = _
    rw [line_scalar F hg y t, ih hψ hrest, ← hd]
    push_cast
    ring

/-- Equality for the whole half eigenspace is exactly the normalized product
of a compact Einstein shrinker (possibly a point) and the Gaussian factors. -/
-- BEGIN READER product_rigidity
theorem product_rigidity (h : normalizedGradientRicciSoliton g f) (hn : 0 < n) :
    let q := Module.finrank ℝ (heights g f)
    (q : ℝ) / 2 ≤ variance g f f ∧
      (variance g f f = (q : ℝ) / 2 ↔ EinsteinProduct q g f) := by
  have hd : Module.finrank ℝ (MorseModel n) = n := by simp [MorseModel]
  let _ : NeZero (Module.finrank ℝ (MorseModel n)) := ⟨by rw [hd]; omega⟩
  obtain ⟨bound, eq⟩ := count h
  rw [hd] at eq
  exact ⟨bound, eq.trans ⟨assemble h (maximal h), product_scalar h⟩⟩
-- END READER product_rigidity

omit [SigmaCompactSpace M] in
/-- A product given independently has exactly the displayed number of lines. -/
-- BEGIN READER product_count
theorem product_count {r : ℕ} (hp : EinsteinProduct r g f) :
    Module.finrank ℝ (heights g f) = r := by
  induction r generalizing n H M with
  | zero =>
    rw [EinsteinProduct] at hp
    let _ := (multiplicity g f).1
    have e : f = (ContMDiffMap.const ((n : ℝ) / 2) : C^∞⟮I, M; ℝ⟯) :=
      ContMDiffMap.ext hp.2.1
    have hz (u : heights g f) : u = 0 := by
      apply Subtype.ext
      ext x
      have he := ((height_test g f u.val).mp u.property).2 x
      have hg : gradFun g f x = 0 := by rw [e]; exact Operator.gradFun_const g _ x
      rw [hg, map_zero, zero_apply] at he
      change u.val x = 0
      linarith
    exact Module.finrank_zero_iff.mpr ⟨fun a b => (hz a).trans (hz b).symm⟩
  | succ r ih =>
    rw [EinsteinProduct] at hp
    obtain ⟨m, _, N, top, chart, man, sep, sigma, k, ψ, F, conn, _, hg, hf, hrest⟩ := hp
    obtain ⟨e, _⟩ := eigenspaces F hg hf
    let _ := (multiplicity k ψ).1
    rw [← e.finrank_eq, Module.finrank_prod, Module.finrank_self, ih hrest]
-- END READER product_count

/-- The other extreme has no Gaussian factor. -/
-- BEGIN READER zero_variance
theorem zero_variance (h : normalizedGradientRicciSoliton g f) (hn : 0 < n) :
    variance g f f = 0 ↔ EinsteinProduct 0 g f := by
  have hd : Module.finrank ℝ (MorseModel n) = n := by simp [MorseModel]
  let _ : NeZero (Module.finrank ℝ (MorseModel n)) := ⟨by rw [hd]; omega⟩
  obtain ⟨lo, eq⟩ := product_rigidity h hn
  constructor
  · intro hz
    have hq : Module.finrank ℝ (heights g f) = 0 := by
      rw [hz] at lo
      have : (Module.finrank ℝ (heights g f) : ℝ) = 0 :=
        le_antisymm (by linarith) (by positivity)
      exact_mod_cast this
    simpa [hq] using eq.mp (by simpa [hq] using hz)
  · intro hp
    rw [product_count hp] at eq
    simpa using eq.mpr hp
-- END READER zero_variance

end Products


section UpperBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [NeZero (Module.finrank ℝ E)]
  {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private lemma strict_step (h : normalizedGradientRicciSoliton g f)
    (hng : ¬ isGaussianGradientRicciSoliton g f 1) (j : ℕ) (hj : 0 < j) :
    avg g f (fun x => f x ^ (j + 1)) <
      ((Module.finrank ℝ E : ℝ) / 2 + j) * avg g f (fun x => f x ^ j) := by
  let μ := riemannianVolumeMeasure I M g
  let _ : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  obtain ⟨hi, he⟩ := recurrence h j
  have pos (x : M) : 0 < (j : ℝ) * f x ^ (j - 1) * metricScalarAt g x * Real.exp (-f x) := by
    have hr := normalizedGradientRicciSoliton_scalar_pos_of_not_isGaussian h hng x
    have hf : 0 < f x := by
      have he' : metricScalarAt g x + normGradSqFun g f x = f x := h.2.2 x
      linarith only [he', hr, normGradSqFun_nonneg g f x]
    positivity
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  rw [← he]
  apply lt_add_of_pos_right
  apply div_pos _ (mass_pos h)
  exact integral_pos_of_integrable_nonneg_nonzero (μ := μ) (x := p)
    (((continuous_const.mul (f.contMDiff.continuous.pow _)).mul
      (scalar_cont h)).mul (weight f)) hi (fun x => (pos x).le) (pos p).ne'

private lemma gaussian_moments (h : normalizedGradientRicciSoliton g f)
    (hg : isGaussianGradientRicciSoliton g f 1) (j : ℕ) :
    avg g f (fun x => f x ^ j) =
      ∏ i ∈ Finset.range j, ((Module.finrank ℝ E : ℝ) / 2 + i) := by
  induction j with
  | zero => simp [mean_const h]
  | succ j ih =>
    have he := (recurrence h j).2
    simp only [isGaussianGradientRicciSoliton_scalarCurvature_eq_zero hg, mul_zero,
      mean_const h, add_zero] at he
    rw [he, ih, Finset.prod_range_succ, mul_comm]

/-- Gaussian moment comparison. Every integer order starting at two detects
the Gaussian, with an actual global isometry preserving the potential. -/
-- BEGIN READER gaussian
theorem gaussian (h : normalizedGradientRicciSoliton g f) (j : ℕ) (hj : 2 ≤ j) :
    let b := ∏ i ∈ Finset.range j, ((Module.finrank ℝ E : ℝ) / 2 + i)
    avg g f (fun x => f x ^ j) ≤ b ∧
      (avg g f (fun x => f x ^ j) = b ↔
        ∃ F : M ≃ₘ⟮I, 𝓘(ℝ, E)⟯ E, Diffeomorph.pullbackMetricCross euclideanMetric F = g ∧
          f = gaussianPotential.comp F.toContMDiffMap) := by
  intro b
  have scale : scaleMetric 1 zero_lt_one g = g := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [scaleMetric_one]
  by_cases hg : isGaussianGradientRicciSoliton g f 1
  · have he := gaussian_moments h hg j
    obtain ⟨_, F, hF, hf⟩ := isGaussianGradientRicciSoliton_exists_diffeomorph_of_hamiltonNormalized
      hg (normalizedGradientRicciSoliton_hamilton_normalized h)
    rw [scale] at hF
    exact ⟨he.le, fun _ => ⟨F, hF, hf⟩, fun _ => he⟩
  have lt : avg g f (fun x => f x ^ j) < b := by
    unfold b
    induction j, hj using Nat.le_induction with
    | base =>
      have hstep := strict_step h hg 1 (by decide)
      simpa [Finset.prod_range_succ, mean h, mul_comm] using hstep
    | succ n hn ih =>
      rw [Finset.prod_range_succ, mul_comm]
      exact (strict_step h hg n (by omega)).trans_le
        (mul_le_mul_of_nonneg_left ih.le (by positivity))
  refine ⟨lt.le, fun he => (lt.ne he).elim, ?_⟩
  rintro ⟨F, hF, hf⟩
  refine (hg ⟨zero_lt_one, F, 0, ?_, ?_⟩).elim
  · rwa [scale]
  · rw [← hf]
    ext x
    exact add_zero _
-- END READER gaussian

/-- Maximal variance recognizes Euclidean space, with no shift in the potential. -/
-- BEGIN READER maximal_variance
theorem maximal_variance (h : normalizedGradientRicciSoliton g f) :
    variance g f f ≤ (Module.finrank ℝ E : ℝ) / 2 ∧
      (variance g f f = (Module.finrank ℝ E : ℝ) / 2 ↔
        ∃ F : M ≃ₘ⟮I, 𝓘(ℝ, E)⟯ E, Diffeomorph.pullbackMetricCross euclideanMetric F = g ∧
          f = gaussianPotential.comp F.toContMDiffMap) := by
  obtain ⟨le, eq⟩ := gaussian h 2 le_rfl
  have hm := (recurrence h 1).2
  have hv := (potential_variance h).2
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.cast_zero, Nat.cast_one,
    add_zero, one_mul, Nat.sub_self, pow_zero, pow_one, mean h] at le eq hm
  refine ⟨by linarith only [le, hm, hv], ?_⟩
  rw [← eq]
  constructor <;> intro e <;> linarith only [hm, hv, e]
-- END READER maximal_variance

end UpperBound

end RicciFlow.Geometry.ShrinkerMoments
