/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import DifferentialGeometry.Analysis.ODE.Flow.Complete
import DifferentialGeometry.Analysis.Calculus.Cutoff.Compact
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
import DifferentialGeometry.Geometry.Metric.CurveSpeed
import DifferentialGeometry.Geometry.Metric.LieDerivative.Cartan
import DifferentialGeometry.Geometry.Metric.Evaluation
import DifferentialGeometry.Bundle.FiberBundleHausdorff
import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
import DifferentialGeometry.Geometry.Metric.Pullback.Completeness
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion
import RicciFlow.Geometry.Flow.MetricVariation

/-! # Global flows of Killing and homothetic fields

On each bounded time interval, first integrate a compactly supported multiple
of the field. The squared norm of the original field along this auxiliary
orbit controls the distance traveled independently of the cutoff.
-/

noncomputable section

open Bundle Filter Set Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.DeTurck DifferentialGeometry.PDE.RicciFlow.Pullback
open DifferentialGeometry.Analysis.ODE
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.Geometry.KillingFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M] {g : SmoothRiemannianMetric I M}
  {γ : ℝ → M} {c : ℝ}

local notation "VF" => Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯

omit [I.Boundaryless] in
-- BEGIN READER energy_derivative
theorem energy_derivative (g : SmoothRiemannianMetric I M) (V : VF) {χ : M → ℝ}
    (hγ : IsMIntegralCurve γ (fun x => χ x • V x)) (t : ℝ) :
    HasDerivAt (fun s => g.inner (γ s) (V (γ s)) (V (γ s)))
      (χ (γ t) * lieDerivMetric g V (γ t) (V (γ t)) (V (γ t))) t := by
  let e := fun x => g.inner x (V x) (V x)
  have he : MDifferentiableAt I 𝓘(ℝ, ℝ) e (γ t) :=
    (Metric.contMDiff_metric_inner g V V).mdifferentiableAt (by simp)
  have eq : mfderiv I 𝓘(ℝ, ℝ) e (γ t) (V (γ t)) =
      lieDerivMetric g V (γ t) (V (γ t)) (V (γ t)) := by
    exact (LeviCivita_isMetricCompatible g (V.mdifferentiable _) (V.mdifferentiable _)
      (mem_univ _) (V (γ t))).trans (cartan_formula_for_lie_deriv_metric g V _ _ _).symm
  have hf : HasFDerivAt (e ∘ γ)
      ((mfderiv I 𝓘(ℝ, ℝ) e (γ t)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (χ (γ t) • V (γ t)))) t :=
    hasMFDerivAt_iff_hasFDerivAt.mp (he.hasMFDerivAt.comp t (hγ t))
  have h := @HasFDerivAt.hasDerivAt ℝ _ ℝ _ _ _ (e ∘ γ) t
    IsBoundedSMul.continuousSMul _ hf
  change HasDerivAt (e ∘ γ)
    (mfderiv I 𝓘(ℝ, ℝ) e (γ t) ((1 : ℝ) • χ (γ t) • V (γ t))) t at h
  rw [one_smul, map_smul, eq] at h
  exact h
-- END READER energy_derivative

omit [I.Boundaryless] in
-- BEGIN READER constant_speed
theorem constant_speed {V : VF} (kill : lieDerivMetric g V = 0) {χ : M → ℝ}
    (hγ : IsMIntegralCurve γ (fun x => χ x • V x)) (t : ℝ) :
    g.inner (γ t) (V (γ t)) (V (γ t)) = g.inner (γ 0) (V (γ 0)) (V (γ 0)) := by
  have d (s : ℝ) : HasDerivAt (fun u => g.inner (γ u) (V (γ u)) (V (γ u))) 0 s := by
    have h := energy_derivative g V hγ s
    rw [kill] at h
    simpa using h
  exact is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt) (fun s => (d s).deriv) t 0
-- END READER constant_speed

omit [I.Boundaryless] in
-- BEGIN READER orbit_speed
theorem orbit_speed {K : VF} (kill : lieDerivMetric g K = 0)
    (hγ : IsMIntegralCurve γ K) (t : ℝ) :
    g.inner (γ t) (K (γ t)) (K (γ t)) = g.inner (γ 0) (K (γ 0)) (K (γ 0)) := by
  exact constant_speed (χ := fun _ => 1) kill (by simpa only [one_smul] using hγ) t
-- END READER orbit_speed

private theorem exponential_bound {q b : ℝ → ℝ} {A : ℝ}
    (dq : ∀ s, HasDerivAt q (b s * q s) s) (hq : ∀ s, 0 ≤ q s)
    (hb : ∀ s, |b s| ≤ A) (t : ℝ) : q t ≤ q 0 * Real.exp (A * |t|) := by
  let f := fun a s => q s / Real.exp (a * s)
  have df (a s : ℝ) : HasDerivAt (f a)
      ((b s - a) * q s / Real.exp (a * s)) s := by
    have h := (dq s).div (((hasDerivAt_id' s).const_mul a).exp) (Real.exp_pos _).ne'
    convert h using 1
    field_simp
  have base (a : ℝ) : f a 0 = q 0 := by simp [f]
  rcases le_total 0 t with ht | ht
  · have mono := antitone_of_hasDerivAt_nonpos (df A) (fun s =>
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (abs_le.mp (hb s)).2) (hq s))
        (Real.exp_pos _).le)
    have h := mono ht
    rw [base] at h
    rw [abs_of_nonneg ht]
    exact (div_le_iff₀ (Real.exp_pos _)).mp h
  · have mono := monotone_of_hasDerivAt_nonneg (df (-A)) (fun s =>
      div_nonneg (mul_nonneg (sub_nonneg.mpr (abs_le.mp (hb s)).1) (hq s))
        (Real.exp_pos _).le)
    have h := mono ht
    rw [base] at h
    rw [abs_of_nonpos ht, mul_neg, ← neg_mul]
    exact (div_le_iff₀ (Real.exp_pos _)).mp h

omit [I.Boundaryless] in
-- BEGIN READER cutoff_bound
theorem cutoff_bound {V : VF} {χ : M → ℝ}
    (scale : ∀ x u w, lieDerivMetric g V x u w = c * g.inner x u w)
    (small : ∀ x, |χ x| ≤ 1) (hγ : IsMIntegralCurve γ (fun x => χ x • V x)) (t : ℝ) :
    g.inner (γ t) (V (γ t)) (V (γ t)) ≤
      g.inner (γ 0) (V (γ 0)) (V (γ 0)) * Real.exp (|c| * |t|) := by
  let q := fun s => g.inner (γ s) (V (γ s)) (V (γ s))
  apply exponential_bound (q := q) (b := fun s => χ (γ s) * c)
  · intro s
    have h := energy_derivative g V hγ s
    rw [scale, ← mul_assoc] at h
    exact h
  · exact fun s => metric_inner_self_nonneg g _ _
  · intro s
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (small _)
-- END READER cutoff_bound

omit [I.Boundaryless] in
-- BEGIN READER travel
theorem travel {V : VF} {χ : M → ℝ}
    (scale : ∀ x u w, lieDerivMetric g V x u w = c * g.inner x u w)
    (small : ∀ x, |χ x| ≤ 1) (hγ : IsMIntegralCurve γ (fun x => χ x • V x))
    (smooth : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) {t T : ℝ} (ht : |t| ≤ T) :
    riemannianEDistOf g (γ 0) (γ t) ≤ ENNReal.ofReal
      (Real.sqrt (g.inner (γ 0) (V (γ 0)) (V (γ 0)) * Real.exp (|c| * T)) * T) := by
  let C := Real.sqrt (g.inner (γ 0) (V (γ 0)) (V (γ 0)) * Real.exp (|c| * T))
  have hC (s : ℝ) (hs : |s| ≤ T) : Real.sqrt (g.inner (γ s)
      (mfderiv 𝓘(ℝ, ℝ) I γ s 1) (mfderiv 𝓘(ℝ, ℝ) I γ s 1)) ≤ C := by
    have vel : mfderiv 𝓘(ℝ, ℝ) I γ s 1 = χ (γ s) • V (γ s) := by
      rw [(hγ s).mfderiv]
      exact one_smul ℝ _
    rw [vel, sqrt_inner_smul]
    refine (mul_le_of_le_one_left (Real.sqrt_nonneg _) (small _)).trans ?_
    apply Real.sqrt_le_sqrt
    refine (cutoff_bound scale small hγ s).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hs (abs_nonneg _))) (metric_inner_self_nonneg g _ _)
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  rcases abs_le.mp ht with ⟨left, right⟩
  rcases le_total 0 t with pos | neg
  · refine (riemannianEDistOf_le_of_curve_speed_bound g pos smooth.contMDiffOn
      (C := C) (fun s hs => hC s ?_)).trans
        (mul_le_mul_right (ENNReal.ofReal_le_ofReal (by linarith : t - 0 ≤ T)) _)
    rw [abs_of_pos hs.1]
    exact hs.2.le.trans right
  · rw [riemannianEDistOf_comm]
    refine (riemannianEDistOf_le_of_curve_speed_bound g neg smooth.contMDiffOn
      (C := C) (fun s hs => hC s ?_)).trans
        (mul_le_mul_right (ENNReal.ofReal_le_ofReal (by linarith : 0 - t ≤ T)) _)
    rw [abs_of_neg hs.2]
    linarith [hs.1]
-- END READER travel

variable [SigmaCompactSpace M]

-- BEGIN READER global_curves
theorem global_curves {V : VF} (complete : RiemannianMetricComplete g)
    (scale : ∀ x u w, lieDerivMetric g V x u w = c * g.inner x u w)
    (x : M) : ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ V := by
  by_cases dim : Module.finrank ℝ E = 0
  · have sub : Subsingleton E := Module.finrank_zero_iff.mp dim
    have zero : V x = 0 := by
      apply (tangentSpaceModelContinuousLinearEquiv (I := I) x).injective
      exact sub.elim _ _
    exact ⟨fun _ => x, rfl, isMIntegralCurve_const zero⟩
  let : NeZero (Module.finrank ℝ E) := ⟨dim⟩
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  apply (exists_isMIntegralCurve_iff_exists_isMIntegralCurveOn_Ioo
    (v := V) (V.contMDiff.of_le (by norm_num)) x).mpr
  intro a
  let T := |a|
  let R := Real.sqrt (g.inner x (V x) (V x) * Real.exp (|c| * T)) * T
  let B := {y | riemannianEDistOf g x y ≤ ENNReal.ofReal R}
  have compact : IsCompact B := complete.closedEBall_isCompact x R
  obtain ⟨χ, smooth, supp, one, _, range⟩ :=
    DifferentialGeometry.Analysis.exists_mfd_bump (I := I) compact isOpen_univ (subset_univ _)
  let W := fun y => χ y • V y
  have hw : ContMDiff I I.tangent ∞ (fun y => (⟨y, W y⟩ : TangentBundle I M)) :=
    smooth.smul_section V.contMDiff
  have support : HasCompactSupport W := supp.smul_right
  have all := exists_globalIntegralCurve_of_compactSupport W hw support
  let η := curveAt W all x
  have start : η 0 = x := curveAt_zero W all x
  have ode : IsMIntegralCurve η W := curveAt_integralCurve W all x
  have regular : ContMDiff 𝓘(ℝ, ℝ) I 1 η :=
    ((contMDiff_curveAt W hw all).comp
      (contMDiff_id.prodMk (contMDiff_const (c := x)))).of_le (by norm_num)
  have bound (y) : |χ y| ≤ 1 := by
    have r := range ⟨y, rfl⟩
    rw [abs_of_nonneg r.1]
    exact r.2
  refine ⟨η, start, ?_⟩
  intro t ht
  have htT : |t| ≤ T := (abs_lt.mpr ht).le.trans (le_abs_self a)
  have inside : η t ∈ B := by
    have h := travel scale bound ode regular htT
    rw [start] at h
    exact h
  have χt : χ (η t) = 1 :=
    (eventually_nhdsSet_iff_forall.mp one _ inside).self_of_nhds
  have same : W (η t) = V (η t) := by simp only [W, χt, one_smul]
  have h := ode t
  rw [same] at h
  exact h.hasMFDerivWithinAt
-- END READER global_curves

-- BEGIN READER global_flow
theorem global_flow {V : VF} (complete : RiemannianMetricComplete g)
    (scale : ∀ x u w, lieDerivMetric g V x u w = c * g.inner x u w) :
    ∃ Φ : ℝ → M ≃ₘ⟮I, I⟯ M,
      (∀ x, IsMIntegralCurve (fun s => Φ s x) V) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2) ∧
      Φ 0 = Diffeomorph.refl I M ∞ ∧
      (∀ s t, Φ (s + t) = (Φ s).trans (Φ t)) ∧
      (∀ t, (Φ t).symm = Φ (-t)) := by
  have hc := global_curves complete scale
  exact ⟨curveAtDiffeomorph V V.contMDiff hc, curveAt_integralCurve V hc,
    contMDiff_curveAt V V.contMDiff hc, curveAtDiffeomorph_zero V V.contMDiff hc,
    curveAtDiffeomorph_add V V.contMDiff hc, curveAtDiffeomorph_symm V V.contMDiff hc⟩
-- END READER global_flow

-- BEGIN READER isometric_flow
theorem isometric_flow {K : VF} (complete : RiemannianMetricComplete g)
    (kill : lieDerivMetric g K = 0) :
    ∃ Φ : ℝ → M ≃ₘ⟮I, I⟯ M,
      (∀ x, IsMIntegralCurve (fun s => Φ s x) K) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2) ∧
      Φ 0 = Diffeomorph.refl I M ∞ ∧
      (∀ s t, Φ (s + t) = (Φ s).trans (Φ t)) ∧
      (∀ t, (Φ t).symm = Φ (-t)) ∧
      (∀ t, Diffeomorph.pullbackMetric g (Φ t) = g) ∧
      (∀ t x y, riemannianEDistOf g (Φ t x) (Φ t y) = riemannianEDistOf g x y) := by
  have hz (x) (u w : TangentSpace I x) :
      lieDerivMetric g K x u w = 0 * g.inner x u w := by
    rw [kill, zero_mul]
    rfl
  obtain ⟨Φ, ode, smooth, start, add, inv⟩ := global_flow complete hz
  have iso (t : ℝ) : Diffeomorph.pullbackMetric g (Φ t) = g := by
    have fixed : Diffeomorph.pullbackMetric g (Φ t) =
        Diffeomorph.pullbackMetric g (Φ 0) := by
      apply SmoothRiemannianMetric.ext_inner
      intro x v w
      let f (s : ℝ) := g.inner (Φ s x) (mfderiv I I (Φ s) x v) (mfderiv I I (Φ s) x w)
      have d (s : ℝ) : HasDerivAt f 0 s := by
        have h := Variation.flow_metric_pairing_hasDerivAt g K Φ ode smooth s x v w
        rw [kill] at h
        exact h
      rw [Diffeomorph.pullbackMetric_inner, Diffeomorph.pullbackMetric_inner]
      exact is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt)
        (fun s => (d s).deriv) t 0
    rw [fixed, start, Diffeomorph.pullbackMetric_refl]
  refine ⟨Φ, ode, smooth, start, add, inv, iso, ?_⟩
  intro t x y
  rw [← Diffeomorph.pullbackMetric_edist, iso]
-- END READER isometric_flow

end RicciFlow.Geometry.KillingFlow
