/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Estimates.TaylorIntegral
import RicciFlow.Geometry.Operator.HessianSegments
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.HessianIntegrability

/-! Integrated full Hessians control the actual first derivative and
first-order Taylor remainder along geodesics. No minimizing assumption is
needed until these estimates are applied to distance variation. -/

noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff ENNReal Topology
namespace RicciFlow.Geometry.Operator
open DifferentialGeometry Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
open Geometry.Riemannian Geometry.Riemannian.Exponential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] [T2Space M] in
private theorem deriv_comp_eq_inner_grad_velocity_on
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {U : Set M}
    (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) {t : ℝ} (ht : γ t ∈ U) :
    deriv (f ∘ γ) t = g.inner (γ t) (gradFun g f (γ t))
      (mfderiv 𝓘(ℝ, ℝ) I γ t 1) := by
  have hd := Analysis.Calculus.deriv_comp_mfderiv_along I f γ t
    ((hf.contMDiffAt (hU.mem_nhds ht)).mdifferentiableAt (by simp))
    (hγ.contMDiffAt.mdifferentiableAt (by simp))
  change deriv (f ∘ γ) t = mfderiv I 𝓘(ℝ, ℝ) f (γ t)
    (mfderiv 𝓘(ℝ, ℝ) I γ t 1) at hd
  exact hd.trans (inner_gradFun g f (γ t) _).symm

/-- The change of the actual gradient pairing along a geodesic is
controlled by the integrated full Hessian and the squared speed. -/
theorem enorm_gradient_pairing_sub_le_hessian
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {U : Set M}
    (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    {a b : ℝ} (hab : a ≤ b)
    (hgeo : Geodesic.IsGeodesicOn (I := I) g γ (Icc a b))
    (hpath : MapsTo γ (Icc a b) U) :
    ‖g.inner (γ b) (gradFun g f (γ b)) (mfderiv 𝓘(ℝ, ℝ) I γ b 1) -
      g.inner (γ a) (gradFun g f (γ a)) (mfderiv 𝓘(ℝ, ℝ) I γ a 1)‖ₑ ≤
      ∫⁻ s in Icc a b,
        ENNReal.ofReal (Real.sqrt (normSq0S g (γ s) 2 (hessTensorAt g f (γ s)))) *
          ENNReal.ofReal (g.inner (γ s) (mfderiv 𝓘(ℝ, ℝ) I γ s 1)
            (mfderiv 𝓘(ℝ, ℝ) I γ s 1)) := by
  have hreg : ContDiffOn ℝ 1 (deriv (f ∘ γ)) (Icc a b) := by
    intro s hs
    have hc : ContDiffAt ℝ 2 (f ∘ γ) s :=
      (contMDiffAt_iff_contDiffAt.mp
        ((hf.contMDiffAt (hU.mem_nhds (hpath hs))).comp s hγ.contMDiffAt)).of_le
          (by norm_num)
    exact (hc.derivWithin (by norm_num)).contDiffWithinAt
  rw [← deriv_comp_eq_inner_grad_velocity_on g hU hf hγ (hpath ⟨hab, le_rfl⟩),
    ← deriv_comp_eq_inner_grad_velocity_on g hU hf hγ (hpath ⟨le_rfl, hab⟩)]
  apply (enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hreg hab).trans
  apply setLIntegral_mono' measurableSet_Icc
  intro s hs
  exact enorm_deriv2_comp_geodesic_le g hU hf hγ (hgeo s hs) (hpath hs)

end RicciFlow.Geometry.Operator
namespace RicciFlow.Geometry.Operator
open DifferentialGeometry Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
open Geometry.Riemannian Geometry.Riemannian.Exponential
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The actual first-order Taylor remainder along a geodesic is controlled
by its full Hessian, with the parameter interval length kept explicit. -/
theorem enorm_geodesic_taylor_one_le_hessian
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {U : Set M}
    (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    {a b : ℝ} (hab : a ≤ b)
    (hgeo : Geodesic.IsGeodesicOn (I := I) g γ (Icc a b))
    (hpath : MapsTo γ (Icc a b) U) :
    ‖f (γ b) - f (γ a) - (b - a) *
      g.inner (γ a) (gradFun g f (γ a)) (mfderiv 𝓘(ℝ, ℝ) I γ a 1)‖ₑ ≤
      ENNReal.ofReal (b - a) * ∫⁻ s in Icc a b,
        ENNReal.ofReal (Real.sqrt (normSq0S g (γ s) 2 (hessTensorAt g f (γ s)))) *
          ENNReal.ofReal (g.inner (γ s) (mfderiv 𝓘(ℝ, ℝ) I γ s 1)
            (mfderiv 𝓘(ℝ, ℝ) I γ s 1)) := by
  have hreg (s : ℝ) (hs : s ∈ Icc a b) : ContDiffAt ℝ 2 (f ∘ γ) s :=
    (contMDiffAt_iff_contDiffAt.mp
      ((hf.contMDiffAt (hU.mem_nhds (hpath hs))).comp s hγ.contMDiffAt)).of_le
        (by norm_num)
  have ht := RicciFlow.Analysis.Estimates.enorm_sub_taylor_one_le_lintegral_deriv2 hab hreg
  rw [deriv_comp_eq_inner_grad_velocity_on g hU hf hγ (hpath ⟨le_rfl, hab⟩)] at ht
  apply ht.trans
  apply mul_le_mul' le_rfl
  apply setLIntegral_mono' measurableSet_Icc
  intro s hs
  exact enorm_deriv2_comp_geodesic_le g hU hf hγ (hgeo s hs) (hpath hs)

end RicciFlow.Geometry.Operator


namespace RicciFlow.Geometry.Operator
open DifferentialGeometry Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
open Geometry.Riemannian Geometry.Riemannian.Exponential
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PseudoEMetricSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The endpoint gradient pairings on an actual unit-speed geodesic differ
by at most its integrated full Hessian norm. -/
theorem abs_gradient_pairing_sub_unit_geodesic_le
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    (p : M) (u : TangentSpace I p) (hu : g.inner p u u = 1)
    {ell : ℝ} (hell : 0 ≤ ell)
    (hpath : MapsTo (intrinsicGeodesic g hEnorm p u) (Icc 0 ell) U) :
    let σ := intrinsicGeodesic g hEnorm p u
    |g.inner (σ ell) (gradFun g f (σ ell)) (mfderiv 𝓘(ℝ, ℝ) I σ ell 1) -
      g.inner p (gradFun g f p) u| ≤
      ∫ s in Icc (0 : ℝ) ell,
        Real.sqrt (normSq0S g (σ s) 2 (hessTensorAt g f (σ s))) := by
  dsimp only
  let σ := intrinsicGeodesic g hEnorm p u
  have hσ := intrinsicGeodesic_contMDiff g hEnorm p u
  have hb := enorm_gradient_pairing_sub_le_hessian g hU hf hσ hell
    ((intrinsicGeodesic_isGeodesic g hEnorm p u).isGeodesicOn _) hpath
  have hvel0 : (mfderiv 𝓘(ℝ, ℝ) I σ 0 1 : E) = (u : E) :=
    intrinsicGeodesic_mfderiv_zero g hEnorm p u
  change ‖g.inner (σ ell) (gradFun g f (σ ell)) (mfderiv 𝓘(ℝ, ℝ) I σ ell 1) -
    g.inner (σ 0) (gradFun g f (σ 0)) (mfderiv 𝓘(ℝ, ℝ) I σ 0 1)‖ₑ ≤ _ at hb
  rw [hvel0, show σ 0 = p from intrinsicGeodesic_zero g hEnorm p u] at hb
  have henergy : (∫⁻ s in Icc (0 : ℝ) ell,
      ENNReal.ofReal (Real.sqrt (normSq0S g (σ s) 2 (hessTensorAt g f (σ s)))) *
        ENNReal.ofReal (g.inner (σ s) (mfderiv 𝓘(ℝ, ℝ) I σ s 1)
          (mfderiv 𝓘(ℝ, ℝ) I σ s 1))) =
      ∫⁻ s in Icc (0 : ℝ) ell,
        ENNReal.ofReal (Real.sqrt (normSq0S g (σ s) 2 (hessTensorAt g f (σ s)))) := by
    apply setLIntegral_congr_fun measurableSet_Icc
    intro s _
    have hs := (intrinsicGeodesic_speedSq_eq g hEnorm p u s).trans hu
    change g.inner (σ s) (mfderiv 𝓘(ℝ, ℝ) I σ s 1)
      (mfderiv 𝓘(ℝ, ℝ) I σ s 1) = 1 at hs
    dsimp only
    rw [hs, ENNReal.ofReal_one, mul_one]
  rw [henergy] at hb
  have hc : ContinuousOn (fun s =>
      Real.sqrt (normSq0S g (σ s) 2 (hessTensorAt g f (σ s)))) (Icc 0 ell) := by
    intro s hs
    exact (Real.continuous_sqrt.continuousAt.comp
      ((continuousAt_normSq_hessTensorAt_of_contMDiffOn g hU hf (hpath hs)).comp
        hσ.continuous.continuousAt)).continuousWithinAt
  rw [← ofReal_integral_eq_lintegral_ofReal hc.integrableOn_Icc
    (Eventually.of_forall fun _ => Real.sqrt_nonneg _), ← ofReal_norm, Real.norm_eq_abs] at hb
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => Real.sqrt_nonneg _)).mp hb

end
end RicciFlow.Geometry.Operator
namespace RicciFlow.Geometry.Operator
open DifferentialGeometry Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
open Geometry.Riemannian Geometry.Riemannian.Exponential
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PseudoEMetricSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The actual first-order Taylor remainder on a unit-speed geodesic
is bounded by its length times the Hessian integral. -/
theorem abs_taylor_one_unit_geodesic_le
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    (p : M) (u : TangentSpace I p) (hu : g.inner p u u = 1)
    {ell : ℝ} (hell : 0 ≤ ell)
    (hpath : MapsTo (intrinsicGeodesic g hEnorm p u) (Icc 0 ell) U) :
    let σ := intrinsicGeodesic g hEnorm p u
    |f (σ ell) - f p - ell * g.inner p (gradFun g f p) u| ≤
      ell * ∫ s in Icc (0 : ℝ) ell,
        Real.sqrt (normSq0S g (σ s) 2 (hessTensorAt g f (σ s))) := by
  dsimp only
  let σ := intrinsicGeodesic g hEnorm p u
  have hσ := intrinsicGeodesic_contMDiff g hEnorm p u
  have hb := enorm_geodesic_taylor_one_le_hessian g hU hf hσ hell
    ((intrinsicGeodesic_isGeodesic g hEnorm p u).isGeodesicOn _) hpath
  have hvel0 : (mfderiv 𝓘(ℝ, ℝ) I σ 0 1 : E) = (u : E) :=
    intrinsicGeodesic_mfderiv_zero g hEnorm p u
  change ‖f (σ ell) - f (σ 0) - (ell - 0) *
    g.inner (σ 0) (gradFun g f (σ 0)) (mfderiv 𝓘(ℝ, ℝ) I σ 0 1)‖ₑ ≤ _ at hb
  rw [hvel0, show σ 0 = p from intrinsicGeodesic_zero g hEnorm p u, sub_zero] at hb
  have henergy : (∫⁻ s in Icc (0 : ℝ) ell,
      ENNReal.ofReal (Real.sqrt (normSq0S g (σ s) 2 (hessTensorAt g f (σ s)))) *
        ENNReal.ofReal (g.inner (σ s) (mfderiv 𝓘(ℝ, ℝ) I σ s 1)
          (mfderiv 𝓘(ℝ, ℝ) I σ s 1))) =
      ∫⁻ s in Icc (0 : ℝ) ell,
        ENNReal.ofReal (Real.sqrt (normSq0S g (σ s) 2 (hessTensorAt g f (σ s)))) := by
    apply setLIntegral_congr_fun measurableSet_Icc
    intro s _
    have hs := (intrinsicGeodesic_speedSq_eq g hEnorm p u s).trans hu
    change g.inner (σ s) (mfderiv 𝓘(ℝ, ℝ) I σ s 1)
      (mfderiv 𝓘(ℝ, ℝ) I σ s 1) = 1 at hs
    dsimp only
    rw [hs, ENNReal.ofReal_one, mul_one]
  rw [henergy] at hb
  have hc : ContinuousOn (fun s =>
      Real.sqrt (normSq0S g (σ s) 2 (hessTensorAt g f (σ s)))) (Icc 0 ell) := by
    intro s hs
    exact (Real.continuous_sqrt.continuousAt.comp
      ((continuousAt_normSq_hessTensorAt_of_contMDiffOn g hU hf (hpath hs)).comp
        hσ.continuous.continuousAt)).continuousWithinAt
  rw [← ofReal_integral_eq_lintegral_ofReal hc.integrableOn_Icc
    (Eventually.of_forall fun _ => Real.sqrt_nonneg _), ← ENNReal.ofReal_mul hell,
    ← ofReal_norm, Real.norm_eq_abs] at hb
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg hell (integral_nonneg fun _ => Real.sqrt_nonneg _))).mp hb

end
end RicciFlow.Geometry.Operator
