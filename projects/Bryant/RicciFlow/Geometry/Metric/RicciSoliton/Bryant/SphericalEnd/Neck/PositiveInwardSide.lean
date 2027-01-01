/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.CompactInwardSide
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.SolitonCalculus

/-!
# A curvature test for the compact side of a steady soliton neck

The soliton and Hamilton identities express the signed mean curvature of a
regular potential level in terms of the scalar curvature and Ricci curvature
in the gradient direction. On a compact level the strict radial Ricci
pinching on the round product cylinder therefore supplies a uniform positive
weighted mean curvature gap.
-/

open Bundle Set Manifold Filter Metric
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian.Exponential

noncomputable section
namespace BryantBlueprint.SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [MetricSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [SigmaCompactSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
omit [SigmaCompactSpace M] in
/-- Uniform strict radial pinching on a compact regular section gives a uniform
positive weighted mean-curvature excess. This step takes place solely on the
smooth locus and uses no metric completeness or global scalar sign. -/
theorem exists_uniform_inward_gap (g : SmoothRiemannianMetric I₄ M)
    (f : C^∞⟮I₄, M; ℝ⟯) (hsol : gradientRicciSoliton g (-f) 0) {B : ℝ}
    (hE : ∀ x, hamiltonEnergy g f x = B ^ 2) {K : Set M}
    (hK : IsCompact K) (hne : K.Nonempty)
    (hpin : ∀ x ∈ K, 2 * ricciTensor g x (gradFun g f x) (gradFun g f x) <
      metricScalarAt g x * normGradSqFun g f x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∃ (v : ℝ) (n : TangentSpace I₄ x),
      0 < v ∧ g.inner x n n = 1 ∧ gradientFun g f x = v • n ∧
      δ ≤ (laplacian (LeviCivita g) g f x - hessFun g f x n n) / v + v - B := by
  let q := normGradSqFun g f
  let v := fun x => Real.sqrt (q x)
  let Q := fun x => ricciTensor g x (gradFun g f x) (gradFun g f x)
  let A := fun x => Q x / q x
  let H := fun x => (metricScalarAt g x - A x) / v x
  let gap := fun x => H x + v x - B
  have hq (x : M) (hx : x ∈ K) : 0 < q x := by
    by_contra! h
    have hz : gradFun g f x = 0 := by
      by_contra h'
      exact (g.pos x _ h').not_ge h
    have hp := hpin x hx
    simp only [normGradSqFun, hz, map_zero, mul_zero, lt_self_iff_false] at hp
  have hqc : Continuous q := (normGradSqFun_contMDiff g f.contMDiff).continuous
  have hvc : Continuous v := Real.continuous_sqrt.comp hqc
  have hQc : Continuous Q := (ricciTensor_pairing_contMDiff g (gradG g f).contMDiff
    (gradG g f).contMDiff).continuous
  have hv (x : M) (hx : x ∈ K) : 0 < v x := Real.sqrt_pos.mpr (hq x hx)
  have hAc : ContinuousOn A K := hQc.continuousOn.div hqc.continuousOn (fun x hx => (hq x hx).ne')
  have hHc : ContinuousOn H K := ((metricScalar_smooth g).continuous.continuousOn.sub hAc).div
    hvc.continuousOn (fun x hx => (hv x hx).ne')
  have hgc : ContinuousOn gap K := (hHc.add hvc.continuousOn).sub continuousOn_const
  have hpos (x : M) (hx : x ∈ K) : 0 < gap x := by
    have hham := hE x
    change metricScalarAt g x + q x = _ at hham
    have hpin' : 2 * A x < metricScalarAt g x := by
      dsimp only [A]
      rw [← mul_div_assoc, div_lt_iff₀ (hq x hx)]
      exact hpin x hx
    apply inward_mean_gap_pos (hv x hx) (R := metricScalarAt g x) (radialRic := A x)
    · dsimp only [v]
      rwa [Real.sq_sqrt (hq x hx).le]
    · exact mul_div_cancel₀ _ (hv x hx).ne'
    · exact hpin'
  obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn hne hgc
  refine ⟨gap z,hpos z hz,?_⟩
  intro x hx
  let n : TangentSpace I₄ x := (v x)⁻¹ • gradFun g f x
  have hqv : v x ^ 2 = q x := Real.sq_sqrt (hq x hx).le
  have hn : g.inner x n n = 1 := by
    change g.inner x ((v x)⁻¹ • gradFun g f x) ((v x)⁻¹ • gradFun g f x) = 1
    simp only [map_smul, smul_apply, smul_eq_mul]
    change (v x)⁻¹ * ((v x)⁻¹ * q x) = 1
    rw [← hqv]
    field_simp [(hv x hx).ne']
  have hgrad : gradientFun g f x = v x • n := by
    change gradFun g f x = v x • ((v x)⁻¹ • gradFun g f x)
    rw [smul_smul, mul_inv_cancel₀ (hv x hx).ne', one_smul]
  have hrad : hessFun g f x n n = A x := by
    have he : ((-f : C^∞⟮I₄, M; ℝ⟯) : M → ℝ) = (-1 : ℝ) • (f : M → ℝ) := by
      funext y
      simp
    have h := hsol x n n
    rw [he, hessFun_smul] at h
    change _ + (-1 : ℝ) * hessFun g f x n n = _ at h
    have hid : hessFun g f x n n = ricciTensor g x n n := by linarith
    rw [hid]
    dsimp only [n, A, Q]
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [← hqv]
    ring
  have hlap : laplacian (LeviCivita g) g f x = metricScalarAt g x := by
    have htrace := gradientRicciSoliton_trace hsol x
    have hneg := laplacian_const_smul (I := I₄) (LeviCivita g) g (-1)
      (fun y => f.contMDiff.mdifferentiable (by simp) y) ((gradG g f).mdifferentiable x)
    have he : (-1 : ℝ) • (f : M → ℝ) = ((-f : C^∞⟮I₄, M; ℝ⟯) : M → ℝ) := by
      funext y
      simp
    rw [he, laplacian_levi_eq g (-f).contMDiff x] at hneg
    change ΔG g (-f) x = -1 * laplacian (LeviCivita g) g f x at hneg
    simp only [mul_zero, zero_div] at htrace
    linarith
  refine ⟨v x, n, hv x hx, hn, hgrad, ?_⟩
  rw [hlap, hrad]
  exact hmin hx

variable [RiemannianBundle (fun x : M ↦ TangentSpace I₄ x)] [IsRiemannianManifold I₄ M]
  [CompleteSpace M] [IsContinuousRiemannianBundle (Euc 4) (fun x : M ↦ TangentSpace I₄ x)]

/-- For Ric = Hess f, the inward side of a compact level satisfying
`2 Ric(grad f,grad f) < R |grad f|²` has compact closure. Only the side
condition close to that level and nonnegative scalar curvature are global
inputs to the comparison beyond completeness and the soliton identities. -/
theorem isCompact_closure_of_radially_pinched_steady_level [ProperSpace M]
    (g : SmoothRiemannianMetric I₄ M) (hg : IsMetricNorm (I := I₄) (M := M) g)
    (f : C^∞⟮I₄, M; ℝ⟯) (hsol : gradientRicciSoliton g (-f) 0) {B : ℝ} (hB : 0 ≤ B)
    (hE : ∀ x, hamiltonEnergy g f x = B ^ 2) (hR : ∀ x, 0 ≤ metricScalarAt g x)
    {K U : Set M} (hK : IsCompact K) (hne : K.Nonempty) (hU : IsOpen U)
    (hfront : frontier U ⊆ K) (hin : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, y ∈ U → f y < f x)
    (hpin : ∀ x ∈ K, 2 * ricciTensor g x (gradFun g f x) (gradFun g f x) <
      metricScalarAt g x * normGradSqFun g f x) : IsCompact (closure U) := by
  obtain ⟨δ,hδ,hgap⟩ := exists_uniform_inward_gap g f hsol hE hK hne hpin
  exact isCompact_closure_of_weighted_inward_side g hg f hsol hB hδ hE hR hK hne hU hfront hin hgap

end BryantBlueprint.SphericalEnd
