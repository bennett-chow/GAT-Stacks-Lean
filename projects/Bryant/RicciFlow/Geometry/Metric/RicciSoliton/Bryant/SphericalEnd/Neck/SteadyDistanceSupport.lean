/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.DistanceBranch
import RicciFlow.Geometry.Comparison.Distance.RicciMetricGerm
import DifferentialGeometry.Bundle.SmoothScalarGerm
import DifferentialGeometry.Geometry.Comparison.Laplacian.Radial
import Mathlib.Analysis.Calculus.Deriv.CompMul

/-!
# Weighted upper distance supports on a steady soliton

Qin's Calabi tail gives a smooth upper support for the distance, including at
the cut locus. Its terminal minimizing segment has length at least half the
distance. Applying the steady index comparison on this segment yields a bound
for the drift Laplacian using Hamilton's identity.
-/

open Bundle Set Manifold Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Variation

noncomputable section
namespace BryantBlueprint.SphericalEnd

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T2Space M] [SigmaCompactSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M ↦ TangentSpace I₄ x)] [PseudoEMetricSpace M]
  [IsRiemannianManifold I₄ M] [CompleteSpace M]
  [IsContinuousRiemannianBundle (Euc 4) (fun x : M ↦ TangentSpace I₄ x)]

private theorem branch_support_radial_hessian {g : SmoothRiemannianMetric I₄ M}
    {hg : IsMetricNorm (I := I₄) (M := M) g} {p : M} (B : ExponentialInverseBranch g hg p)
    (u : TangentSpace I₄ p) (hs : tangentSpaceModelContinuousLinearEquiv (I := I₄) p u ∈
      B.hom.source) (hu : 0 < g.inner p u u) (a : ℝ) :
    let x := expMapIntrinsic g hg p u
    let r := fun y => a + branchRadius g B y
    hessFun g r x (gradientFun g r x) (gradientFun g r x) = 0 := by
  let x := expMapIntrinsic g hg p u
  let h := branchRadius g B
  let V : TangentSpace I₄ x := curveVelocity (I := I₄) (intrinsicGeodesic g hg p u) 1
  obtain ⟨U, hU, hx, hreg⟩ := branchRadius_open B hs hu
  have hgr : gradientFun g (fun y => a + h y) x = gradientFun g h x := by
    have hmd := ((hreg x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
    calc
      _ = gradientFun g (fun _ : M => a) x + gradientFun g h x :=
        gradientFun_add g mdifferentiableAt_const hmd
      _ = _ := by rw [gradientFun_const, zero_add]
  have hv : gradientFun g h x = (Real.sqrt (g.inner p u u))⁻¹ • V := by
    exact grad_branchRadius B hs hu
  have hrad : hessFun g h x V V = 0 := branchHess_radial B hs hu
  have hh := hessFun_add_const (I := I₄) g a hU hreg hx
  change hessFun g (fun y => a + h y) x _ _ = 0
  rw [show hessFun g (fun y => a + h y) x = hessFun g h x from hh, hgr, hv]
  simp only [map_smul, LinearMap.smul_apply, hrad, smul_zero]

/-- The Calabi upper support at any point of positive finite distance has
unit gradient and drift Laplacian bounded by the Hamilton speed plus six
times the reciprocal distance. The convention is `Ric = Hess f`. -/
theorem exists_steady_distance_upper_support_on_lens (g : SmoothRiemannianMetric I₄ M)
    (hg : IsMetricNorm (I := I₄) (M := M) g) (f : C^∞⟮I₄, M; ℝ⟯)
    {B : ℝ} (hB : 0 ≤ B)
    {O x : M} (hOx : O ≠ x) (hfin : riemannianEDist I₄ O x ≠ ⊤)
    (hhess : ∀ y, riemannianEDist I₄ O y + riemannianEDist I₄ y x ≤ riemannianEDist I₄ O x →
      ∀ V : TangentSpace I₄ y, hessFun g f y V V = ricciTensor g y V V)
    (hgrad : ∀ y, riemannianEDist I₄ O y + riemannianEDist I₄ y x ≤ riemannianEDist I₄ O x →
      normGradSqFun g f y ≤ B ^ 2) :
    let r := (riemannianEDist I₄ O x).toReal
    ∃ ρ : M → ℝ, ContMDiff I₄ 𝓘(ℝ, ℝ) ∞ ρ ∧ ρ x = r ∧
      (∀ᶠ y in 𝓝 x, (riemannianEDist I₄ O y).toReal ≤ ρ y) ∧
      g.inner x (gradientFun g ρ x) (gradientFun g ρ x) = 1 ∧
      hessFun g ρ x (gradientFun g ρ x) (gradientFun g ρ x) = 0 ∧
      laplacian (LeviCivita g) g ρ x + g.inner x (gradFun g f x) (gradientFun g ρ x) ≤
        6 / r + B := by
  let r := (riemannianEDist I₄ O x).toReal
  have hr : 0 < r := ENNReal.toReal_pos (fun h => hOx (riemannianEDist_eq_zero_imp_eq O x h)) hfin
  obtain ⟨v, hexp, hlen⟩ := minExp_of_ne_top (I := I₄) g hg O x hfin
  obtain ⟨tail⟩ := exists_calabiTail (I := I₄) g hg v hexp hlen hr rfl
  let ℓ := tail.terminalLength
  let e := ℓ⁻¹ • tail.endpointVector
  let γ := intrinsicGeodesic g hg tail.splitPoint e
  let ρ := fun y => tail.initialLength + branchRadius g tail.branch y
  have hℓ : 0 < ℓ := tail.terminalLength_pos
  have he : ℓ • e = tail.endpointVector := by simp [e, smul_smul, hℓ.ne']
  have hsrc : tangentSpaceModelContinuousLinearEquiv (I := I₄) tail.splitPoint (ℓ • e) ∈
      tail.branch.hom.source := he ▸ tail.source_mem
  have hend : γ ℓ = x := tail.intrinsicGeodesic_normalized_tangent_ell
  have hlens (t : ℝ) (ht : t ∈ Icc 0 ℓ) :
      riemannianEDist I₄ O (γ t) + riemannianEDist I₄ (γ t) x ≤ riemannianEDist I₄ O x := by
    have hleft := intrinsicGeodesic_riemannianEDist_le g hg tail.splitPoint e ht.1
    have hright := intrinsicGeodesic_riemannianEDist_le g hg tail.splitPoint e ht.2
    change riemannianEDist I₄ (γ 0) (γ t) ≤ _ at hleft
    change riemannianEDist I₄ (γ t) (γ ℓ) ≤ _ at hright
    have hzero : γ 0 = tail.splitPoint := intrinsicGeodesic_zero g hg _ _
    have hunit : g.inner tail.splitPoint e e = 1 := tail.inner_normalized_tangent
    rw [hzero,hunit,Real.sqrt_one,one_mul,sub_zero] at hleft
    rw [hend,hunit,Real.sqrt_one,one_mul] at hright
    have h₁ := riemannianEDist_triangle (I := I₄) (x := O) (y := tail.splitPoint) (z := γ t)
    rw [tail.initial_edist] at h₁
    calc
      _ ≤ (ENNReal.ofReal tail.initialLength + ENNReal.ofReal t) + ENNReal.ofReal (ℓ-t) :=
        add_le_add (h₁.trans (add_le_add_right hleft _)) hright
      _ = _ := by
        rw [← ENNReal.ofReal_add tail.initialLength_nonneg ht.1,
          ← ENNReal.ofReal_add (add_nonneg tail.initialLength_nonneg ht.1) (sub_nonneg.mpr ht.2),
          show tail.initialLength + t + (ℓ-t) = r by linarith [tail.length_sum],
          ENNReal.ofReal_toReal hfin]
  have hcomp := branch_laplacian_add_potential_deriv_le_on_segment g hg f hB hℓ
    tail.splitPoint e tail.inner_normalized_tangent tail.branch hsrc
    (fun _ hη h₀ h₁ => tail.arcLength_normalized_tangent_le rfl hη h₀ (h₁.trans hend))
    (fun t ht => hhess _ (hlens t ht) _) (fun t ht => hgrad _ (hlens t ht))
  change laplacian (LeviCivita g) g (branchRadius g tail.branch) (γ ℓ) + deriv (f ∘ γ) ℓ ≤
    3 / ℓ + B at hcomp
  rw [hend] at hcomp
  have hscale : f ∘ intrinsicGeodesic g hg tail.splitPoint tail.endpointVector =
      fun t => (f ∘ γ) (ℓ * t) := by
    funext t
    dsimp only [Function.comp_apply, γ]
    rw [← intrinsicGeodesic_smul g hg tail.splitPoint _ t,
      ← intrinsicGeodesic_smul g hg tail.splitPoint _ (ℓ * t), ← he, smul_smul, mul_comm t ℓ]
  have hinner := tail.inner_grad_support_eq_deriv f
  rw [hscale, deriv_comp_mul_left, mul_one, smul_eq_mul, mul_div_cancel_left₀ _ hℓ.ne'] at hinner
  have hu : 0 < g.inner tail.splitPoint tail.endpointVector tail.endpointVector := by
    apply Real.sqrt_pos.mp
    rw [tail.endpointVector_norm]
    exact hℓ
  obtain ⟨U, hU, hx, hbr⟩ := branchRadius_open tail.branch tail.source_mem hu
  rw [tail.exp_eq] at hx
  have hdiff : ∀ᶠ y in 𝓝 x, MDifferentiableAt I₄ 𝓘(ℝ, ℝ) (branchRadius g tail.branch) y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact ((hbr y hy).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have hlap : laplacian (LeviCivita g) g ρ x =
      laplacian (LeviCivita g) g (branchRadius g tail.branch) x :=
    laplacian_add_const (LeviCivita g) g tail.initialLength hdiff (gradientFun_mdiffOn g hU hbr hx)
  obtain ⟨hρ, hρx, _, _, hunit⟩ := MetricFamily.calabi_support_regularity g hg tail
  have hrad := branch_support_radial_hessian tail.branch tail.endpointVector tail.source_mem hu
    tail.initialLength
  dsimp only at hrad
  rw [tail.exp_eq] at hrad
  have hρU : ContMDiffOn I₄ 𝓘(ℝ, ℝ) ∞ ρ U := contMDiffOn_const.add hbr
  obtain ⟨F, hF, hFgerm⟩ := exists_smooth_germ hU hx hρU
  have hvalue := hFgerm.eq_of_nhds
  have hgrad : gradientFun g F x = gradientFun g ρ x := by
    unfold gradientFun metricSharp mvfderiv
    rw [hFgerm.mfderiv_eq (I := I₄) (I' := 𝓘(ℝ, ℝ)), hvalue]
    rfl
  have hHess := hessFun_congr g hFgerm
  have hLap := laplacian_congr_of_eventuallyEq (LeviCivita g) g hF.contMDiffAt hρ hFgerm
  refine ⟨F, hF, hvalue.trans hρx, ?_, hgrad ▸ hunit, ?_, ?_⟩
  · filter_upwards [tail.branch.hom.open_target.mem_nhds tail.target_mem, hFgerm] with y hy hFy
    rw [hFy]
    have ht := riemannianEDist_triangle (I := I₄) (x := O) (y := tail.splitPoint) (z := y)
    have hdist := ht.trans (add_le_add tail.initial_edist.le (tail.branch.edist_le_radius hy))
    have hbranch : 0 ≤ branchRadius g tail.branch y := Real.sqrt_nonneg _
    rw [← ENNReal.ofReal_add tail.initialLength_nonneg hbranch] at hdist
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hdist).trans_eq
      (ENNReal.toReal_ofReal (add_nonneg tail.initialLength_nonneg hbranch))
  · rw [hHess, hgrad]
    exact hrad
  · rw [hLap, hgrad, hlap, hinner]
    have hratio : 3 / ℓ ≤ 6 / r := by
      apply (div_le_div_iff₀ hℓ hr).2
      have := tail.half_le_terminalLength
      change r / 2 ≤ ℓ at this
      linarith
    exact hcomp.trans (add_le_add_left hratio B)

/-- Global steady equations yield the weighted distance support at every regular endpoint. -/
theorem exists_steady_distance_upper_support (g : SmoothRiemannianMetric I₄ M)
    (hg : IsMetricNorm (I := I₄) (M := M) g) (f : C^∞⟮I₄, M; ℝ⟯)
    (hsol : gradientRicciSoliton g (-f) 0) {B : ℝ} (hB : 0 ≤ B)
    (hE : ∀ x, hamiltonEnergy g f x = B ^ 2) (hR : ∀ x, 0 ≤ metricScalarAt g x)
    {O x : M} (hOx : O ≠ x) (hfin : riemannianEDist I₄ O x ≠ ⊤) :
    let r := (riemannianEDist I₄ O x).toReal
    ∃ ρ : M → ℝ, ContMDiff I₄ 𝓘(ℝ, ℝ) ∞ ρ ∧ ρ x = r ∧
      (∀ᶠ y in 𝓝 x, (riemannianEDist I₄ O y).toReal ≤ ρ y) ∧
      g.inner x (gradientFun g ρ x) (gradientFun g ρ x) = 1 ∧
      hessFun g ρ x (gradientFun g ρ x) (gradientFun g ρ x) = 0 ∧
      laplacian (LeviCivita g) g ρ x + g.inner x (gradFun g f x) (gradientFun g ρ x) ≤
        6 / r + B := by
  apply exists_steady_distance_upper_support_on_lens g hg f hB hOx hfin
    (fun y _ V => outward_hessian_diagonal hsol y V)
  intro y _
  have he := hE y
  change metricScalarAt g y + normGradSqFun g f y = _ at he
  linarith [hR y]

end BryantBlueprint.SphericalEnd
