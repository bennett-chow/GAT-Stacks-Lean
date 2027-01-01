/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.SemilinearGradient
import RicciFlow.Geometry.Operator.GaussianQuantile
import RicciFlow.Analysis.Heat.Evolving.KernelOrder
import Mathlib.Topology.Order.DenselyOrdered
/-!
# Bamler's inverse-Gaussian gradient comparison

The original variance-two inverse is expressed using the standard Gaussian
quantile multiplied by sqrt(2 sigma). The actual heat solution and metric are
smooth on the closed slab; time derivatives are used only in its interior.
The initial weight T may be zero, in which case no initial gradient bound is
needed. Same-kernel corollaries are conditional on the supplied kernel contract.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter Manifold MeasureTheory ProbabilityTheory
open scoped ContDiff Topology Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
/-- Bamler Theorem 4.1: inverse-Gaussian gradient comparison, including T = 0. -/
theorem gaussian_inverse_gradient_le_one
    {g : ℝ → SmoothRiemannianMetric I M} {a b s t T : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b) (has : a ≤ s) (htb : t ≤ b) (hT : 0 ≤ T)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s t ×ˢ univ))
    (hi : ∀ r ∈ Icc s t, ∀ y, u r y ∈ Ioo (0 : ℝ) 1)
    (hforward : ∀ r ∈ Ioo s t, ∀ y : M, HasDerivAt (fun q => u q y)
      (laplacian (LeviCivita (g r)) (g r) (u r) y) r)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (hinit : 0 < T → ∀ x,
      Real.sqrt ((g s).inner x
        (gradientFun (g s) (fun y => Real.sqrt (2*T) * gaussianQuantile 0 1 (u s y)) x)
        (gradientFun (g s)
          (fun y => Real.sqrt (2*T) * gaussianQuantile 0 1 (u s y)) x)) ≤ 1)
    {r : ℝ} (hr : r ∈ Icc s t) (hσ : 0 < T + r - s) (x : M) :
    Real.sqrt ((g r).inner x
      (gradientFun (g r) (fun y => Real.sqrt (2*(T+r-s)) * gaussianQuantile 0 1 (u r y)) x)
      (gradientFun (g r)
        (fun y => Real.sqrt (2*(T+r-s)) * gaussianQuantile 0 1 (u r y)) x)) ≤ 1 := by
  let q : ℝ → M → ℝ := fun r y => gaussianQuantile 0 1 (u r y)
  have hq : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry q) (Icc s t ×ˢ univ) := by
    intro p hp
    exact (contDiffOn_standardGaussianQuantile.contDiffAt
      (isOpen_Ioo.mem_nhds (hi p.1 hp.1 p.2))).contMDiffAt.comp_contMDiffWithinAt p (hu p hp)
  have hqf (v : ℝ) (hv : v ∈ Icc s t) : ContMDiff I 𝓘(ℝ) ∞ (q v) := by
    rw [← contMDiffOn_univ]
    exact hq.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun y _ => ⟨hv,mem_univ y⟩)
  have hscale (v : ℝ) (hv : v ∈ Icc s t) (c : ℝ) (hc : 0 ≤ c) (y : M) :
      (g v).inner y
        (gradientFun (g v) (fun z => Real.sqrt (2*c) * q v z) y)
        (gradientFun (g v) (fun z => Real.sqrt (2*c) * q v z) y) =
      2*c * (g v).inner y (gradientFun (g v) (q v) y) (gradientFun (g v) (q v) y) := by
    have he := gradientFun_const_smul (g v) (Real.sqrt (2*c))
      ((hqf v hv).mdifferentiableAt (x := y) (by simp))
    simp only [Pi.smul_def,smul_eq_mul] at he
    rw [he]
    simp only [map_smul,smul_apply,smul_eq_mul]
    have hs := Real.sq_sqrt (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hc)
    calc
      _ = Real.sqrt (2*c)^2 * (g v).inner y
          (gradientFun (g v) (q v) y) (gradientFun (g v) (q v) y) := by ring
      _ = _ := by rw [hs]
  have hin : ∀ y, 2*T * (g s).inner y
      (gradientFun (g s) (q s) y) (gradientFun (g s) (q s) y) ≤ 1 := by
    intro y
    rcases hT.eq_or_lt with he | hp
    · rw [← he]; norm_num
    · have h := hinit hp y
      change Real.sqrt ((g s).inner y
        (gradientFun (g s) (fun z => Real.sqrt (2*T) * q s z) y)
        (gradientFun (g s) (fun z => Real.sqrt (2*T) * q s z) y)) ≤ 1 at h
      rw [hscale s ⟨le_rfl,hr.1.trans hr.2⟩ T hT y] at h
      simpa using (Real.sqrt_le_iff.mp h).2
  have h := semilinear_weighted_gradient_sq_le_one hg has htb hT q hq
    (fun v hv y => by
      have huf : ContMDiff I 𝓘(ℝ) 2 (u v) := by
        rw [← contMDiffOn_univ]
        exact (hu.comp (contMDiffOn_const.prodMk contMDiffOn_id)
          (fun z _ => ⟨⟨hv.1.le,hv.2.le⟩,mem_univ z⟩)).of_le (by simp)
      exact heat_standardGaussianQuantile (g v) huf (hi v ⟨hv.1.le,hv.2.le⟩ y)
        (hforward v hv y)) hSR hin r hr x
  change Real.sqrt ((g r).inner x
    (gradientFun (g r) (fun y => Real.sqrt (2*(T+r-s)) * q r y) x)
    (gradientFun (g r) (fun y => Real.sqrt (2*(T+r-s)) * q r y) x)) ≤ 1
  rw [hscale r hr (T+r-s) hσ.le x]
  exact Real.sqrt_le_iff.mpr ⟨by norm_num,by simpa using h⟩
end RicciFlow.Analysis.Heat.Evolving
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private theorem heat_gradient_sq_gaussianProfile_of_open
    {g : ℝ → SmoothRiemannianMetric I M} {a b s t : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s t ×ˢ univ))
    (hi : ∀ r ∈ Icc s t, ∀ y, u r y ∈ Ioo (0 : ℝ) 1)
    (hforward : ∀ r ∈ Ioo s t, ∀ y : M, HasDerivAt (fun q => u q y)
      (laplacian (LeviCivita (g r)) (g r) (u r) y) r)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (x : M) :
    2*(t-s) * (g t).inner x (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x) ≤
      standardGaussianProfile (u t x)^2 := by
  have h := gaussian_inverse_gradient_le_one hg has htb (T := 0) le_rfl u hu hi hforward hSR
    (fun h => (lt_irrefl 0 h).elim) ⟨hst.le,le_rfl⟩ (by simpa using sub_pos.mpr hst) x
  simp only [zero_add] at h
  have huf : ContMDiff I 𝓘(ℝ) ∞ (u t) := by
    rw [← contMDiffOn_univ]
    exact hu.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun y _ => ⟨⟨hst.le,le_rfl⟩,mem_univ y⟩)
  have hqf : MDifferentiableAt I 𝓘(ℝ) (fun y => gaussianQuantile 0 1 (u t y)) x := by
    have hd := (hasDerivAt_standardGaussianQuantile (hi t ⟨hst.le,le_rfl⟩ x)).differentiableAt
    exact hd.mdifferentiableAt.comp x (huf.mdifferentiableAt (by simp))
  have hscale := gradientFun_const_smul (g t) (Real.sqrt (2*(t-s))) hqf
  simp only [Pi.smul_def,smul_eq_mul] at hscale
  rw [hscale,gradient_standardGaussianQuantile (g t)
    (huf.mdifferentiableAt (by simp)) (hi t ⟨hst.le,le_rfl⟩ x)] at h
  have hb := (Real.sqrt_le_iff.mp h).2
  simp only [map_smul,smul_apply,smul_eq_mul,one_pow] at hb
  have hp := standardGaussianProfile_pos (hi t ⟨hst.le,le_rfl⟩ x)
  have hs := Real.sq_sqrt (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sub_pos.mpr hst).le)
  have hm := mul_le_mul_of_nonneg_left hb (sq_nonneg (standardGaussianProfile (u t x)))
  have he : standardGaussianProfile (u t x)^2 *
      (Real.sqrt (2*(t-s)) * ((standardGaussianProfile (u t x))⁻¹ *
        (Real.sqrt (2*(t-s)) * ((standardGaussianProfile (u t x))⁻¹ *
          (g t).inner x (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x))))) =
      2*(t-s) * (g t).inner x (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x) := by
    field_simp [hp.ne']
    rw [hs]
  rw [he,mul_one] at hm
  exact hm
end RicciFlow.Analysis.Heat.Evolving
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
/-- Squared sharp heat gradient bound, retaining both closed probability endpoints. -/
theorem heat_gradient_sq_le_gaussianProfile
    {g : ℝ → SmoothRiemannianMetric I M} {a b s t : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s t ×ˢ univ))
    (hi : ∀ r ∈ Icc s t, ∀ y, u r y ∈ Icc (0 : ℝ) 1)
    (hforward : ∀ r ∈ Ioo s t, ∀ y : M, HasDerivAt (fun q => u q y)
      (laplacian (LeviCivita (g r)) (g r) (u r) y) r)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (x : M) :
    2*(t-s) * (g t).inner x (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x) ≤
      standardGaussianProfile (u t x)^2 := by
  let v : ℝ → ℝ → M → ℝ := fun ε r y => (1-2*ε)*u r y + ε
  have hv (ε : ℝ) : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (v ε)) (Icc s t ×ˢ univ) :=
    (contMDiffOn_const.mul hu).add contMDiffOn_const
  have hub (r : ℝ) (hr : r ∈ Icc s t) : ContMDiff I 𝓘(ℝ) ∞ (u r) := by
    rw [← contMDiffOn_univ]
    exact hu.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun y _ => ⟨hr,mem_univ y⟩)
  have hb (ε : ℝ) (he : ε ∈ Icc (0 : ℝ) (1/2)) (r : ℝ) (hr : r ∈ Icc s t) (y : M) :
      v ε r y ∈ Icc ε (1-ε) := by
    have hc : 0 ≤ 1-2*ε := by linarith [he.2]
    have hl := mul_nonneg hc (hi r hr y).1
    have hh := mul_le_mul_of_nonneg_left (hi r hr y).2 hc
    dsimp only [v]
    constructor <;> linarith
  have hgrad (ε : ℝ) (y : M) : gradientFun (g t) (v ε t) y =
      (1-2*ε) • gradientFun (g t) (u t) y := by
    have hs : ContMDiff I 𝓘(ℝ) ∞ (fun z => (1-2*ε)*u t z) :=
      contMDiff_const.mul (hub t ⟨hst.le,le_rfl⟩)
    rw [show v ε t = (fun z => (1-2*ε)*u t z + ε) from rfl,
      gradientFun_add (g t) (hs.mdifferentiableAt (by simp)) mdifferentiableAt_const,
      gradientFun_const,add_zero]
    exact gradientFun_const_smul (g t) _ ((hub t ⟨hst.le,le_rfl⟩).mdifferentiableAt (by simp))
  have heq (ε : ℝ) (r : ℝ) (hr : r ∈ Ioo s t) (y : M) :
      HasDerivAt (fun q => v ε q y) (laplacian (LeviCivita (g r)) (g r) (v ε r) y) r := by
    have hs : ContMDiff I 𝓘(ℝ) ∞ (fun z => (1-2*ε)*u r z) :=
      contMDiff_const.mul (hub r ⟨hr.1.le,hr.2.le⟩)
    have hsc : laplacian (LeviCivita (g r)) (g r) (v ε r) y =
        (1-2*ε)*laplacian (LeviCivita (g r)) (g r) (u r) y := by
      rw [show v ε r = (fun z => (1-2*ε)*u r z + ε) from rfl,
        laplacian_add_at (LeviCivita (g r)) (g r)
          (Eventually.of_forall (hs.mdifferentiable (by simp)))
          (Eventually.of_forall (fun _ => mdifferentiableAt_const))
          (gradientFun_mdiffAt (g r) hs y)
          (gradientFun_mdiffAt (g r) contMDiff_const y),
        laplacian_const,add_zero]
      exact laplacian_const_smul (LeviCivita (g r)) (g r) _
        ((hub r ⟨hr.1.le,hr.2.le⟩).mdifferentiable (by simp))
        (gradientFun_mdiffAt (g r) (hub r ⟨hr.1.le,hr.2.le⟩) y)
    rw [hsc]
    exact ((hforward r hr y).const_mul (1-2*ε)).add_const ε
  let N : ℝ := (g t).inner x (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x)
  have hh (ε : ℝ) (he : ε ∈ Ioo (0 : ℝ) (1/2)) :
      2*(t-s)*(1-2*ε)^2*N ≤ standardGaussianProfile (v ε t x)^2 := by
    have ho (r : ℝ) (hr : r ∈ Icc s t) (y : M) : v ε r y ∈ Ioo (0 : ℝ) 1 :=
      ⟨he.1.trans_le (hb ε ⟨he.1.le,he.2.le⟩ r hr y).1,
        lt_of_le_of_lt (hb ε ⟨he.1.le,he.2.le⟩ r hr y).2 (by linarith [he.1])⟩
    have h := heat_gradient_sq_gaussianProfile_of_open hg has hst htb (v ε) (hv ε) ho (heq ε) hSR x
    rw [hgrad] at h
    simp only [map_smul,smul_apply,smul_eq_mul] at h
    convert h using 1
    dsimp only [N]
    ring
  have hL : Continuous (fun ε : ℝ => 2*(t-s)*(1-2*ε)^2*N) := by fun_prop
  have hR : ContinuousOn (fun ε : ℝ => standardGaussianProfile (v ε t x)^2)
      (Icc (0 : ℝ) (1/2)) := by
    apply (continuousOn_standardGaussianProfile.comp
      (show ContinuousOn (fun ε : ℝ => v ε t x) (Icc (0 : ℝ) (1/2)) from
        (by dsimp only [v]; fun_prop)) ?_).pow 2
    intro ε he
    exact ⟨he.1.trans (hb ε he t ⟨hst.le,le_rfl⟩ x).1,
      (hb ε he t ⟨hst.le,le_rfl⟩ x).2.trans (by linarith [he.1])⟩
  have hcl : closure (Ioo (0 : ℝ) (1/2)) = Icc (0 : ℝ) (1/2) := closure_Ioo (by norm_num)
  have h := le_on_closure hh hL.continuousOn (by rwa [hcl])
    (show (0 : ℝ) ∈ closure (Ioo (0 : ℝ) (1/2)) by rw [hcl]; norm_num)
  simpa only [v,N,mul_zero,sub_zero,one_mul,add_zero,one_pow,mul_one] using h
end RicciFlow.Analysis.Heat.Evolving
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
/-- Sharp gradient norm bound for an actual [0,1]-valued smooth heat solution. -/
theorem heat_gradient_le_gaussianProfile
    {g : ℝ → SmoothRiemannianMetric I M} {a b s t : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s t ×ˢ univ))
    (hi : ∀ r ∈ Icc s t, ∀ y, u r y ∈ Icc (0 : ℝ) 1)
    (hforward : ∀ r ∈ Ioo s t, ∀ y : M, HasDerivAt (fun q => u q y)
      (laplacian (LeviCivita (g r)) (g r) (u r) y) r)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (x : M) :
    Real.sqrt ((g t).inner x (gradientFun (g t) (u t) x) (gradientFun (g t) (u t) x)) ≤
      standardGaussianProfile (u t x) / Real.sqrt (2*(t-s)) := by
  have h := Real.sqrt_le_sqrt
    (heat_gradient_sq_le_gaussianProfile hg has hst htb u hu hi hforward hSR x)
  have hc : 0 < 2*(t-s) := mul_pos (by norm_num) (sub_pos.mpr hst)
  have hp : 0 ≤ standardGaussianProfile (u t x) := by
    by_cases hx : u t x ∈ Ioo (0 : ℝ) 1
    · exact (standardGaussianProfile_pos hx).le
    · simp only [standardGaussianProfile,ite_eq_right hx,le_refl]
  rw [Real.sqrt_mul hc.le,Real.sqrt_sq hp] at h
  exact (le_div_iff₀ (Real.sqrt_pos.mpr hc)).mpr (by simpa only [mul_comm] using h)
/-- The sharp Gaussian gradient bound for the same supplied kernel and smooth [0,1] data. -/
theorem kernelEvolution_gradient_le_gaussianProfile
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hbound : ∀ y, φ y ∈ Icc (0 : ℝ) 1)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (x : M) :
    Real.sqrt ((g t).inner x
      (gradientFun (g t) (kernelEvolution g K s φ t) x)
      (gradientFun (g t) (kernelEvolution g K s φ t) x)) ≤
      standardGaussianProfile (kernelEvolution g K s φ t x) / Real.sqrt (2*(t-s)) := by
  have hs : s ∈ Ico a b := ⟨has,hst.trans_le htb⟩
  exact heat_gradient_le_gaussianProfile hg has hst htb (kernelEvolution g K s φ)
    ((hK.smoothInitial s hs φ hφ).mono
      (fun p hp => ⟨⟨hp.1.1,hp.1.2.trans htb⟩,hp.2⟩))
    (fun r hr y => hK.kernelEvolution_mem_Icc_of_bounds has hr.1 (hr.2.trans htb)
      hφ.continuous hbound y)
    (fun r hr y => (hK.solvesContinuousData s hs φ hφ.continuous).equation r
      ⟨hr.1,hr.2.trans_le htb⟩ y) hSR x
end RicciFlow.Analysis.Heat.Evolving


