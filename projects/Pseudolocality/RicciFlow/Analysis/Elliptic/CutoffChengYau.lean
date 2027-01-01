/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Elliptic.PositiveHarmonicLog
import RicciFlow.Analysis.Elliptic.LocalMaximum
import RicciFlow.Analysis.Elliptic.CutoffMaximumAlgebra
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds

/-! # Actual cutoff maximum estimate for logarithmic harmonic gradients -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Elliptic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- The local cutoff maximum argument for the actual logarithmic equation.
The gradient and Laplacian bounds are needed only at the maximum point. -/
theorem logarithmic_gradient_cutoff_max_bound (g : SmoothRiemannianMetric I M)
    {f η : M → ℝ} {U : Set M} {x : M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    (hη : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ η x)
    (hpde : ∀ y ∈ U, laplacian (LeviCivita g) g f y =
      -g.inner y (gradientFun g f y) (gradientFun g f y))
    (hx : x ∈ U) {κ A B : ℝ} (hκ : 0 ≤ κ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hRic : ∀ v : TangentSpace I x, -κ * g.inner x v v ≤ ricciTensor g x v v)
    (hηpos : 0 < η x) (hηone : η x ≤ 1)
    (hgrad : g.inner x (gradientFun g η x) (gradientFun g η x) ≤ A * η x)
    (hlap : -B ≤ laplacian (LeviCivita g) g η x)
    (hmax : IsLocalMax
      (fun y => η y * g.inner y (gradientFun g f y) (gradientFun g f y)) x) :
    η x * g.inner x (gradientFun g f x) (gradientFun g f x) ≤
      (Module.finrank ℝ E : ℝ) * (2 * κ + B + ((Module.finrank ℝ E : ℝ) + 2) * A) := by
  let W := fun y => g.inner y (gradientFun g f y) (gradientFun g f y)
  have hW : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ W U := gradient_energy_contMDiffOn g hU hf
  have hWmd := (hW.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hηmd := hη.mdifferentiableAt (by simp)
  have hF := hη.mul (hW.contMDiffAt (hU.mem_nhds hx))
  have hzero : gradientFun g (fun y => η y * W y) x = 0 :=
    gradientFun_eq_zero_of_isLocalMax g hmax
      (hF.mdifferentiableAt (by simp))
  rw [gradientFun_mul g hηmd hWmd] at hzero
  have hpair (v : TangentSpace I x) :
      η x * g.inner x v (gradientFun g W x) +
        W x * g.inner x v (gradientFun g η x) = 0 := by
    have hh := congrArg (g.inner x v) hzero
    simpa only [map_add, map_smul, smul_eq_mul, map_zero] using hh
  have hηnear : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) η y := by
    have hn := (contMDiffAt_iff_contMDiffAt_nhds (by decide)).mp
      (hη.of_le (by simp) : ContMDiffAt I 𝓘(ℝ, ℝ) 1 η x)
    exact hn.mono (fun _ hy => hy.mdifferentiableAt (by simp))
  have hWnear : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) W y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (hW.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have hprod := laplacian_mul_at (LeviCivita g) g hηnear hWnear
    ((gradientFun_contMDiffAt g hη).mdifferentiableAt (by simp)) (gradientFun_mdiffOn g hU hW hx)
  have hLF := laplacian_nonpos_of_max_at g hF hmax
  change laplacian (LeviCivita g) g (fun y => η y * W y) x ≤ 0 at hLF
  rw [hprod] at hLF
  have hbochner := local_logarithmic_bochner_inequality g hU hf hpde hx hRic
  have hn : (0 : ℝ) < Module.finrank ℝ E := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E))
  have hWnonneg : 0 ≤ W x := by
    by_cases hz : gradientFun g f x = 0
    · dsimp only [W]
      rw [hz]
      simp only [map_zero]
      exact le_rfl
    · exact (g.pos x _ hz).le
  exact cutoff_log_gradient_bound_of_differential_data hn hκ hA hB hηpos hηone hWnonneg
    hbochner (hpair (gradientFun g f x)) (hpair (gradientFun g η x)) hLF hlap hgrad
    (g.metric_inner_cauchy_schwarz_sq x (gradientFun g f x) (gradientFun g η x))

/-- The actual positive harmonic consumer of the cutoff maximum estimate.
Its nonlinear logarithmic equation is proved internally. -/
theorem positive_harmonic_cutoff_max_bound (g : SmoothRiemannianMetric I M)
    {u η : M → ℝ} {U : Set M} {x : M} (hU : IsOpen U)
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u U)
    (hη : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ η x) (hpos : ∀ y ∈ U, 0 < u y)
    (hharm : ∀ y ∈ U, laplacian (LeviCivita g) g u y = 0)
    (hx : x ∈ U) {κ A B : ℝ} (hκ : 0 ≤ κ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hRic : ∀ v : TangentSpace I x, -κ * g.inner x v v ≤ ricciTensor g x v v)
    (hηpos : 0 < η x) (hηone : η x ≤ 1)
    (hgrad : g.inner x (gradientFun g η x) (gradientFun g η x) ≤ A * η x)
    (hlap : -B ≤ laplacian (LeviCivita g) g η x)
    (hmax : IsLocalMax (fun y => η y *
      g.inner y (gradientFun g (fun z => Real.log (u z)) y)
        (gradientFun g (fun z => Real.log (u z)) y)) x) :
    η x * g.inner x (gradientFun g (fun z => Real.log (u z)) x)
      (gradientFun g (fun z => Real.log (u z)) x) ≤
      (Module.finrank ℝ E : ℝ) * (2 * κ + B + ((Module.finrank ℝ E : ℝ) + 2) * A) := by
  exact logarithmic_gradient_cutoff_max_bound g hU (hu.log (fun y hy => (hpos y hy).ne'))
    hη (fun y hy => positive_harmonic_log_equation g hU hu hpos hharm hy)
    hx hκ hA hB hRic hηpos hηone hgrad hlap hmax

end RicciFlow.Analysis.Elliptic
