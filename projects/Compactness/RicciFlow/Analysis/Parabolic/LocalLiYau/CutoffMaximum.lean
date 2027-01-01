/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalLiYau.Inequality
import RicciFlow.Analysis.Parabolic.LocalLiYau.MaximumAlgebra
import RicciFlow.Analysis.Elliptic.LocalMaximum
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds

/-! # The actual local parabolic cutoff maximum estimate -/
noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Parabolic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

/-- The actual parameter-two Li--Yau estimate at a parabolic cutoff maximum.
The cutoff need only be smooth near this point; this permits smooth lower
supports of a distance cutoff in the compact maximum consumer. -/
theorem liYau_cutoff_max_bound
    {D : RealTimeInterval} (g : SmoothRiemannianMetric I M)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (D.regular ×ˢ univ))
    (hslice : ∀ t : ℝ, t ∈ D.carrier → ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t))
    (hpos : ∀ t : ℝ, t ∈ D.carrier → ∀ x : M, 0 < u t x)
    (hpde : ∀ t : ℝ, t ∈ D.regular → ∀ x : M,
      HasDerivAt (fun s => u s x) (laplacian (LeviCivita g) g (u t) x) t)
    {t : ℝ} (ht : t ∈ D.regular) (ht0 : 0 < t) (x : M) {η : M → ℝ}
    (hηsmooth : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ η x)
    {κ A B : ℝ} (hκ : 0 ≤ κ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hRic : ∀ v : TangentSpace I x, -κ * g.inner x v v ≤ ricciTensor g x v v)
    (hηpos : 0 < η x) (hηone : η x ≤ 1)
    (hQpos : 0 ≤ liYauQuantityWithParameter g 2 (fun τ y => Real.log (u τ y)) t x)
    (hgrad : g.inner x (gradientFun g η x) (gradientFun g η x) ≤ A * η x)
    (hlap : -B ≤ laplacian (LeviCivita g) g η x)
    (hmax : IsLocalMax (fun y => η y *
      liYauQuantityWithParameter g 2 (fun τ z => Real.log (u τ z)) t y) x)
    (htmax : 0 ≤ deriv (fun s => s * η x *
      liYauQuantityWithParameter g 2 (fun τ z => Real.log (u τ z)) s x) t) :
    η x * liYauQuantityWithParameter g 2 (fun τ z => Real.log (u τ z)) t x ≤
      2 * (Module.finrank ℝ E : ℝ) *
        (1 / t + B + (2 + 2 * (Module.finrank ℝ E : ℝ)) * A + 2 * κ) := by
  let f : ℝ → M → ℝ := fun τ y => Real.log (u τ y)
  let Q := liYauQuantityWithParameter g 2 f
  have hQOn := liYauQuantityWithParameter_contMDiffOn g 2 u hu hslice hpos
  have hQ : ContMDiff I 𝓘(ℝ, ℝ) ∞ (Q t) := by
    intro y
    exact (hQOn.contMDiffAt ((D.regular_isOpen.prod isOpen_univ).mem_nhds
      ⟨ht, mem_univ y⟩)).comp (x := y) (contMDiffAt_const.prodMk contMDiffAt_id)
  have hQt : DifferentiableAt ℝ (fun s => Q s x) t := by
    have hat : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s => Q s x) t :=
      (hQOn.contMDiffAt ((D.regular_isOpen.prod isOpen_univ).mem_nhds
        ⟨ht, mem_univ x⟩)).comp (x := t) (contMDiffAt_id.prodMk contMDiffAt_const)
    exact hat.mdifferentiableAt (by simp) |>.differentiableAt
  have hηm := hηsmooth.mdifferentiableAt (by simp)
  have hQm := hQ.mdifferentiableAt (x := x) (by simp)
  have hzero := gradientFun_eq_zero_of_isLocalMax g hmax
    ((hηsmooth.mul hQ.contMDiffAt).mdifferentiableAt (by simp))
  rw [gradientFun_mul g hηm hQm] at hzero
  have hpair (v : TangentSpace I x) :
      η x * g.inner x v (gradientFun g (Q t) x) +
        Q t x * g.inner x v (gradientFun g η x) = 0 := by
    have hh := congrArg (g.inner x v) hzero
    simpa only [map_add, map_smul, smul_eq_mul, map_zero] using hh
  have hηnear : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) η y := by
    have hn := (contMDiffAt_iff_contMDiffAt_nhds (by decide)).mp
      (hηsmooth.of_le (by simp) : ContMDiffAt I 𝓘(ℝ, ℝ) 1 η x)
    exact hn.mono (fun _ hy => hy.mdifferentiableAt (by simp))
  have hprod := laplacian_mul_at (LeviCivita g) g hηnear
    (Filter.Eventually.of_forall (hQ.mdifferentiable (by simp)))
    ((gradientFun_contMDiffAt g hηsmooth).mdifferentiableAt (by simp))
    ((gradientFun_contMDiffAt g hQ.contMDiffAt).mdifferentiableAt (by simp))
  have hL := RicciFlow.Analysis.Elliptic.laplacian_nonpos_of_max_at g
    (hηsmooth.mul hQ.contMDiffAt) hmax
  change laplacian (LeviCivita g) g (fun y => η y * Q t y) x ≤ 0 at hL
  rw [hprod] at hL
  have hder : deriv (fun s => s * η x * Q s x) t =
      η x * Q t x + t * η x * deriv (fun s => Q s x) t := by
    have hh := (((hasDerivAt_id t).mul_const (η x)).mul hQt.hasDerivAt).deriv
    change deriv (fun s => s * η x * Q s x) t =
      (1 * η x) * Q t x + (t * η x) * deriv (fun s => Q s x) t at hh
    simpa only [one_mul] using hh
  change 0 ≤ deriv (fun s => s * η x * Q s x) t at htmax
  rw [hder] at htmax
  have hpar : 0 ≤ η x * Q t x / t +
      η x * (deriv (fun s => Q s x) t - laplacian (LeviCivita g) g (Q t) x) -
      Q t x * laplacian (LeviCivita g) g η x -
      2 * g.inner x (gradientFun g η x) (gradientFun g (Q t) x) := by
    have hh := sub_nonneg.mpr (hL.trans (div_nonneg htmax ht0.le))
    convert hh using 1
    field_simp
    ring
  have hevol := liYauQuantity_two_evolution_inequality g u hu hslice hpos hpde ht x hRic
  have hn : (0 : ℝ) < Module.finrank ℝ E := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E))
  exact liYau_cutoff_bound_of_differential_data hn ht0 hκ hA hB hηpos hηone hQpos
    (normGradSqFun_nonneg g (f t) x) hevol
    (hpair (gradientFun g (f t) x)) (hpair (gradientFun g η x)) hpar hlap hgrad
    (g.metric_inner_cauchy_schwarz_sq x (gradientFun g (f t) x) (gradientFun g η x))

end RicciFlow.Analysis.Parabolic
