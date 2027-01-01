/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Analysis.Parabolic.Moser.Core.Power

/-!
# Positive powers of local smooth heat subsolutions

The chain rule and nonnegative gradient term preserve the subsolution inequality
for powers at least one, with the exact transformed source. Smoothness and the
PDE are required only on the specified open time domain; there is no compactness
assumption on the manifold.
-/

noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Analysis.Parabolic
open Geometry.Operator Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem contMDiffOn_rpow_of_pos
    {u : ℝ → M → ℝ} {J : Set ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (J ×ˢ univ))
    (hpos : ∀ t ∈ J, ∀ x, 0 < u t x) (q : ℝ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2 ^ q) (J ×ˢ univ) := by
  intro p hp
  exact (Real.contDiffAt_rpow_const_of_ne (p := q) (hpos p.1 hp.1 p.2).ne')
    |>.comp_contMDiffWithinAt (x := p) (hu p hp)


theorem rpow_heat_subsolution_on (g : SmoothRiemannianMetric I M)
    {u S : ℝ → M → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (J ×ˢ univ))
    (hpos : ∀ t ∈ J, ∀ x, 0 < u t x) {q : ℝ} (hq : 1 ≤ q)
    {t : ℝ} (ht : t ∈ J) (x : M)
    (hheat : deriv (fun s => u s x) t ≤ laplacian (LeviCivita g) g (u t) x + S t x) :
    deriv (fun s => u s x ^ q) t ≤
      laplacian (LeviCivita g) g (fun y => u t y ^ q) x + q * u t x ^ (q - 1) * S t x := by
  have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) := by
    rw [← contMDiffOn_univ]
    exact hu.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ _ => ⟨ht, trivial⟩)
  have hat := hu.contMDiffAt (x := (t, x)) ((hJ.prod isOpen_univ).mem_nhds ⟨ht, trivial⟩)
  have htime : DifferentiableAt ℝ (fun s => u s x) t :=
    ((hat.comp (x := t) (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt
      (by simp)).differentiableAt
  have hder : deriv (fun s => u s x ^ q) t = q * u t x ^ (q - 1) * deriv (fun s => u s x) t := by
    rw [(htime.hasDerivAt.rpow_const (Or.inl (hpos t ht x).ne')).deriv]
    ring
  have hlap := laplacian_rpow (LeviCivita g) g q
    (hs.mdifferentiable (by simp)) (hpos t ht)
    ((gradientFun_contMDiffAt g (hs.contMDiffAt (x := x))).mdifferentiableAt (by simp))
  have hcoeff : 0 ≤ q * u t x ^ (q - 1) :=
    mul_nonneg (zero_le_one.trans hq) (Real.rpow_nonneg (hpos t ht x).le _)
  have hgrad : 0 ≤ (q * (q - 1) * u t x ^ (q - 2)) *
      g.inner x (gradientFun g (u t) x) (gradientFun g (u t) x) :=
    mul_nonneg (mul_nonneg (mul_nonneg (zero_le_one.trans hq) (sub_nonneg.mpr hq))
      (Real.rpow_nonneg (hpos t ht x).le _)) (metric_inner_self_nonneg g x _)
  rw [hder, hlap]
  have H := mul_le_mul_of_nonneg_left hheat hcoeff
  nlinarith only [H, hgrad]
end DifferentialGeometry.Analysis.Parabolic
