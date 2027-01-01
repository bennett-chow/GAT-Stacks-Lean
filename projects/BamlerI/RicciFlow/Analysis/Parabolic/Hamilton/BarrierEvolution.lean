/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Hamilton.TimeCoefficients
import RicciFlow.Analysis.Parabolic.Hamilton.EntropyEvolution

/-! # The Hamilton barrier cancels information and potential production -/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Parabolic

/-- The potential-corrected Hamilton barrier on a slab starting at `a`. -/
def hamiltonBarrier {M : Type*} (C G Q T a : ℝ) (e s u : ℝ → M → ℝ) : ℝ → M → ℝ :=
  fun t x => hamiltonTimeWeight C (t - a) * e t x - s t x -
    (1 + (Q + G * T) * (t - a)) * u t x

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Local differential cancellation for an information density, entropy density,
and solution of the same heat equation with potential. The actual information
and entropy identities provide these three inputs. -/
theorem hamilton_barrier_evolution_le
    (g : SmoothRiemannianMetric I M) (e s u : ℝ → M → ℝ)
    {C G Q T a t : ℝ} (hC : 0 ≤ C) (hG : 0 ≤ G)
    (ht : t - a ∈ Icc 0 T) (x : M) (q : ℝ) (hq : -Q ≤ q)
    (he : ContMDiff I 𝓘(ℝ, ℝ) 2 (e t))
    (hs : ContMDiff I 𝓘(ℝ, ℝ) 2 (s t))
    (hu : ContMDiff I 𝓘(ℝ, ℝ) 2 (u t))
    (het : DifferentiableAt ℝ (fun r => e r x) t)
    (hst : DifferentiableAt ℝ (fun r => s r x) t)
    (hut : DifferentiableAt ℝ (fun r => u r x) t)
    (hen : 0 ≤ e t x) (hun : 0 ≤ u t x)
    (hLe : deriv (fun r => e r x) t - laplacian (LeviCivita g) g (e t) x +
      q * e t x ≤ C * e t x + G * u t x)
    (hLs : deriv (fun r => s r x) t - laplacian (LeviCivita g) g (s t) x +
      q * s t x = e t x + q * u t x)
    (hLu : deriv (fun r => u r x) t - laplacian (LeviCivita g) g (u t) x +
      q * u t x = 0) :
    deriv (fun r => hamiltonBarrier C G Q T a e s u r x) t -
      laplacian (LeviCivita g) g (hamiltonBarrier C G Q T a e s u t) x +
      q * hamiltonBarrier C G Q T a e s u t x ≤ 0 := by
  let β := hamiltonTimeWeight C (t - a)
  let α := 1 + (Q + G * T) * (t - a)
  have hβ := (hasDerivAt_hamiltonTimeWeight C (t - a)).comp t
    ((hasDerivAt_id t).sub_const a)
  have hα := (((hasDerivAt_id t).sub_const a).const_mul (Q + G * T)).const_add 1
  have hd := ((hβ.mul het.hasDerivAt).sub hst.hasDerivAt).sub (hα.mul hut.hasDerivAt)
  simp only [Function.comp_def, id_eq, mul_one] at hd
  change HasDerivAt (fun r => hamiltonBarrier C G Q T a e s u r x) _ t at hd
  have hgrad (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) :
      MDiffAt (T% fun y => gradientFun g f y) x :=
    (gradientFun_contMDiffAt_one g hf.contMDiffAt).mdifferentiableAt one_ne_zero
  have hβe : ContMDiff I 𝓘(ℝ, ℝ) 2 (fun y => β * e t y) := contMDiff_const.mul he
  have hαu : ContMDiff I 𝓘(ℝ, ℝ) 2 (fun y => α * u t y) := contMDiff_const.mul hu
  have hl : laplacian (LeviCivita g) g (hamiltonBarrier C G Q T a e s u t) x =
      β * laplacian (LeviCivita g) g (e t) x -
      laplacian (LeviCivita g) g (s t) x - α * laplacian (LeviCivita g) g (u t) x := by
    change laplacian (LeviCivita g) g (fun y => (β * e t y - s t y) - α * u t y) x = _
    rw [laplacian_sub (LeviCivita g) g
      ((hβe.sub hs).mdifferentiable (by norm_num))
      (hαu.mdifferentiable (by norm_num))
      (hgrad _ (hβe.sub hs)) (hgrad _ hαu)]
    rw [laplacian_sub (LeviCivita g) g
      (hβe.mdifferentiable (by norm_num))
      (hs.mdifferentiable (by norm_num)) (hgrad _ hβe) (hgrad _ hs)]
    have hle := laplacian_smul_at (LeviCivita g) g β
      (Eventually.of_forall (he.mdifferentiable (by norm_num))) (hgrad _ he)
    have hlu := laplacian_smul_at (LeviCivita g) g α
      (Eventually.of_forall (hu.mdifferentiable (by norm_num))) (hgrad _ hu)
    change laplacian (LeviCivita g) g (fun y => β * e t y) x =
      β * laplacian (LeviCivita g) g (e t) x at hle
    change laplacian (LeviCivita g) g (fun y => α * u t y) x =
      α * laplacian (LeviCivita g) g (u t) x at hlu
    rw [hle, hlu]
  have hb := hamiltonTimeWeight_bounds hC ht.1 ht.2
  have hprod := mul_le_mul_of_nonneg_left hLe hb.1
  have hcoeff := mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hb.2.2) hen
  rw [(hasDerivAt_hamiltonTimeWeight C (t - a)).deriv] at hcoeff
  have hrem : (β * G - q - (Q + G * T)) * u t x ≤ 0 := by
    apply mul_nonpos_of_nonpos_of_nonneg _ hun
    dsimp only [β]
    nlinarith [mul_le_mul_of_nonneg_right hb.2.1 hG]
  rw [hd.deriv, hl]
  have hLu' := congrArg (fun z => α * z) hLu
  dsimp only [hamiltonBarrier, β, α] at *
  nlinarith only [hprod, hcoeff, hrem, hLs, hLu']

end RicciFlow.Analysis.Parabolic
