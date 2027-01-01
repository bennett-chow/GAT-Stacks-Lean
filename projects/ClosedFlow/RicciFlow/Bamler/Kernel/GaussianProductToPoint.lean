/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Kernel.CenterKernelWitness
import RicciFlow.MeasureTheory.Information.GaussianTail
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# From a kernel product bound to a bound about an actual center

The actual kernel witness in a center ball converts a supplied product
Gaussian bound into a single kernel bound. The original physical time gap,
metric, kernel and entropy reference are retained. The positive part of
the distance difference is taken before squaring.

This is a conditional implication used in the proof of Bamler I's
`Lem_Gaussian_estimate`; it does not produce the product bound.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Variance
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.HeatKernelBootstrap

/-- The loss in converting a product Gaussian bound to a single kernel
bound about a center. Its arguments are dimension, scalar-time product
and positive Gaussian width loss. -/
def gaussianProductToPointCoefficient (n : ℕ) (u ε : ℝ) : ℝ :=
  (4 * Real.pi) ^ ((n : ℝ) / 2) *
    Real.exp ((n : ℝ) / 2 + Real.sqrt (2 * ((n : ℝ) - 2 * u)) + 2 * Hn n / ε)

/-- The conversion coefficient is strictly positive. -/
theorem gaussianProductToPointCoefficient_pos (n : ℕ) (u ε : ℝ) :
    0 < gaussianProductToPointCoefficient n u ε :=
  mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

/-- A better signed scalar-time lower bound decreases the conversion
coefficient. The width-loss term is constant in that argument. -/
theorem antitone_gaussianProductToPointCoefficient (n : ℕ) (ε : ℝ) :
    Antitone (fun u => gaussianProductToPointCoefficient n u ε) := by
  intro u v huv
  unfold gaussianProductToPointCoefficient
  apply mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
  apply Real.exp_le_exp.mpr
  have hs := Real.sqrt_le_sqrt
    (show 2 * ((n : ℝ) - 2 * v) ≤ 2 * ((n : ℝ) - 2 * u) by linarith only [huv])
  linarith only [hs]

/-- The conversion coefficient is jointly continuous in its scalar-time
argument and positive Gaussian width loss. -/
theorem continuousAt_gaussianProductToPointCoefficient
    (n : ℕ) {u ε : ℝ} (hε : 0 < ε) :
    ContinuousAt (fun p : ℝ × ℝ => gaussianProductToPointCoefficient n p.1 p.2) (u, ε) := by
  unfold gaussianProductToPointCoefficient
  have hv : ContinuousAt (fun p : ℝ × ℝ =>
      (n : ℝ) / 2 + Real.sqrt (2 * ((n : ℝ) - 2 * p.1))) (u, ε) := by
    fun_prop
  have he : ContinuousAt (fun p : ℝ × ℝ => (2 * Hn n) / p.2) (u, ε) :=
    continuousAt_const.div continuousAt_snd hε.ne'
  exact continuousAt_const.mul (Real.continuous_exp.continuousAt.comp (hv.add he))

end RicciFlow.Bamler.HeatKernelBootstrap

namespace RicciFlow.Bamler.Entropy

open RicciFlow.Bamler.HeatKernelBootstrap

private theorem product_point_prefactor (n : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) :
    (4 * Real.pi * Δ) ^ (-((n : ℝ) / 2)) *
        (4 * Real.pi) ^ ((n : ℝ) / 2) * Δ ^ (-((n : ℝ) / 2)) =
      Δ ^ (-(n : ℝ)) := by
  have hpi : 0 < 4 * Real.pi := by positivity
  rw [Real.mul_rpow hpi.le hΔ.le]
  calc
    _ = ((4 * Real.pi) ^ (-((n : ℝ) / 2)) *
        (4 * Real.pi) ^ ((n : ℝ) / 2)) *
        (Δ ^ (-((n : ℝ) / 2)) * Δ ^ (-((n : ℝ) / 2))) := by ring
    _ = (4 * Real.pi) ^ (-((n : ℝ) / 2) + (n : ℝ) / 2) *
        Δ ^ (-((n : ℝ) / 2) + -((n : ℝ) / 2)) := by
      rw [Real.rpow_add hpi, Real.rpow_add hΔ]
    _ = _ := by
      rw [neg_add_cancel, Real.rpow_zero, one_mul]
      congr 1
      ring

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [PreconnectedSpace M]

/-- A supplied product Gaussian estimate for the actual kernel implies a
single kernel estimate about every actual `Hn`-center, with an explicit
positive loss in Gaussian width. No witness or lower kernel bound is
supplied by the caller. -/
theorem kernel_le_center_gaussian_of_product_bound
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s t width ε C : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hflow : Ioo a t ⊆ D.regular) (hcarrier : Icc a t ⊆ D.carrier)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (S.family.metric s) y)
    (hwidth : 0 < width) (hε : 0 < ε) (hC : 0 ≤ C) {x : M}
    (hprod : ∀ w₁ w₂ : M, K x t w₁ s * K x t w₂ s ≤
      C * (t - s) ^ (-(Module.finrank ℝ E : ℝ)) *
        Real.exp (-2 * pointedNashEntropy S.family.metric K s t x) *
        Real.exp (-(riemannianEDistOf (S.family.metric s) w₁ w₂).toReal ^ 2 /
          (width * (t - s))))
    {z : M} (hz : IsHnCenter S.family.metric K x t s z) (w : M) :
    K x t w s ≤ C * gaussianProductToPointCoefficient
        (Module.finrank ℝ E) (Rmin * (t - s)) ε *
      (t - s) ^ (-((Module.finrank ℝ E : ℝ) / 2)) *
      Real.exp (-pointedNashEntropy S.family.metric K s t x) *
      Real.exp (-(riemannianEDistOf (S.family.metric s) z w).toReal ^ 2 /
        ((width + ε) * (t - s))) := by
  let n := Module.finrank ℝ E
  let Δ := t - s
  let N := pointedNashEntropy S.family.metric K s t x
  let V := Real.sqrt (2 * ((n : ℝ) - 2 * (Rmin * Δ)))
  let ρ := Real.sqrt (2 * (Hn n * Δ))
  let d := (riemannianEDistOf (S.family.metric s) z w).toReal
  let m := (4 * Real.pi * Δ) ^ (-((n : ℝ) / 2)) *
    Real.exp (-N - (n : ℝ) / 2 - V)
  have hΔ : 0 < Δ := sub_pos.mpr hst
  have hm : 0 < m := mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)
  obtain ⟨y, hy, hyK⟩ := hz.exists_kernel_ge S hS hK hg has hst htb
    hflow hcarrier hn (by norm_num : (1 : ℝ) < 2) Rmin hR
  have heV : ((n : ℝ) - 2 * Δ * Rmin) * 2 / (2 - 1) =
      2 * ((n : ℝ) - 2 * (Rmin * Δ)) := by ring
  have hneg : -(n : ℝ) / 2 = -((n : ℝ) / 2) := by ring
  have hym : m ≤ K x t y s := by
    simpa only [m, V, N, Δ, n, heV, hneg] using hyK
  have hyρ : (riemannianEDistOf (S.family.metric s) z y).toReal < ρ :=
    ENNReal.toReal_lt_of_lt_ofReal hy
  have htri := riemannianEDistOf_toReal_triangle (S.family.metric s) z y w
    (riemannianEDistOf_ne_top _ _ _) (riemannianEDistOf_ne_top _ _ _)
  have hdist : max (d - ρ) 0 ≤
      (riemannianEDistOf (S.family.metric s) y w).toReal :=
    max_le (by dsimp only [d] at *; linarith only [htri, hyρ]) ENNReal.toReal_nonneg
  have hsq := (sq_le_sq₀ (le_max_right (d - ρ) 0) ENNReal.toReal_nonneg).mpr hdist
  have hshift := ProbabilityTheory.gaussian_shift_exp_le (r := d) (d := ρ)
    (c := width * Δ / 4) (ε := 4 * ε / width) ENNReal.toReal_nonneg
    (Real.sqrt_nonneg _) (by positivity) (by positivity)
  have hc : 4 * (width * Δ / 4) = width * Δ := by ring
  have he : (4 * ε / width) * (width * Δ / 4) = ε * Δ := by
    field_simp [hwidth.ne']
  have hw : (4 + 4 * ε / width) * (width * Δ / 4) = (width + ε) * Δ := by
    field_simp [hwidth.ne']
  have hρsq : ρ ^ 2 = 2 * (Hn n * Δ) :=
    Real.sq_sqrt (mul_nonneg (by norm_num) (mul_nonneg (Hn_pos n).le hΔ.le))
  have hratio : (2 * (Hn n * Δ)) / (ε * Δ) = 2 * Hn n / ε := by
    field_simp [hε.ne', hΔ.ne']
  rw [hc, he, hw, hρsq, hratio] at hshift
  have hexp : Real.exp (-(riemannianEDistOf (S.family.metric s) y w).toReal ^ 2 /
      (width * Δ)) ≤ Real.exp (2 * Hn n / ε) *
        Real.exp (-d ^ 2 / ((width + ε) * Δ)) :=
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hsq)
      (mul_pos hwidth hΔ).le)).trans hshift
  have hbase : 0 ≤ C * Δ ^ (-(n : ℝ)) * Real.exp (-2 * N) := by positivity
  have hbound := (hprod y w).trans (mul_le_mul_of_nonneg_left hexp hbase)
  let T := C * gaussianProductToPointCoefficient n (Rmin * Δ) ε *
    Δ ^ (-((n : ℝ) / 2)) * Real.exp (-N) *
    Real.exp (-d ^ 2 / ((width + ε) * Δ))
  have hcancel :
      m * T = C * Δ ^ (-(n : ℝ)) * Real.exp (-2 * N) *
        (Real.exp (2 * Hn n / ε) * Real.exp (-d ^ 2 / ((width + ε) * Δ))) := by
    calc
      _ = ((4 * Real.pi * Δ) ^ (-((n : ℝ) / 2)) *
          (4 * Real.pi) ^ ((n : ℝ) / 2) * Δ ^ (-((n : ℝ) / 2))) * C *
          (Real.exp (-N - (n : ℝ) / 2 - V) *
            Real.exp ((n : ℝ) / 2 + V + 2 * Hn n / ε) * Real.exp (-N)) *
          Real.exp (-d ^ 2 / ((width + ε) * Δ)) := by
        dsimp only [m, T, gaussianProductToPointCoefficient, V]
        ring
      _ = Δ ^ (-(n : ℝ)) * C * Real.exp (-2 * N + 2 * Hn n / ε) *
          Real.exp (-d ^ 2 / ((width + ε) * Δ)) := by
        rw [product_point_prefactor n hΔ, ← Real.exp_add, ← Real.exp_add]
        rw [show (-N - (n : ℝ) / 2 - V) +
          ((n : ℝ) / 2 + V + 2 * Hn n / ε) + -N =
            -2 * N + 2 * Hn n / ε by ring]
      _ = _ := by rw [Real.exp_add]; ring
  have hfinal : m * K x t w s ≤ m * T :=
    (mul_le_mul_of_nonneg_right hym (hK.positive s t has hst htb x w).le).trans
      (hbound.trans_eq hcancel.symm)
  exact le_of_mul_le_mul_left hfinal hm

end RicciFlow.Bamler.Entropy
