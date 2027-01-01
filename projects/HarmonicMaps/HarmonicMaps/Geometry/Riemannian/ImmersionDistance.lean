/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.MetricChartDifferential
import DifferentialGeometry.Geometry.Metric.ChartLipschitz.DistanceComparison
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Local physical chord comparison along an immersion

Source: Chow--Jiang--Naber, working revision V200, Chapter2,
p:spherical:embedded_c1_image, and Chapter6,
c:reifenberg:intrinsic_old_spherical_image.
The exact maps, original metric and arbitrary queried subsets are retained.
-/

noncomputable section

open Bundle Filter Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal NNReal

private theorem exists_open_norm_sub_le_mul_of_strict_derivative_bound
    {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : P → E} {g : P → F} {a : P}
    {A : P →L[ℝ] E} {B : P →L[ℝ] F}
    (hf : HasStrictFDerivAt f A a) (hg : HasStrictFDerivAt g B a)
    (hA : Function.Injective A) {L K : ℝ≥0} (hLK : L < K)
    (hB : ∀ v, ‖B v‖ ≤ (L : ℝ) * ‖A v‖) :
    ∃ U : Set P, IsOpen U ∧ a ∈ U ∧
      ∀ x ∈ U, ∀ y ∈ U, ‖g x - g y‖ ≤ (K : ℝ) * ‖f x - f y‖ := by
  obtain ⟨C, hC, hAC⟩ :=
    A.toLinearMap.injective_iff_antilipschitz.mp hA
  have hCr : 0 < (C : ℝ) := hC
  have hgap : 0 < (K : ℝ) - L := sub_pos.mpr hLK
  have hK : 0 ≤ (K : ℝ) := K.coe_nonneg
  let ε : ℝ := ((K : ℝ) - L) / (2 * ((K : ℝ) + 1) * C)
  have hε : 0 < ε := div_pos hgap (by positivity)
  let εn : ℝ≥0 := ⟨ε, hε.le⟩
  have hεn : 0 < εn := hε
  have hbalance : ε * (C : ℝ) * ((K : ℝ) + 1) = ((K : ℝ) - L) / 2 := by
    dsimp only [ε]
    field_simp [hCr.ne', (show (K : ℝ) + 1 ≠ 0 by positivity)]
  have hcoeff : (L : ℝ) + ε * C ≤ (K : ℝ) * (1 - ε * C) := by
    nlinarith
  obtain ⟨Uf, hUf, hfU⟩ := hf.approximates_deriv_on_nhds (Or.inr hεn)
  obtain ⟨Ug, hUg, hgU⟩ := hg.approximates_deriv_on_nhds (Or.inr hεn)
  obtain ⟨U, hUsub, hUopen, haU⟩ := mem_nhds_iff.mp (inter_mem hUf hUg)
  refine ⟨U, hUopen, haU, ?_⟩
  intro x hx y hy
  have hfxy := hfU x (hUsub hx).1 y (hUsub hy).1
  have hgxy := hgU x (hUsub hx).2 y (hUsub hy).2
  change ‖f x - f y - A (x - y)‖ ≤ ε * ‖x - y‖ at hfxy
  change ‖g x - g y - B (x - y)‖ ≤ ε * ‖x - y‖ at hgxy
  have hnorm := A.bound_of_antilipschitz hAC (x - y)
  have herror : ε * ‖x - y‖ ≤ ε * C * ‖A (x - y)‖ := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hnorm hε.le
  have hlower : (1 - ε * (C : ℝ)) * ‖A (x - y)‖ ≤ ‖f x - f y‖ := by
    have ht := norm_le_norm_add_norm_sub (f x - f y) (A (x - y))
    nlinarith
  have hupper : ‖g x - g y‖ ≤ ((L : ℝ) + ε * C) * ‖A (x - y)‖ := by
    have ht := norm_le_norm_add_norm_sub' (g x - g y) (B (x - y))
    have hb := hB (x - y)
    nlinarith
  calc
    ‖g x - g y‖ ≤ ((L : ℝ) + ε * C) * ‖A (x - y)‖ := hupper
    _ ≤ ((K : ℝ) * (1 - ε * C)) * ‖A (x - y)‖ :=
      mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
    _ = (K : ℝ) * ((1 - ε * C) * ‖A (x - y)‖) := by ring
    _ ≤ (K : ℝ) * ‖f x - f y‖ := mul_le_mul_of_nonneg_left hlower hK

namespace DifferentialGeometry.Geometry.Metric

variable {P E H M : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- If the derivative of a C1 parametrization is injective and the derivative
of a second C1 map is bounded by L times its physical tangent norm, every
K > L bounds their local original-distance chord ratio. For an actual graph,
take f to be its retained physical parametrization and h to be Q composed
with that same parametrization. No graph path metric is introduced. -/
theorem exists_open_riemannianEDistOf_le_of_tangent_bound [RegularSpace M]
    (g : SmoothRiemannianMetric I M) {f h : P → M} {a : P}
    (hf : ContMDiffAt 𝓘(ℝ, P) I 1 f a)
    (hh : ContMDiffAt 𝓘(ℝ, P) I 1 h a)
    (hfi : Function.Injective (mfderiv 𝓘(ℝ, P) I f a))
    {L K : ℝ≥0} (hLK : L < K)
    (hbound : ∀ v : P,
      Real.sqrt (g.inner (h a) (mfderiv 𝓘(ℝ, P) I h a v)
        (mfderiv 𝓘(ℝ, P) I h a v)) ≤
      (L : ℝ) * Real.sqrt (g.inner (f a) (mfderiv 𝓘(ℝ, P) I f a v)
        (mfderiv 𝓘(ℝ, P) I f a v))) :
    ∃ U : Set P, IsOpen U ∧ a ∈ U ∧
      ∀ x ∈ U, ∀ y ∈ U,
        riemannianEDistOf g (h x) (h y) ≤
          (K : ℝ≥0∞) * riemannianEDistOf g (f x) (f y) := by
  obtain ⟨D, hLD, hDK⟩ := exists_between hLK
  have hD : 0 < (D : ℝ) := lt_of_le_of_lt L.coe_nonneg hLD
  let C : ℝ := Real.sqrt ((K : ℝ) / D)
  have hratio : (1 : ℝ) < (K : ℝ) / D := by
    exact (lt_div_iff₀ hD).mpr (by simpa using hDK)
  have hC : 1 < C := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) hratio
  have hC0 : 0 ≤ C := (zero_lt_one.trans hC).le
  have hCeq : C * (D : ℝ) * C = K := by
    have hsq : C ^ 2 = (K : ℝ) / D := Real.sq_sqrt (by positivity)
    have hmul := congrArg (fun z : ℝ => z * (D : ℝ)) hsq
    rw [div_mul_cancel₀ (K : ℝ) hD.ne'] at hmul
    nlinarith
  let F : P → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    fun x => metricChartEuclideanEquiv g (f a) (extChartAt I (f a) (f x))
  let G : P → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    fun x => metricChartEuclideanEquiv g (h a) (extChartAt I (h a) (h x))
  have hFC1 : ContDiffAt ℝ 1 F a := by
    exact ((metricChartEuclideanEquiv g (f a)).contDiff.contMDiff.contMDiffAt.comp a
      (contMDiffAt_extChartAt.comp a hf)).contDiffAt
  have hGC1 : ContDiffAt ℝ 1 G a := by
    exact ((metricChartEuclideanEquiv g (h a)).contDiff.contMDiff.contMDiffAt.comp a
      (contMDiffAt_extChartAt.comp a hh)).contDiffAt
  have hFi : Function.Injective (fderiv ℝ F a) := by
    intro v w hvw
    apply hfi
    apply (metricEuclideanFrame g (f a)).symm.injective
    simpa only [F, fderiv_metricChartEuclideanEquiv_comp_apply g hf] using hvw
  have hFG : ∀ v : P, ‖fderiv ℝ G a v‖ ≤ (L : ℝ) * ‖fderiv ℝ F a v‖ := by
    intro v
    dsimp only [F, G]
    rw [fderiv_metricChartEuclideanEquiv_comp_apply g hh,
      fderiv_metricChartEuclideanEquiv_comp_apply g hf,
      metricEuclideanFrame_symm_norm, metricEuclideanFrame_symm_norm]
    exact hbound v
  obtain ⟨V, hVopen, haV, hV⟩ :=
    exists_open_norm_sub_le_mul_of_strict_derivative_bound
      (hFC1.hasStrictFDerivAt one_ne_zero) (hGC1.hasStrictFDerivAt one_ne_zero)
      hFi hLD hFG
  obtain ⟨Uf, haf, _, hUf⟩ := exists_open_riemannianEDistOf_comparison g (f a) hC
  obtain ⟨Uh, hah, _, hUh⟩ := exists_open_riemannianEDistOf_comparison g (h a) hC
  have hnhds : V ∩ (f ⁻¹' (Uf : Set M) ∩ h ⁻¹' (Uh : Set M)) ∈ 𝓝 a :=
    inter_mem (hVopen.mem_nhds haV)
      (inter_mem (hf.continuousAt.preimage_mem_nhds (Uf.isOpen.mem_nhds haf))
        (hh.continuousAt.preimage_mem_nhds (Uh.isOpen.mem_nhds hah)))
  obtain ⟨U, hUsub, hUopen, haU⟩ := mem_nhds_iff.mp hnhds
  have hCK : ENNReal.ofReal C * (D : ℝ≥0∞) * ENNReal.ofReal C = K := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hC0,
      ← ENNReal.ofReal_mul (mul_nonneg hC0 D.coe_nonneg), hCeq,
      ENNReal.ofReal_coe_nnreal]
  refine ⟨U, hUopen, haU, ?_⟩
  intro x hx y hy
  have hx' := hUsub hx
  have hy' := hUsub hy
  have hcoord : edist (G x) (G y) ≤ (D : ℝ≥0∞) * edist (F x) (F y) := by
    simpa only [edist_dist, dist_eq_norm, ENNReal.ofReal_mul D.coe_nonneg,
      ENNReal.ofReal_coe_nnreal] using
      ENNReal.ofReal_le_ofReal (hV x hx'.1 y hy'.1)
  have hfcomp : edist (F x) (F y) ≤
      ENNReal.ofReal C * riemannianEDistOf g (f x) (f y) := by
    rw [edist_metricChartEuclideanEquiv]
    exact (hUf (f x) hx'.2.1 (f y) hy'.2.1).1
  have hhcomp : riemannianEDistOf g (h x) (h y) ≤
      ENNReal.ofReal C * edist (G x) (G y) := by
    rw [edist_metricChartEuclideanEquiv]
    exact (hUh (h x) hx'.2.2 (h y) hy'.2.2).2
  calc
    riemannianEDistOf g (h x) (h y) ≤ ENNReal.ofReal C * edist (G x) (G y) := hhcomp
    _ ≤ ENNReal.ofReal C * ((D : ℝ≥0∞) * edist (F x) (F y)) :=
      mul_right_mono hcoord
    _ ≤ ENNReal.ofReal C * ((D : ℝ≥0∞) *
        (ENNReal.ofReal C * riemannianEDistOf g (f x) (f y))) :=
      mul_right_mono (mul_right_mono hfcomp)
    _ = (K : ℝ≥0∞) * riemannianEDistOf g (f x) (f y) := by
      rw [← mul_assoc, ← mul_assoc, hCK]

end DifferentialGeometry.Geometry.Metric
end
