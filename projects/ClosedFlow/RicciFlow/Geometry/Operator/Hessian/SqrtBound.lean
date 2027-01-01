/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.NonnegativeSqrt
import RicciFlow.Geometry.Geodesic.FiniteDistance
import DifferentialGeometry.Geometry.Comparison.Hessian.AlongGeodesic

/-!
# Local square-root control from the actual Hessian

The scalar estimate runs along a constructed minimizing geodesic.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open Bundle Manifold Set
open scoped Manifold ContDiff ENNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

lemma sqrt_sub_le_of_local_hessian_bound (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {N L : ℝ}
    (hN : 0 ≤ N) (hL : 8 * N < L)
    (hval : ∀ p, f p ∈ Icc 0 N) (x y : M)
    (hclose : riemannianEDistOf g x y ≤ ENNReal.ofReal (1 / 2 : ℝ))
    (hhess : ∀ p, riemannianEDistOf g x p < ENNReal.ofReal (2 : ℝ) →
      ∀ v : TangentSpace I p, hessFun g f p v v ≤ L * g.inner p v v) :
    |Real.sqrt (f y) - Real.sqrt (f x)| ≤
      Real.sqrt (L / 2) * (riemannianEDistOf g x y).toReal := by
  have hLpos : 0 < L := by linarith
  by_cases hxy : x = y
  · subst y; simp only [sub_self, abs_zero, riemannianEDistOf_self, ENNReal.toReal_zero,
    mul_zero, le_refl]
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hclose
  obtain ⟨γ, hγ, hgeo, hzero, hend, hspeed, hdist⟩ :=
    exists_unit_geodesic_of_finite_edist g x y hxy hfin
  let r := (riemannianEDistOf g x y).toReal
  change γ r = y at hend
  have hr : 0 ≤ r := ENNReal.toReal_nonneg
  have hrle : r ≤ 1 / 2 := by
    have hh := (ENNReal.toReal_le_toReal hfin ENNReal.ofReal_ne_top).mpr hclose
    simpa using hh
  have hfc : ContDiff ℝ 2 (f ∘ γ) := ((hf.comp hγ).contDiff).of_le (by simp)
  have hderiv (s : ℝ) (hs : s ∈ Icc 0 r) :
      (deriv (f ∘ γ) s) ^ 2 ≤ 2 * L * (f ∘ γ) s := by
    apply DifferentialGeometry.Analysis.deriv_sq_le_of_nonneg_of_deriv2_le hfc
      hLpos (by norm_num : (0 : ℝ) < 1 / 2) (hval (γ s)).2 (by nlinarith)
    · intro t _; exact (hval (γ t)).1
    · intro t ht
      have hball : riemannianEDistOf g x (γ t) < ENNReal.ofReal (2 : ℝ) := by
        apply (hdist t).trans_lt
        apply ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg _) |>.mpr
        rw [abs_lt]
        constructor <;> linarith [ht.1, ht.2, hs.1, hs.2]
      have hb := hhess (γ t) hball (mfderiv 𝓘(ℝ, ℝ) I γ t 1)
      rw [hspeed, mul_one] at hb
      have heq := deriv2_comp_geo g hf hγ hgeo t
      simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply] using heq.le.trans hb
  have hb := DifferentialGeometry.Analysis.abs_sqrt_sub_le_of_deriv_sq_le hr hLpos.le
    (hfc.differentiable (by norm_num)) (fun t _ => (hval (γ t)).1) hderiv
  simpa only [Function.comp_apply, hzero, hend, sub_zero] using hb
end DifferentialGeometry.Geometry.Riemannian
