/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Comparison.BonnetMyers.LengthBound

/-!
# Ricci curvature along one minimizing segment

We use the sine-field second variation in Hamilton, *Three-manifolds with
positive Ricci curvature*, Theorem 15.1. The ambient comparison library's
`bonnet_myers_length_le_of_ricci_bound` takes a lower Ricci bound on the whole
manifold. The parallel-frame and minimization interface, and the verification of
nonnegativity of the sine fields, follow its original proof (© 2026 the
DifferentialGeometry contributors, Apache 2.0, revision
10ddf1ae376ca4679fbeca5631e37de9f1a32342). Here the bound is imposed on
the tangent to the geodesic segment.
-/

namespace RicciFlow.Geometry.Comparison

open MeasureTheory Set Real

private theorem integral_half_turn (f : ℝ → ℝ) {L : ℝ} (hL : 0 < L)
    (hf : ∫ s in (0 : ℝ)..π, f s = π / 2) :
    ∫ t in (0 : ℝ)..L, f (π * t / L) = L / 2 := by
  have harg : ∀ t : ℝ, π * t / L = (π / L) * t := fun _ => by ring
  simp_rw [harg]
  rw [intervalIntegral.integral_comp_mul_left f (div_pos pi_pos hL).ne',
    mul_zero, div_mul_cancel₀ _ hL.ne', hf, smul_eq_mul]
  field_simp

/-- An index integral testing only the Ricci curvature sampled along the segment. -/
private theorem sine_index_upper {L m K : ℝ} (hL : 0 < L) (q : ℝ → ℝ)
    (hq : IntervalIntegrable q volume 0 L)
    (hbound : ∀ t ∈ Icc (0 : ℝ) L, m * K ≤ q t) :
    (∫ t in (0 : ℝ)..L,
      m * (π / L)^2 * cos (π * t / L)^2 - sin (π * t / L)^2 * q t) ≤
      m * (L / 2) * ((π / L)^2 - K) := by
  have hc : Continuous (fun t : ℝ => cos (π * t / L)^2) := by fun_prop
  have hs : Continuous (fun t : ℝ => sin (π * t / L)^2) := by fun_prop
  have hcos := hc.intervalIntegrable (μ := volume) 0 L
  have hsin := hs.intervalIntegrable (μ := volume) 0 L
  have left := (hcos.const_mul (m * (π / L)^2)).sub (hq.continuousOn_mul hs.continuousOn)
  have right := (hcos.const_mul (m * (π / L)^2)).sub (hsin.const_mul (m * K))
  have hcosInt : ∫ t in (0 : ℝ)..L, cos (π * t / L)^2 = L / 2 :=
    integral_half_turn (fun t => cos t ^ 2) hL (by simp [integral_cos_sq])
  have hsinInt : ∫ t in (0 : ℝ)..L, sin (π * t / L)^2 = L / 2 :=
    integral_half_turn (fun t => sin t ^ 2) hL (by simp [integral_sin_sq])
  calc
    _ ≤ ∫ t in (0 : ℝ)..L,
        m * (π / L)^2 * cos (π * t / L)^2 - (m * K) * sin (π * t / L)^2 := by
      apply intervalIntegral.integral_mono_on hL.le left right
      intro t ht
      exact sub_le_sub_left (by
        rw [mul_comm (m * K)]
        exact mul_le_mul_of_nonneg_left (hbound t ht) (sq_nonneg _)) _
    _ = _ := by
      rw [intervalIntegral.integral_sub (hcos.const_mul _) (hsin.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hcosInt, hsinInt]
      ring


open Manifold Bundle
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A unit-speed minimizing segment with Ricci curvature at least `(n - 1)K`
in its tangent direction has length at most `π / √K`. The frame and
integrability hypotheses are those of the sine-field second variation. -/
theorem bonnetMyers_length_le_of_ricci_along
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M) {L : ℝ} (hL : 0 < L)
    (hgeo : IsGeodesicOn (I := I) g γ (Set.Icc 0 L)) {K : ℝ}
    (hK : 0 < K)
    (hdim : 2 ≤ Module.finrank ℝ E)
    (uPrime : ℝ → E)
    (huPrimeEq : ∀ t ∈ Set.Icc (0 : ℝ) L,
      (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ) : E) = uPrime t)
    (hUnit : ∀ t ∈ Set.Icc (0 : ℝ) L, g.inner (γ t) (uPrime t) (uPrime t) = 1)
    (hRicAlong : ∀ t ∈ Set.Icc (0 : ℝ) L,
      ((Module.finrank ℝ E : ℝ) - 1) * K ≤
        ricciTensor (I := I) g (γ t) (uPrime t) (uPrime t))
    (e : Fin (Module.finrank ℝ E - 1) → SectionAlongCurve I M γ)
    (heDiff : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) L,
      DifferentiableAt ℝ (chartRepAt (I := I) γ (e i).toFun t) t)
    (hParallel : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) L,
      covDerivAlong (I := I) g γ (e i).toFun t = 0)
    (hON : ∀ t ∈ Set.Icc (0 : ℝ) L, ∀ i j,
      g.inner (γ t) ((e i).toFun t) ((e j).toFun t) = if i = j then 1 else 0)
    (hPerp : ∀ t ∈ Set.Icc (0 : ℝ) L, ∀ i,
      g.inner (γ t) ((e i).toFun t) (uPrime t) = 0)
    (hIntegrandSum : ∀ i : Fin (Module.finrank ℝ E - 1),
      IntervalIntegrable
        (fun t : ℝ => indexFormIntegrand (I := I) g γ
          ((SectionAlongCurve.smulFun
            (fun s => Real.sin (Real.pi * s / L)) (e i)).toFun)
          ((SectionAlongCurve.smulFun
            (fun s => Real.sin (Real.pi * s / L)) (e i)).toFun) t)
        MeasureTheory.volume 0 L)
    (hRicIntegrable : IntervalIntegrable
      (fun t : ℝ => ricciTensor (I := I) g (γ t) (uPrime t) (uPrime t))
      MeasureTheory.volume 0 L)
    (hmin : ∀ η : ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ) I 1 η (Set.Icc 0 L) →
      η 0 = γ 0 → η L = γ L →
      arcLength (I := I) g γ 0 L ≤ arcLength (I := I) g η 0 L)
    (hVbundle : ∀ i : Fin (Module.finrank ℝ E - 1),
      ContMDiff 𝓘(ℝ, ℝ) I.tangent (8 : ℕ)
        (fun t : ℝ => (TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) (γ t)
          ((SectionAlongCurve.smulFun
            (fun s => Real.sin (Real.pi * s / L)) (e i)).toFun t)))) :
    L ≤ Real.pi / Real.sqrt K := by
  classical
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hupper := sine_index_upper hL _ hRicIntegrable hRicAlong
  rw [← sum_index_form_frame_evaluation (I := I) g γ hL uPrime huPrimeEq
    hUnit e heDiff hParallel hON hPerp hIntegrandSum] at hupper
  have h_each_nonneg : ∀ i : Fin (Module.finrank ℝ E - 1),
      0 ≤ indexForm (I := I) g γ 0 L
        ((SectionAlongCurve.smulFun
          (fun t => Real.sin (Real.pi * t / L)) (e i)).toFun)
        ((SectionAlongCurve.smulFun
          (fun t => Real.sin (Real.pi * t / L)) (e i)).toFun) := by
    intro i
    have hUnit_mfd : ∀ t ∈ Set.Icc (0 : ℝ) L,
        g.inner (γ t)
            (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ))
            (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ)) = 1 := by
      intro t ht
      rw [huPrimeEq t ht]
      exact hUnit t ht
    have hVperp : ∀ t ∈ Set.Icc (0 : ℝ) L,
        g.inner (γ t)
            ((SectionAlongCurve.smulFun
              (fun s => Real.sin (Real.pi * s / L)) (e i)).toFun t)
            (mfderiv (𝓘(ℝ, ℝ)) I γ t (1 : ℝ)) = 0 := by
      intro t ht
      rw [huPrimeEq t ht, SectionAlongCurve.smulFun_toFun]
      rw [show (g.inner (γ t)) (Real.sin (Real.pi * t / L) • (e i).toFun t)
            = Real.sin (Real.pi * t / L) • (g.inner (γ t)) ((e i).toFun t) from
          map_smul (g.inner (γ t)) _ _]
      with_unfolding_all
        change Real.sin (Real.pi * t / L) *
          g.inner (γ t) ((e i).toFun t) (uPrime t) = 0
        rw [hPerp t ht i, mul_zero]
    refine indexForm_nonneg_of_minimising_geodesic
      (I := I) g γ L
      (fun t => (SectionAlongCurve.smulFun
        (fun t => Real.sin (Real.pi * t / L)) (e i)).toFun t)
      hL.le (hVbundle i) hgeo hmin hUnit_mfd hVperp ?_ ?_
    · simp [SectionAlongCurve.smulFun_toFun, Real.sin_zero]
    · have hL_ne : L ≠ 0 := ne_of_gt hL
      have h_arg : Real.pi * L / L = Real.pi := by field_simp
      simp [SectionAlongCurve.smulFun_toFun, h_arg, Real.sin_pi]
  have h_sum_nonneg :
      (0 : ℝ) ≤ ∑ i : Fin (Module.finrank ℝ E - 1),
          indexForm (I := I) g γ 0 L
            ((SectionAlongCurve.smulFun
              (fun t => Real.sin (Real.pi * t / L)) (e i)).toFun)
            ((SectionAlongCurve.smulFun
              (fun t => Real.sin (Real.pi * t / L)) (e i)).toFun) :=
    Finset.sum_nonneg (fun i _ => h_each_nonneg i)
  have hm : 0 < (Module.finrank ℝ E : ℝ) - 1 := by
    have hn : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hdim
    linarith
  have hproduct := h_sum_nonneg.trans hupper
  have hfreq : 0 ≤ (π / L)^2 - K :=
    nonneg_of_mul_nonneg_right hproduct (mul_pos hm (by linarith : 0 < L / 2))
  have hsqrt : √K ≤ π / L := by
    nlinarith [Real.sq_sqrt hK.le, Real.sqrt_nonneg K, div_pos pi_pos hL]
  exact (le_div_iff₀ (Real.sqrt_pos.mpr hK)).2 (by
    simpa [mul_comm] using (le_div_iff₀ hL).1 hsqrt)

end RicciFlow.Geometry.Comparison
