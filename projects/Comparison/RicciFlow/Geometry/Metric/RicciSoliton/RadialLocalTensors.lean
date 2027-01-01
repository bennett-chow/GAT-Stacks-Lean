/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.PositiveLocalExtension
import RicciFlow.Geometry.Metric.RadialLocalMetric
import RicciFlow.Geometry.Metric.RadialProfileGerms
import RicciFlow.Geometry.Metric.RicciSoliton.RadialLocalModel

/-! # Actual local radial tensor realization

Original profiles need be smooth only near zero. All returned tensors use those
original profiles and belong to the same actual metric and potential witnesses.
-/

noncomputable section
open Set Filter
open scoped Manifold ContDiff InnerProductSpace Topology
namespace DifferentialGeometry.Geometry
open Riemannian Curvature Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Genuinely local smooth profiles produce an actual metric and potential
on a smaller open ball, tied to their original Gram and value formulas. The
actual origin scalar and, in dimension three, the full steady equivalence are
outputs, together with actual all-point Ricci and Hessian in the same original
profiles. No global regularity of the original profiles is required. -/
theorem exists_local_radial_metric_potential_tensors
    (A B : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hA : ContDiffOn ℝ ∞ A (Ioo (-ε) ε))
    (hB : ContDiffOn ℝ ∞ B (Ioo (-ε) ε)) (h0 : A 0 = 1) :
    ∃ (R : ℝ) (hR : 0 < R), R ^ 2 < ε ∧ (∀ s : ℝ, 0 ≤ s → s < R ^ 2 → 0 < A s) ∧
      let U : TopologicalSpace.Opens E := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
      ∃ (g : SmoothRiemannianMetric 𝓘(ℝ, E) U) (f : C^∞⟮𝓘(ℝ, E), U; ℝ⟯),
        (∀ (x : U) (v w : E),
          g.inner x v w = radialOriginBilinearField A (x : E) v w) ∧
        (∀ x : U, f x = B (‖(x : E)‖ ^ 2)) ∧
        metricScalarAt g ⟨0, Metric.mem_ball_self hR⟩ =
          -6 * (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) * deriv A 0 ∧
        (Module.finrank ℝ E = 3 →
          (gradientRicciSoliton g f 0 ↔
            ∀ s : ℝ, 0 < s → s < R ^ 2 → radialSteadyRadialResidual A B s = 0 ∧
              radialSteadyTangentialResidual A B s = 0)) ∧
        (∀ (x : U) (v w : E),
          let s := ‖(x : E)‖ ^ 2
          let d := (Module.finrank ℝ E : ℝ)
          ricciTensor g x v w =
            (radialOriginRadialRmCoeff A s +
              (d - 2) * radialOriginTangentialRmCoeff A s / A s ^ 2) * ⟪v, w⟫_ℝ +
            ((d - 2) * radialOriginMixedRmCoeff A s +
              radialOriginQuotient A s * radialOriginRadialRmCoeff A s) / A s ^ 2 *
                ⟪(x : E), v⟫_ℝ * ⟪(x : E), w⟫_ℝ) ∧
        (∀ (x : U) (v w : E),
          let s := ‖(x : E)‖ ^ 2
          hessFun g f x v w =
            2 * A s * radialProfileSlope A s * deriv B s * ⟪v, w⟫_ℝ +
              (4 * deriv (deriv B) s + 2 * deriv B s * radialOriginConnectionCoeff A s) *
                ⟪(x : E), v⟫_ℝ * ⟪(x : E), w⟫_ℝ) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨r, hr, hrε, A₁, B₁, hA₁, hB₁, hpos, heA, heB⟩ :=
    exists_pos_contDiff_extensions hε hA hB (by rw [h0]; norm_num)
  have hA₁0 : A₁ 0 = 1 := (heA ⟨by linarith, hr⟩).trans h0
  have hne : ∀ s : ℝ, 0 ≤ s → A₁ s ≠ 0 := fun s _ => ne_of_gt (hpos s)
  let R : ℝ := Real.sqrt (r / 2)
  have hR : 0 < R := Real.sqrt_pos.mpr (half_pos hr)
  have hRsq : R ^ 2 = r / 2 := Real.sq_sqrt (half_pos hr).le
  have hRr : R ^ 2 < r := by rw [hRsq]; linarith
  let U : TopologicalSpace.Opens E := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  let g := (radialOriginMetric (E := E) A₁ hA₁ hA₁0 hne).restrictOpen U
  let f : C^∞⟮𝓘(ℝ, E), U; ℝ⟯ :=
    (radialOriginPotential B₁ hB₁).comp
      ⟨Subtype.val, contMDiff_subtype_val (I := 𝓘(ℝ, E)) (U := U)⟩
  have hxrad (x : U) : ‖(x : E)‖ ^ 2 ∈ Ioo (-r) r := by
    have hx : ‖(x : E)‖ < R := by
      have hp := x.property
      change dist (x : E) 0 < R at hp
      simpa only [dist_zero_right] using hp
    have hs := (sq_lt_sq₀ (norm_nonneg (x : E)) hR.le).mpr hx
    exact ⟨by nlinarith [sq_nonneg ‖(x : E)‖], hs.trans hRr⟩
  have heAgerm {s : ℝ} (hs : s ∈ Ioo (-r) r) : A₁ =ᶠ[𝓝 s] A := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
    exact heA ht
  have heBgerm {s : ℝ} (hs : s ∈ Ioo (-r) r) : B₁ =ᶠ[𝓝 s] B := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
    exact heB ht
  refine ⟨R, hR, hRr.trans hrε, ?_, g, f, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs hsR
    rw [← heA ⟨by linarith, hsR.trans hRr⟩]
    exact hpos s
  · intro x v w
    have heq := radialOriginBilinearField_congr hA₁0 h0 (x : E) (heA (hxrad x))
    change (SmoothRiemannianMetric.restrictOpen _ U).inner x v w = _
    erw [SmoothRiemannianMetric.restrictOpen_inner, radialOriginMetric_inner, heq]
  · intro x
    exact heB (hxrad x)
  · change metricScalarAt ((radialOriginMetric A₁ hA₁ hA₁0 hne).restrictOpen U) _ = _
    rw [CheegerGromovCompactness.metricScalarAt_restrictOpen,
      radialOriginMetric_scalar_zero]
    rw [(heAgerm ⟨by linarith, hr⟩).deriv_eq]
  · intro hdim
    change gradientRicciSoliton ((radialOriginMetric A₁ hA₁ hA₁0 hne).restrictOpen U)
      ((radialOriginPotential B₁ hB₁).comp
        ⟨Subtype.val, contMDiff_subtype_val (I := 𝓘(ℝ, E)) (U := U)⟩) 0 ↔ _
    have hi := radialOriginMetric_restrictOpen_gradientRicciSoliton_zero_iff
      A₁ B₁ hA₁ hB₁ hA₁0 hne hdim R hR
    dsimp only at hi
    refine hi.trans ?_
    refine forall_congr' fun s => imp_congr_right fun hs => imp_congr_right fun hsR => ?_
    have hsI : s ∈ Ioo (-r) r := ⟨by linarith, hsR.trans hRr⟩
    obtain ⟨he1, he2⟩ := radialSteadyResiduals_congr_of_eventuallyEq
      (heAgerm hsI) (heBgerm hsI)
    rw [he1, he2]
  · intro x v w
    change E at v w
    dsimp only
    change ricciTensor ((radialOriginMetric A₁ hA₁ hA₁0 hne).restrictOpen U) x v w = _
    erw [ricciTensor_restrictOpen, mfderiv_subtype_val_apply, mfderiv_subtype_val_apply,
      radialOriginMetric_ricci]
    have hzero := heAgerm (s := 0) ⟨by linarith, hr⟩
    have hpoint := heAgerm (hxrad x)
    rw [hpoint.eq_of_nhds,
      (radialOriginRadialRmCoeff_germ_congr hpoint).eq_of_nhds,
      (radialOriginTangentialRmCoeff_germ_congr hzero hpoint).eq_of_nhds,
      (radialOriginMixedRmCoeff_germ_congr hzero hpoint).eq_of_nhds,
      (radialOriginQuotient_germ_congr hzero hpoint).eq_of_nhds]
  · intro x v w
    change E at v w
    dsimp only
    change hessFun ((radialOriginMetric A₁ hA₁ hA₁0 hne).restrictOpen U)
      (fun y : U => B₁ (‖(y : E)‖ ^ 2)) x v w = _
    have hfb : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun y : E => B₁ (‖y‖ ^ 2)) :=
      (radialOriginPotential B₁ hB₁).contMDiff
    erw [hessFun_restrictOpen_of_contMDiff _ U _ hfb,
      mfderiv_subtype_val_apply, mfderiv_subtype_val_apply,
      radialOriginMetric_hessFun A₁ B₁ hA₁ hB₁ hA₁0 hne]
    have hzero := heAgerm (s := 0) ⟨by linarith, hr⟩
    have hpoint := heAgerm (hxrad x)
    have hbpoint := heBgerm (hxrad x)
    rw [hpoint.eq_of_nhds, hbpoint.deriv_eq, hbpoint.deriv.deriv_eq,
      (radialProfileSlope_germ_congr hpoint).eq_of_nhds,
      (radialOriginConnectionCoeff_germ_congr hzero hpoint).eq_of_nhds]

end DifferentialGeometry.Geometry
