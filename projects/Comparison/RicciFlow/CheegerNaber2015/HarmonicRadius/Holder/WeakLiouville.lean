/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.Holder.Liouville
import DifferentialGeometry.Analysis.Elliptic.Euclidean.Harmonic.Decay
import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Classical

/-! # Entire weakly harmonic Euclidean first-jet blowup limits -/

noncomputable section
open Set Filter Metric MeasureTheory InnerProductSpace
open scoped Topology ContDiff NNReal
namespace DifferentialGeometry.HarmonicRadius
open Analysis.Sobolev.Euclidean
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

def IsWeaklyHarmonicOnModel (u : E → ℝ) : Prop :=
  ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, inner ℝ (DeGiorgi.smoothGradField u x) (DeGiorgi.smoothGradField φ x)) = 0

theorem IsWeaklyHarmonicOnModel.smooth {u : E → ℝ} (H : IsWeaklyHarmonicOnModel u)
    (hu : ContDiff ℝ 1 u) : ContDiff ℝ ∞ u ∧ ∀ x, Laplacian.laplacian u x = 0 := by
  have hlocal (x : E) : ContDiffAt ℝ ∞ u x ∧ Laplacian.laplacian u x = 0 := by
    let V := ball x 1
    let U := ball x 2
    have hV : IsOpen V := isOpen_ball
    have hU : IsOpen U := isOpen_ball
    obtain ⟨w, hw⟩ := exists_memW1pWitness_of_contDiffOn_closedBall isOpen_univ hu.contDiffOn
      (subset_univ (closedBall x 2)) 2
    have hw' : w.weakGrad = DeGiorgi.smoothGradField u := by
      ext z j
      exact hw z j
    have hwk (φ : E → ℝ) (hφ : DeGiorgi.IsSmoothTestOn U φ) :
        (∫ z in U, inner ℝ (w.weakGrad z) (DeGiorgi.smoothGradField φ z)) = 0 := by
      rw [hw', ← H φ hφ.1 hφ.2.1]
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      have hh : fderiv ℝ φ z = 0 := fderiv_of_notMem_tsupport ℝ (fun h => hz (hφ.2.2 h))
      have hg : DeGiorgi.smoothGradField φ z = 0 := by
        ext j
        simp [DeGiorgi.smoothGradField, hh]
      simp [hg]
    have hb : closure V = closedBall x 1 := closure_ball x (by norm_num : (1 : ℝ) ≠ 0)
    have hVU : closure V ⊆ U := hb ▸ closedBall_subset_ball (by norm_num)
    obtain ⟨v, hv, huv⟩ := exists_contDiffOn_ae_eq_of_integral_inner_weakGrad_smoothGrad_eq_zero
      hU hV (hb ▸ isCompact_closedBall ..) hVU w hwk
    have heq : EqOn u v V := Measure.eqOn_of_ae_eq (μ := volume) huv hu.continuous.continuousOn
      hv.continuousOn (by simpa only [hV.interior_eq] using (subset_closure : V ⊆ closure V))
    have huc := hv.congr heq
    have hhar := harmonicOnNhd_of_contDiffOn_ae_eq_weakly_harmonic hV
      (subset_closure.trans hVU) w (huc.of_le (by simp)) (EventuallyEq.rfl) hwk
    have hx : x ∈ V := mem_ball_self (by norm_num : (0 : ℝ) < 1)
    exact ⟨huc.contDiffAt (hV.mem_nhds hx), (hhar x hx).2.self_of_nhds⟩
  exact ⟨contDiff_iff_contDiffAt.mpr fun x => (hlocal x).1, fun x => (hlocal x).2⟩

theorem IsWeaklyHarmonicOnModel.fderiv_eq {u : E → ℝ} (H : IsWeaklyHarmonicOnModel u)
    (hu : ContDiff ℝ 1 u) {C α : ℝ≥0} (hα : α < 1) (hH : HolderWith C α (fderiv ℝ u))
    (x y : E) : fderiv ℝ u x = fderiv ℝ u y := by
  obtain ⟨hs, hΔ⟩ := H.smooth hu
  exact fderiv_eq_of_harmonic_holder (hs.of_le (by simp)) hΔ hα hH x y

end DifferentialGeometry.HarmonicRadius
