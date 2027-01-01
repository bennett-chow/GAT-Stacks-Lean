/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.External.DeGiorgi.Poincare
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Anchoring the Euclidean Poincare inequality on a smaller spatial set

The bound on the coordinate is used only on the anchor set. The derivative
term is the actual spatial derivative on the original unit ball. In particular
no global coordinate moment is an input.
-/
noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal Topology
namespace RicciFlow.VolumeDichotomy

private theorem anchored_norm_algebra {U F a C D M : ℝ≥0∞}
    (hU : U ≤ F + a * D) (ha : a * C ≤ F + M * C) :
    U * C ≤ (F + M * C) * (C + D) := by
  calc
    U * C ≤ (F + a * D) * C := mul_le_mul hU le_rfl (by positivity) (by positivity)
    _ = F * C + (a * C) * D := by ring
    _ ≤ F * C + (F + M * C) * D := by gcongr
    _ = F * (C + D) + M * C * D := by ring
    _ ≤ F * (C + D) + M * C * (C + D) := by
      gcongr
      exact (show D = 0 + D from (zero_add D).symm).trans_le
        (add_le_add bot_le le_rfl)
    _ = (F + M * C) * (C + D) := by ring

/-- The pinned smooth Euclidean Poincare theorem, with its unknown mean
controlled by a bounded anchor. The explicit anchor-volume factor permits
division whenever the anchor has positive volume, and is fixed before time.
No compact-flow or conjugate-kernel Poincare assertion is used. -/
theorem anchored_poincare_smooth_unitBall
    {d : ℕ} [NeZero d] {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : MeasurableSet C) (hCD : C ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) 1)
    {M : ℝ} (hM : 0 ≤ M) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hb : ∀ x ∈ C, |u x| ≤ M) :
    let D := ball (0 : EuclideanSpace ℝ (Fin d)) 1
    let c := volume C ^ (1 / (2 : ℝ))
    let b := volume D ^ (1 / (2 : ℝ))
    eLpNorm u 2 (volume.restrict D) * c ≤
      (ENNReal.ofReal (DeGiorgi.CPoincVal d) *
          eLpNorm (fun x => ‖fderiv ℝ u x‖) 2 (volume.restrict D) +
        ENNReal.ofReal M * c) * (c + b) := by
  intro D c b
  let μD := volume.restrict D
  let μC := volume.restrict C
  let m := ⨍ x in D, u x ∂volume
  let f := fun x => u x - m
  let F := eLpNorm f 2 μD
  have hconst (t : ℝ) (A : Set (EuclideanSpace ℝ (Fin d))) :
      eLpNorm (fun _ : EuclideanSpace ℝ (Fin d) => t) 2 (volume.restrict A) =
        ‖t‖ₑ * volume A ^ (1 / (2 : ℝ)) := by
    rw [eLpNorm_const' t (by norm_num) (by norm_num)]
    norm_num
  have he₁ : f + (fun _ => m) = u := by
    funext x
    simp only [Pi.add_apply, f, sub_add_cancel]
  have h₁ : eLpNorm u 2 μD ≤ F + ‖m‖ₑ * b := by
    have hh := eLpNorm_add_le (f := f) (g := fun _ => m) (μ := μD) (p := 2) (by norm_num)
    rw [he₁, hconst] at hh
    exact hh
  have he₂ : -f + u = fun _ => m := by
    funext x
    simp only [Pi.add_apply, Pi.neg_apply, f]
    ring
  have hsub : μC ≤ μD := Measure.restrict_mono hCD le_rfl
  have hnorm : eLpNorm u 2 μC ≤ ENNReal.ofReal M * c := by
    have hh := eLpNorm_mono_ae (g := fun _ => M) (p := (2 : ℝ≥0∞))
      (μ := μC) hu.continuous.aestronglyMeasurable
      (ae_restrict_of_forall_mem hC fun x hx => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hM]
        exact hb x hx)
    rw [hconst, Real.enorm_eq_ofReal hM] at hh
    exact hh
  have h₂ : ‖m‖ₑ * c ≤ F + ENNReal.ofReal M * c := by
    have hh := eLpNorm_add_le (f := -f) (g := u) (μ := μC) (p := 2) (by norm_num)
    rw [he₂, hconst, eLpNorm_neg] at hh
    exact hh.trans (add_le_add (eLpNorm_mono_measure f hsub) hnorm)
  have hP : F ≤ ENNReal.ofReal (DeGiorgi.CPoincVal d) *
      eLpNorm (fun x => ‖fderiv ℝ u x‖) 2 μD := by
    simpa only [F, f, m, μD, D, ENNReal.ofReal_ofNat] using
      DeGiorgi.poincare_smooth_unitBall (p := 2) (by norm_num) hu
  exact (anchored_norm_algebra h₁ h₂).trans (by gcongr)

end RicciFlow.VolumeDichotomy
