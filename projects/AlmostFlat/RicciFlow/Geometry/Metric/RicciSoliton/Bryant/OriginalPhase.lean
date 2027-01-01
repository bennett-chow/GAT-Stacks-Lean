/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.OriginalVariables
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.PhaseSystem

/-! # Actual original profiles in Bryant phase coordinates

The independent variable remains squared radial distance. The multiplier in the
compact equation is the derivative of the future regular phase time; this file
does not assume or construct that time inverse.
-/
noncomputable section
open Set Filter
open scoped ContDiff Topology
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
namespace BryantProfile

/-- The actual first-system variable `y = 2w' - wf'`. -/
def phaseY (A B : ℝ → ℝ) (s : ℝ) : ℝ :=
  2 * radialProfileSlope A s - radialSolitonMomentum A B s

/-- The actual compact coordinates, with their genuine filled values at the tip. -/
def compactPhase (A B : ℝ → ℝ) (s : ℝ) : ℝ × ℝ :=
  (radialProfileSlope A s / phaseY A B s, 1 / phaseY A B s)

/-- The first-system denominator has its actual tip value. -/
theorem phaseY_zero {A B : ℝ → ℝ} (h0 : A 0 = 1) : phaseY A B 0 = 2 := by
  simp [phaseY, radialProfileSlope, radialSolitonMomentum, h0]

/-- Compact phase coordinates at the actual smooth tip. -/
theorem compactPhase_zero {A B : ℝ → ℝ} (h0 : A 0 = 1) :
    compactPhase A B 0 = (1 / 2, 1 / 2) := by
  simp [compactPhase, phaseY_zero h0, radialProfileSlope, h0]

/-- Local smoothness of original profiles gives local smoothness of `y`. -/
theorem contDiffOn_phaseY {A B : ℝ → ℝ} {d : ℝ}
    (hA : ContDiffOn ℝ ∞ A (Ioo (-d) d)) (hB : ContDiffOn ℝ ∞ B (Ioo (-d) d)) :
    ContDiffOn ℝ ∞ (phaseY A B) (Ioo (-d) d) := by
  have hC : ContDiffOn ℝ ∞ (radialProfileSlope A) (Ioo (-d) d) :=
    hA.add ((contDiffOn_const.mul contDiffOn_id).mul
      (hA.deriv_of_isOpen isOpen_Ioo (by simp)))
  have hz : ContDiffOn ℝ ∞ (radialSolitonMomentum A B) (Ioo (-d) d) :=
    ((contDiffOn_const.mul contDiffOn_id).mul hA).mul
      (hB.deriv_of_isOpen isOpen_Ioo (by simp))
  exact (contDiffOn_const.mul hC).sub hz

/-- Original local equations force the genuine first-system tip derivatives. -/
theorem phase_origin_derivatives {A B : ℝ → ℝ} {d k : ℝ} (hd : 0 < d)
    (hA : ContDiffOn ℝ ∞ A (Ioo (-d) d)) (hB : ContDiffOn ℝ ∞ B (Ioo (-d) d))
    (h0 : A 0 = 1) (hk : deriv A 0 = k)
    (heq : ∀ s ∈ Ioo (0 : ℝ) d, radialSteadyRadialResidual A B s = 0) :
    HasDerivAt (radialProfileSlope A) (3 * k) 0 ∧
      HasDerivAt (phaseY A B) (-6 * k) 0 := by
  have hn : Ioo (-d) d ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hd
  have hA2 : ContDiffAt ℝ 2 A 0 := (hA.contDiffAt hn).of_le (by simp)
  have hB2 : ContDiffAt ℝ 2 B 0 := (hB.contDiffAt hn).of_le (by simp)
  have hx : HasDerivAt (radialProfileSlope A) (3 * k) 0 := by
    simpa [hk] using hasDerivAt_radialProfileSlope_zero hA2
  have hb := origin_compatibility_of_local_profiles hd hA hB h0 heq
  have hz : HasDerivAt (radialSolitonMomentum A B) (12 * k) 0 := by
    convert hasDerivAt_radialSolitonMomentum
      (hA2.differentiableAt (by norm_num)) hB2 using 1
    simp [h0, hb, hk]
    ring
  refine ⟨hx, ?_⟩
  have hy := (hx.const_mul 2).sub hz
  change HasDerivAt (phaseY A B) _ 0 at hy
  convert hy using 1
  ring

/-- True quotient differentiation gives both compact-coordinate tip derivatives. -/
theorem compactPhase_origin_derivatives {A B : ℝ → ℝ} {d k : ℝ} (hd : 0 < d)
    (hA : ContDiffOn ℝ ∞ A (Ioo (-d) d)) (hB : ContDiffOn ℝ ∞ B (Ioo (-d) d))
    (h0 : A 0 = 1) (hk : deriv A 0 = k)
    (heq : ∀ s ∈ Ioo (0 : ℝ) d, radialSteadyRadialResidual A B s = 0) :
    HasDerivAt (fun s => (compactPhase A B s).1) (3 * k) 0 ∧
      HasDerivAt (fun s => (compactPhase A B s).2) (3 * k / 2) 0 := by
  obtain ⟨hx, hy⟩ := phase_origin_derivatives hd hA hB h0 hk heq
  have hx0 : radialProfileSlope A 0 = 1 := by simp [radialProfileSlope, h0]
  have hy0 := phaseY_zero (B := B) h0
  have hn : phaseY A B 0 ≠ 0 := by rw [hy0]; norm_num
  constructor
  · change HasDerivAt (fun s => radialProfileSlope A s / phaseY A B s) _ 0
    convert hx.div hy hn using 1
    rw [hx0, hy0]
    ring
  · change HasDerivAt (fun s => 1 / phaseY A B s) _ 0
    convert (hasDerivAt_const 0 (1 : ℝ)).div hy hn using 1
    rw [hy0]
    ring

/-- The original residual equations imply the actual first-system derivatives
in squared radial distance, with their nonzero clock denominator. -/
theorem hasDerivAt_phase_of_residuals {A B : ℝ → ℝ} {s : ℝ}
    (hA : ContDiffAt ℝ 2 A s) (hB : ContDiffAt ℝ 2 B s)
    (hs : s ≠ 0) (ha : A s ≠ 0)
    (heq : radialSteadyRadialResidual A B s = 0 ∧
      radialSteadyTangentialResidual A B s = 0) :
    HasDerivAt (radialProfileSlope A)
      ((radialProfileSlope A s ^ 2 - radialProfileSlope A s * phaseY A B s + 1) /
        (2 * s * A s)) s ∧
      HasDerivAt (phaseY A B)
        (radialProfileSlope A s * (phaseY A B s - 2 * radialProfileSlope A s) /
          (2 * s * A s)) s := by
  obtain ⟨_, hc, hz⟩ := (radialSteadyResiduals_eq_zero_iff_fuchsian hA hB hs ha).mp heq
  have hc' := (eq_div_iff ha).mp hc
  have hz' := (eq_div_iff ha).mp hz
  have hn : 2 * s * A s ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hs) ha
  have hxd := (hasDerivAt_radialProfileSlope hA).differentiableAt.hasDerivAt
  have hzd := (hasDerivAt_radialSolitonMomentum
    (hA.differentiableAt (by norm_num)) hB).differentiableAt.hasDerivAt
  constructor
  · convert hxd using 1
    symm
    apply (eq_div_iff hn).mpr
    dsimp [phaseY]
    linear_combination hc'
  · have hd := (hxd.const_mul 2).sub hzd
    change HasDerivAt (phaseY A B) _ s at hd
    convert hd using 1
    symm
    apply (eq_div_iff hn).mpr
    dsimp [phaseY]
    linear_combination 2 * hc' - hz'

/-- The genuine compact equation has the exact squared-radius clock factor.
No regular phase-time curve or inverse is assumed. -/
theorem hasDerivAt_compactPhase {A B : ℝ → ℝ} {s : ℝ}
    (hA : ContDiffAt ℝ 2 A s) (hB : ContDiffAt ℝ 2 B s)
    (hs : s ≠ 0) (ha : A s ≠ 0) (hy : phaseY A B s ≠ 0)
    (heq : radialSteadyRadialResidual A B s = 0 ∧
      radialSteadyTangentialResidual A B s = 0) :
    HasDerivAt (compactPhase A B)
      ((phaseY A B s / (2 * s * A s)) • BryantPhase.field (compactPhase A B s)) s := by
  obtain ⟨hx, hy'⟩ := hasDerivAt_phase_of_residuals hA hB hs ha heq
  have h := (hx.div hy' hy).prodMk ((hasDerivAt_const s (1 : ℝ)).div hy' hy)
  change HasDerivAt (compactPhase A B) _ s at h
  convert h using 1
  ext <;> dsimp [compactPhase, BryantPhase.field] <;> field_simp [hs, ha, hy] <;> ring

end BryantProfile
