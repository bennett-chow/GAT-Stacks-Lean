/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.CommonVolumeChart
import RicciFlow.Analysis.Elliptic.NormalProductChart
import RicciFlow.Analysis.Elliptic.NormalDiskCoordinates
import RicciFlow.Analysis.Elliptic.RegularVolumeData
import Mathlib.Topology.Instances.Matrix

/-! # The two local primitives in a single normal chart

The density of the reference measure is exp ℓ. The new background
is obtained from the old one by adding 2hℓ to its potential. Applying
the same coordinate volume formula to the solved metric cancels ℓ.
-/

open Filter Real
open scoped Topology ContDiff

namespace MeasureTheory

open RegularMassChart

variable {X Y I H W : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup W] [NormedSpace ℂ W] {n : ℕ}

/-- Chart identities before using the equation. The primitive b includes
the full flat background. The primitive 4P also includes the old input.
The coordinates of the mean tests use the background after subtracting
the coefficient c of the vertical form. -/
structure IsNormalProductStep (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
    (D : I → LeviMean Y) (η : X → Y) (f : Y → ℝ) (u : X → ℝ) (μ ν : Measure X)
    (h c : ℝ) (A : X → H ≃L[ℂ] W × ℂ) (y : X)
    (χ : (Fin n → ℂ) → X) (V : (Fin n → ℂ) → Fin n → H)
    (G : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (F P : (Fin n → ℂ) → ℝ) (φ : (Fin n → ℂ) → ℂ) : Prop where
  chart : IsNormalProductChart A y χ V G F φ
  smooth : ContDiff ℝ ∞ P
  disks : HasNormalDiskCoordinates B D (η ∘ χ) f P φ c
  volumes : ∃ (ℓ b : (Fin n → ℂ) → ℝ),
    HasCommonVolumeChart μ ν χ ℓ (fun z => (G z).det.re) ∧
    ∀ᶠ z in 𝓝 0, 4 * P z = b z + f (η (χ z)) ∧
      4 * F z = b z + 2 * h * ℓ z + u (χ z)

namespace IsNormalProductStep

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {D : I → LeviMean Y} {η : X → Y} {f : Y → ℝ} {u : X → ℝ} {μ ν : Measure X}
  {h c : ℝ} {A : X → H ≃L[ℂ] W × ℂ} {y : X}
  {χ : (Fin n → ℂ) → X} {V : (Fin n → ℂ) → Fin n → H}
  {G : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ} {F P : (Fin n → ℂ) → ℝ}
  {φ : (Fin n → ℂ) → ℂ}

/-- The two volume formulas determine the relative logarithm locally.
Both primitive identities use the very same function ℓ. -/
theorem node_volume [BorelSpace X]
    (data : IsNormalProductStep B D η f u μ ν h c A y χ V G F P φ) :
    HasLocalNodeVolume y h (f ∘ η) u μ ν F P (fun z => log (G z).det.re) := by
  obtain ⟨ℓ, b, vol, bg⟩ := data.volumes
  have cont : Continuous G := continuous_matrix fun i j => (data.chart.normal.smooth i j).continuous
  have pos : 0 < (G 0).det.re := by simp [data.chart.normal.center]
  obtain ⟨O, r, ho, hx, law, eq⟩ :=
    vol.log_density (Complex.continuous_re.comp cont.matrix_det) pos
  obtain ⟨_, _, _, _, _, cc, _⟩ := vol
  refine ⟨O, r, χ, ℓ, data.chart.center ▸ hx, ho, law, cc.continuousAt, data.chart.center, eq, ?_⟩
  filter_upwards [bg] with z hz
  rw [Function.comp_apply, mul_sub, hz.1, hz.2]
  ring

/-- In a unit direction the lifted disk has precisely the vertical speed
of the chosen coordinate vector. This holds for any real dilation. -/
theorem axis (data : IsNormalProductStep B D η f u μ ν h c A y χ V G F P φ)
    (ce : Continuous η) (k : Fin n) (r : ℝ) :
    ∃ ψ : ℂ → ℂ, ContDiff ℝ ∞ ψ ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), fderiv ℝ ψ z Complex.I = Complex.I * fderiv ℝ ψ z 1) ∧
      fderiv ℝ ψ 0 1 = (A y (r • V 0 k)).2 ∧
      HasRegisteredGerm B D (η y) f (adjustedAxis P (realAxis k) (imagAxis k) r c ψ) := by
  obtain ⟨_, _, ⟨_, _, _, _, _, cc, _⟩, _⟩ := data.volumes
  obtain ⟨cr, speed⟩ := data.chart.speed k r
  refine ⟨fun z : ℂ => φ ((r • z) • realAxis k), data.chart.smooth.comp (by fun_prop),
    cr, speed, ?_⟩
  simpa only [Function.comp_apply, data.chart.center] using data.disks.axis (ce.comp cc) k r

/-- The mean tests yield the old quadratic inequality on every normal
coordinate axis, before applying any estimate to the solution. -/
theorem old_bound [T2Space Y] [BorelSpace Y]
    (data : IsNormalProductStep B D η f u μ ν h c A y χ V G F P φ)
    (ce : Continuous η) (cf : Continuous f) (strict : HasStrictMeans D (η y) f) (k : Fin n) :
    c * ‖(A y (V 0 k)).2‖ ^ 2 ≤ planeLaplacian (realAxis k) (imagAxis k) P 0 := by
  obtain ⟨ψ, smooth, cr, speed, germ⟩ := data.axis ce k 1
  have test := (germ.measure cf (adjustedAxis_contDiff data.smooth _ _ _ _ smooth)).nonneg cf strict
  rw [diskLevi_adjustedAxis data.smooth _ _ _ _ smooth cr, speed,
    one_smul, one_pow, one_mul] at test
  exact sub_nonneg.mp test

end IsNormalProductStep
end MeasureTheory
