import IndexTheory.EllReg.ContReg
import IndexTheory.Geometry.WhitneyFormSection

/-!
# Weak ⇒ smooth for the Hodge Laplacian in every degree

On an oriented Riemannian four-manifold, a `k`-form `w` that is continuous on an open set `Ω` and
weakly harmonic there (`∫ ⟨w, Δ_k ψ⟩ dvol = 0` for every smooth `k`-form `ψ` with compact support
in `Ω`) is smooth on `Ω`: `contMDiffOn_weakHodgeLap0`, …, `contMDiffOn_weakHodgeLap4`.

Bridges for Whitney-coordinate input: `continuousOn_whitneyRho` (`x ↦ ρ_x(u x)` is a continuous
section when `u` is continuous) and `continuousOn_dite_subtype` (extension by zero of a
continuous function on a subset).
-/

noncomputable section

open Set Filter Topology Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff

namespace IndexTheory

namespace EllReg

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "𝓘₄" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))

section Final

variable {U : Type} [TopologicalSpace U] [ChartedSpace E4 U] [IsManifold 𝓘₄ ∞ U] [T2Space U]
  [SigmaCompactSpace U] [MeasurableSpace U] [BorelSpace U]

/-- **Weak ⇒ smooth for `Δ₀`.** -/
theorem contMDiffOn_weakHodgeLap0 (g : SmoothRiemannianMetric 𝓘₄ U)
    (o : ManifoldOrientation 𝓘₄ U 4) {Ω : Set U} (hΩ : IsOpen Ω)
    {w : ∀ x : U, TangentSpace 𝓘₄ x [⋀^Fin 0]→L[ℝ] ℝ}
    (hw : ContinuousOn (fun x => (⟨x, w x⟩ : TotalSpace (E4 [⋀^Fin 0]→L[ℝ] ℝ)
      (fun x => TangentSpace 𝓘₄ x [⋀^Fin 0]→L[ℝ] ℝ))) Ω)
    (hweak : ∀ ψ : DifferentialForm 𝓘₄ U 0, IsCompact (closure {x | ψ x ≠ 0}) →
      closure {x | ψ x ≠ 0} ⊆ Ω →
      ∫ x, metricExteriorInnerAt g x (w x) (metricHodgeLaplacianZeroForm g o ψ x)
        ∂riemannianVolumeMeasure (I := 𝓘₄) (M := U) g = 0) :
    ContMDiffOn 𝓘₄ (ModelWithCorners.prod 𝓘₄ 𝓘(ℝ, E4 [⋀^Fin 0]→L[ℝ] ℝ)) ∞
      (fun x => (⟨x, w x⟩ : TotalSpace (E4 [⋀^Fin 0]→L[ℝ] ℝ)
        (fun x => TangentSpace 𝓘₄ x [⋀^Fin 0]→L[ℝ] ℝ))) Ω := by
  obtain rfl : ‹MeasurableSpace U› = borel U := BorelSpace.measurable_eq
  exact contMDiffOn_of_seqRegular g _ (seqRegular_zero g o) (closure_support_hodgeLap0_subset g o)
    hΩ hw hweak

/-- **Weak ⇒ smooth for `Δ₁`.** -/
theorem contMDiffOn_weakHodgeLap1 (g : SmoothRiemannianMetric 𝓘₄ U)
    (o : ManifoldOrientation 𝓘₄ U 4) {Ω : Set U} (hΩ : IsOpen Ω)
    {w : ∀ x : U, TangentSpace 𝓘₄ x [⋀^Fin 1]→L[ℝ] ℝ}
    (hw : ContinuousOn (fun x => (⟨x, w x⟩ : TotalSpace (E4 [⋀^Fin 1]→L[ℝ] ℝ)
      (fun x => TangentSpace 𝓘₄ x [⋀^Fin 1]→L[ℝ] ℝ))) Ω)
    (hweak : ∀ ψ : DifferentialForm 𝓘₄ U 1, IsCompact (closure {x | ψ x ≠ 0}) →
      closure {x | ψ x ≠ 0} ⊆ Ω →
      ∫ x, metricExteriorInnerAt g x (w x) (metricHodgeLaplacianOneForm g o ψ x)
        ∂riemannianVolumeMeasure (I := 𝓘₄) (M := U) g = 0) :
    ContMDiffOn 𝓘₄ (ModelWithCorners.prod 𝓘₄ 𝓘(ℝ, E4 [⋀^Fin 1]→L[ℝ] ℝ)) ∞
      (fun x => (⟨x, w x⟩ : TotalSpace (E4 [⋀^Fin 1]→L[ℝ] ℝ)
        (fun x => TangentSpace 𝓘₄ x [⋀^Fin 1]→L[ℝ] ℝ))) Ω := by
  obtain rfl : ‹MeasurableSpace U› = borel U := BorelSpace.measurable_eq
  exact contMDiffOn_of_seqRegular g _ (seqRegular_one g o) (closure_support_hodgeLap1_subset g o)
    hΩ hw hweak

/-- **Weak ⇒ smooth for `Δ₂`.** -/
theorem contMDiffOn_weakHodgeLap2 (g : SmoothRiemannianMetric 𝓘₄ U)
    (o : ManifoldOrientation 𝓘₄ U 4) {Ω : Set U} (hΩ : IsOpen Ω)
    {w : ∀ x : U, TangentSpace 𝓘₄ x [⋀^Fin 2]→L[ℝ] ℝ}
    (hw : ContinuousOn (fun x => (⟨x, w x⟩ : TotalSpace (E4 [⋀^Fin 2]→L[ℝ] ℝ)
      (fun x => TangentSpace 𝓘₄ x [⋀^Fin 2]→L[ℝ] ℝ))) Ω)
    (hweak : ∀ ψ : DifferentialForm 𝓘₄ U 2, IsCompact (closure {x | ψ x ≠ 0}) →
      closure {x | ψ x ≠ 0} ⊆ Ω →
      ∫ x, metricExteriorInnerAt g x (w x) (metricHodgeLaplacianTwoForm g o ψ x)
        ∂riemannianVolumeMeasure (I := 𝓘₄) (M := U) g = 0) :
    ContMDiffOn 𝓘₄ (ModelWithCorners.prod 𝓘₄ 𝓘(ℝ, E4 [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun x => (⟨x, w x⟩ : TotalSpace (E4 [⋀^Fin 2]→L[ℝ] ℝ)
        (fun x => TangentSpace 𝓘₄ x [⋀^Fin 2]→L[ℝ] ℝ))) Ω := by
  obtain rfl : ‹MeasurableSpace U› = borel U := BorelSpace.measurable_eq
  exact contMDiffOn_of_seqRegular g _ (seqRegular_two g o) (closure_support_hodgeLap2_subset g o)
    hΩ hw hweak

/-- **Weak ⇒ smooth for `Δ₃`.** -/
theorem contMDiffOn_weakHodgeLap3 (g : SmoothRiemannianMetric 𝓘₄ U)
    (o : ManifoldOrientation 𝓘₄ U 4) {Ω : Set U} (hΩ : IsOpen Ω)
    {w : ∀ x : U, TangentSpace 𝓘₄ x [⋀^Fin 3]→L[ℝ] ℝ}
    (hw : ContinuousOn (fun x => (⟨x, w x⟩ : TotalSpace (E4 [⋀^Fin 3]→L[ℝ] ℝ)
      (fun x => TangentSpace 𝓘₄ x [⋀^Fin 3]→L[ℝ] ℝ))) Ω)
    (hweak : ∀ ψ : DifferentialForm 𝓘₄ U 3, IsCompact (closure {x | ψ x ≠ 0}) →
      closure {x | ψ x ≠ 0} ⊆ Ω →
      ∫ x, metricExteriorInnerAt g x (w x) (metricHodgeLaplacianThreeForm g o ψ x)
        ∂riemannianVolumeMeasure (I := 𝓘₄) (M := U) g = 0) :
    ContMDiffOn 𝓘₄ (ModelWithCorners.prod 𝓘₄ 𝓘(ℝ, E4 [⋀^Fin 3]→L[ℝ] ℝ)) ∞
      (fun x => (⟨x, w x⟩ : TotalSpace (E4 [⋀^Fin 3]→L[ℝ] ℝ)
        (fun x => TangentSpace 𝓘₄ x [⋀^Fin 3]→L[ℝ] ℝ))) Ω := by
  obtain rfl : ‹MeasurableSpace U› = borel U := BorelSpace.measurable_eq
  exact contMDiffOn_of_seqRegular g _ (seqRegular_three g o)
    (closure_support_hodgeLap3_subset g o) hΩ hw hweak

/-- **Weak ⇒ smooth for `Δ₄`.** -/
theorem contMDiffOn_weakHodgeLap4 (g : SmoothRiemannianMetric 𝓘₄ U)
    (o : ManifoldOrientation 𝓘₄ U 4) {Ω : Set U} (hΩ : IsOpen Ω)
    {w : ∀ x : U, TangentSpace 𝓘₄ x [⋀^Fin 4]→L[ℝ] ℝ}
    (hw : ContinuousOn (fun x => (⟨x, w x⟩ : TotalSpace (E4 [⋀^Fin 4]→L[ℝ] ℝ)
      (fun x => TangentSpace 𝓘₄ x [⋀^Fin 4]→L[ℝ] ℝ))) Ω)
    (hweak : ∀ ψ : DifferentialForm 𝓘₄ U 4, IsCompact (closure {x | ψ x ≠ 0}) →
      closure {x | ψ x ≠ 0} ⊆ Ω →
      ∫ x, metricExteriorInnerAt g x (w x) (metricHodgeLaplacianFourForm g o ψ x)
        ∂riemannianVolumeMeasure (I := 𝓘₄) (M := U) g = 0) :
    ContMDiffOn 𝓘₄ (ModelWithCorners.prod 𝓘₄ 𝓘(ℝ, E4 [⋀^Fin 4]→L[ℝ] ℝ)) ∞
      (fun x => (⟨x, w x⟩ : TotalSpace (E4 [⋀^Fin 4]→L[ℝ] ℝ)
        (fun x => TangentSpace 𝓘₄ x [⋀^Fin 4]→L[ℝ] ℝ))) Ω := by
  obtain rfl : ‹MeasurableSpace U› = borel U := BorelSpace.measurable_eq
  exact contMDiffOn_of_seqRegular g _ (seqRegular_four g o)
    (closure_support_hodgeLap4_subset g o) hΩ hw hweak

end Final

section Bridges

variable {U : Type} [TopologicalSpace U] [ChartedSpace E4 U] [IsManifold 𝓘₄ ∞ U]

/-- **Whitney bridge**: for a Whitney embedding and `u` continuous on `Ω`, the section
`x ↦ ρ_x (u x)` is continuous on `Ω`. -/
theorem continuousOn_whitneyRho (W : Whitney.Data E4 U) (k : ℕ) {Ω : Set U}
    {u : U → EuclideanSpace ℝ (Fin W.n) [⋀^Fin k]→L[ℝ] ℝ} (hu : ContinuousOn u Ω) :
    ContinuousOn (fun x => (⟨x, W.ρ k x (u x)⟩ : TotalSpace (E4 [⋀^Fin k]→L[ℝ] ℝ)
      (fun x => TangentSpace 𝓘₄ x [⋀^Fin k]→L[ℝ] ℝ))) Ω := by
  classical
  have : FiniteDimensional ℝ (EuclideanSpace ℝ (Fin W.n) [⋀^Fin k]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
      (Module.finBasis ℝ (EuclideanSpace ℝ (Fin W.n)))).finiteDimensional_of_finite
  let bG := Module.finBasis ℝ (EuclideanSpace ℝ (Fin W.n) [⋀^Fin k]→L[ℝ] ℝ)
  let η : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin W.n) [⋀^Fin k]→L[ℝ] ℝ)) →
      DifferentialForm 𝓘₄ U k := fun j =>
    DifferentialForm.pullback W.e W.smooth_e (DifferentialForm.constant (bG j))
  have hη : ∀ j x, η j x = W.ρ k x (bG j) := fun j x => rfl
  have hexp : ∀ x, W.ρ k x (u x) = ∑ j, bG.repr (u x) j • η j x := by
    intro x
    conv_lhs => rw [← bG.sum_repr (u x)]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_smul]
    rfl
  have hc : ∀ j, ContinuousOn (fun x => bG.repr (u x) j) Ω := fun j =>
    (bG.coord j).continuous_of_finiteDimensional.comp_continuousOn hu
  have hs : ContMDiffOn 𝓘₄ (ModelWithCorners.prod 𝓘₄ 𝓘(ℝ, E4 [⋀^Fin k]→L[ℝ] ℝ)) 0
      (fun x => (⟨x, ∑ j, bG.repr (u x) j • η j x⟩ : TotalSpace (E4 [⋀^Fin k]→L[ℝ] ℝ)
        (fun x => TangentSpace 𝓘₄ x [⋀^Fin k]→L[ℝ] ℝ))) Ω :=
    ContMDiffOn.sum_section (fun j _ => ContMDiffOn.smul_section
      (contMDiffOn_zero_iff.mpr (hc j)) ((η j).contMDiff.contMDiffOn.of_le (by simp)))
  exact contMDiffOn_zero_iff.mp (hs.congr (fun x _ => by rw [hexp]))

end Bridges

end EllReg

end IndexTheory
