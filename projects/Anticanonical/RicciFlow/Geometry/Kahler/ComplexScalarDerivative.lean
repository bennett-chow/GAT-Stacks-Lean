/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Kahler.Basic
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! # Differentiating complex coefficients over a real manifold -/
noncomputable section
open Set Bundle Filter
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Kahler
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
local notation "Iᵣ" => 𝓘(ℝ, E)

/-- At the center of the source chart a vector-valued derivative is an ordinary real derivative. -/
theorem mvfderiv_centered_chart {f : M → F} {x : M}
    (hf : MDifferentiableAt Iᵣ 𝓘(ℝ, F) f x) (X : TangentSpace Iᵣ x) :
    mvfderiv Iᵣ f x X = fderiv ℝ (f ∘ (chartAt E x).symm) (chartAt E x x) X := by
  rw [hf.mvfderiv]
  simp [writtenInExtChartAt, mfld_simps]
  rfl

theorem differentiableAt_centered_chart {f : M → F} {x : M}
    (hf : MDifferentiableAt Iᵣ 𝓘(ℝ, F) f x) :
    DifferentiableAt ℝ (f ∘ (chartAt E x).symm) (chartAt E x x) := by
  apply differentiableWithinAt_univ.mp
  simpa [writtenInExtChartAt, mfld_simps] using hf.differentiableWithinAt_writtenInExtChartAt

theorem mvfderiv_complex_mul {f h : M → ℂ} {x : M}
    (hf : MDifferentiableAt Iᵣ 𝓘(ℝ, ℂ) f x) (hh : MDifferentiableAt Iᵣ 𝓘(ℝ, ℂ) h x)
    (X : TangentSpace Iᵣ x) :
    mvfderiv Iᵣ (fun y => f y * h y) x X =
      mvfderiv Iᵣ f x X * h x + f x * mvfderiv Iᵣ h x X := by
  have hfh : MDifferentiableAt Iᵣ 𝓘(ℝ, ℂ) (fun y => f y * h y) x := hf.mul hh
  rw [mvfderiv_centered_chart hfh, mvfderiv_centered_chart hf, mvfderiv_centered_chart hh]
  let c := (chartAt E x).symm
  have heq : ((fun y => f y * h y) ∘ c) = (f ∘ c) * (h ∘ c) := rfl
  rw [heq, fderiv_mul (differentiableAt_centered_chart hf) (differentiableAt_centered_chart hh)]
  change ((f ∘ c) _ * fderiv ℝ (h ∘ c) _ X +
    (h ∘ c) _ * fderiv ℝ (f ∘ c) _ X) = _
  dsimp only [c, Function.comp_apply]
  rw [(chartAt E x).left_inv (mem_chart_source E x)]
  ring

theorem mvfderiv_eventuallyEq {f h : M → F} {x : M} (he : f =ᶠ[𝓝 x] h) :
    mvfderiv Iᵣ f x = mvfderiv Iᵣ h x := by
  unfold mvfderiv
  rw [he.mfderiv_eq]
  rfl

/-- A smoothly varying vector differentiates smooth vector-valued functions smoothly
on every open set where the function is smooth. -/
theorem contMDiffOn_mvfderiv_vector [IsManifold Iᵣ ∞ M] {u : Set M} (hu : IsOpen u)
    {f : M → F} (hf : ContMDiffOn Iᵣ 𝓘(ℝ, F) ∞ f u) {Y : ∀ x : M, TangentSpace Iᵣ x}
    (hY : ContMDiff Iᵣ ((𝓘(ℝ, E)).prod 𝓘(ℝ, E)) ∞ (T% Y)) :
    ContMDiffOn Iᵣ 𝓘(ℝ, F) ∞ (fun y => mvfderiv Iᵣ f y (Y y)) u := by
  have htm := hf.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hu.uniqueMDiffOn
  have h := htm.comp hY.contMDiffOn (fun _ h => h)
  have hout := contMDiff_snd_tangentBundle_modelSpace F 𝓘(ℝ, F) (n := ∞)
  apply (hout.comp_contMDiffOn h).congr
  intro y hy
  change mvfderiv Iᵣ f y (Y y) = mfderivWithin Iᵣ 𝓘(ℝ, F) f u y (Y y)
  rw [mfderivWithin_of_mem_nhds (hu.mem_nhds hy)]
  rfl

end RicciFlow.Geometry.Kahler
