/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Jet

/-! # Compact smooth convergence of spatial slice jets -/
set_option autoImplicit false
noncomputable section

open Set
open scoped ContDiff
open DifferentialGeometry.Analysis DifferentialGeometry.CheegerGromovCompactness

namespace RicciFlow.Analysis.Compactness

variable {P E F : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The spatial derivative is the joint derivative restricted to the spatial summand. -/
theorem fderiv_slice_eq_comp_inr {f : P × E → F} {z : P × E}
    (hf : DifferentiableAt ℝ f z) :
    fderiv ℝ (fun y => f (z.1, y)) z.2 =
      (fderiv ℝ f z).comp (ContinuousLinearMap.inr ℝ P E) := by
  exact (hf.hasFDerivAt.comp z.2
    ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))).fderiv

/-- Joint smoothness is preserved by taking a spatial derivative in each slice. -/
theorem contDiffOn_spatial_fderiv {U : Set (P × E)} (hU : IsOpen U)
    {f : P × E → F} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (fun z => fderiv ℝ (fun y => f (z.1, y)) z.2) U := by
  let L : ((P × E) →L[ℝ] F) →L[ℝ] (E →L[ℝ] F) :=
    (ContinuousLinearMap.compL ℝ E (P × E) F).flip
      (ContinuousLinearMap.inr ℝ P E)
  have hd := hf.fderiv_of_isOpen hU (m := ∞) (by simp)
  apply (L.contDiff.comp_contDiffOn hd).congr
  intro z hz
  exact fderiv_slice_eq_comp_inr
    ((hf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))

/-- Compact smooth convergence of joint maps passes to their spatial slice derivatives. -/
theorem mapCInfConvergence_spatial_fderiv {U : Set (P × E)} (hU : IsOpen U)
    {f : ℕ → P × E → F} {f₀ : P × E → F}
    (h : MapCInfConvergenceOnCompacts U f f₀)
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) U) (hf₀ : ContDiffOn ℝ ∞ f₀ U) :
    MapCInfConvergenceOnCompacts U
      (fun n z => fderiv ℝ (fun y => f n (z.1, y)) z.2)
      (fun z => fderiv ℝ (fun y => f₀ (z.1, y)) z.2) := by
  let L : ((P × E) →L[ℝ] F) →L[ℝ] (E →L[ℝ] F) :=
    (ContinuousLinearMap.compL ℝ E (P × E) F).flip
      (ContinuousLinearMap.inr ℝ P E)
  have hd := h.fderivOn hU hf hf₀
  have hL := mapCInfConvergence_clm hU L hd
    (fun n => (hf n).fderiv_of_isOpen hU (m := ∞) (by simp))
    (hf₀.fderiv_of_isOpen hU (m := ∞) (by simp))
  apply hL.congr hU
  · intro n z hz
    exact fderiv_slice_eq_comp_inr
      (((hf n).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))
  · intro z hz
    exact fderiv_slice_eq_comp_inr
      ((hf₀.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))

/-- The spatial two-jet of a jointly smooth map is jointly smooth. -/
theorem contDiffOn_spatial_jet2 {U : Set (P × E)} (hU : IsOpen U)
    {f : P × E → F} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (fun z => jet2 (fun y => f (z.1, y)) z.2) U := by
  have hd := contDiffOn_spatial_fderiv hU hf
  have hdd := contDiffOn_spatial_fderiv hU hd
  exact hf.prodMk (hd.prodMk hdd)

/-- Joint compact smooth convergence passes to the actual spatial two-jet. -/
theorem mapCInfConvergence_spatial_jet2 {U : Set (P × E)} (hU : IsOpen U)
    {f : ℕ → P × E → F} {f₀ : P × E → F}
    (h : MapCInfConvergenceOnCompacts U f f₀)
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) U) (hf₀ : ContDiffOn ℝ ∞ f₀ U) :
    MapCInfConvergenceOnCompacts U
      (fun n z => jet2 (fun y => f n (z.1, y)) z.2)
      (fun z => jet2 (fun y => f₀ (z.1, y)) z.2) := by
  have hd (n : ℕ) := contDiffOn_spatial_fderiv hU (hf n)
  have hd₀ := contDiffOn_spatial_fderiv hU hf₀
  have hdd (n : ℕ) := contDiffOn_spatial_fderiv hU (hd n)
  have hdd₀ := contDiffOn_spatial_fderiv hU hd₀
  have h1 := mapCInfConvergence_spatial_fderiv hU h hf hf₀
  have h2 := mapCInfConvergence_spatial_fderiv hU h1 hd hd₀
  exact mapCInfConvergence_prodMk hU h
    (mapCInfConvergence_prodMk hU h1 h2 hd hd₀ hdd hdd₀)
    hf hf₀ (fun n => (hd n).prodMk (hdd n)) (hd₀.prodMk hdd₀)

end RicciFlow.Analysis.Compactness
