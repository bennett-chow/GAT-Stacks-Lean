/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Entropy.SlicePerelmanV
import RicciFlow.Geometry.Operator.JointScalarConvergence
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Composition

/-! # Smooth convergence of the actual Perelman Harnack density -/
set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.PDE.RicciFlow.Entropy DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness RicciFlow.Analysis.Compactness
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Analysis.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem scalar_expression_convergence {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {U : Set Z} (hU : IsOpen U)
    (d : ℕ) (τ : Z → ℝ) (hτ : ContDiffOn ℝ ∞ τ U)
    {u f L G R : ℕ → Z → ℝ} {u₀ f₀ L₀ G₀ R₀ : Z → ℝ}
    (hu : MapCInfConvergenceOnCompacts U u u₀)
    (hus : ∀ n, ContDiffOn ℝ ∞ (u n) U) (hu₀s : ContDiffOn ℝ ∞ u₀ U)
    (hf : MapCInfConvergenceOnCompacts U f f₀)
    (hfs : ∀ n, ContDiffOn ℝ ∞ (f n) U) (hf₀s : ContDiffOn ℝ ∞ f₀ U)
    (hL : MapCInfConvergenceOnCompacts U L L₀)
    (hLs : ∀ n, ContDiffOn ℝ ∞ (L n) U) (hL₀s : ContDiffOn ℝ ∞ L₀ U)
    (hG : MapCInfConvergenceOnCompacts U G G₀)
    (hGs : ∀ n, ContDiffOn ℝ ∞ (G n) U) (hG₀s : ContDiffOn ℝ ∞ G₀ U)
    (hR : MapCInfConvergenceOnCompacts U R R₀)
    (hRs : ∀ n, ContDiffOn ℝ ∞ (R n) U) (hR₀s : ContDiffOn ℝ ∞ R₀ U) :
    MapCInfConvergenceOnCompacts U
      (fun n z => (τ z * (2 * L n z - G n z + R n z) + f n z - d) * u n z)
      (fun z => (τ z * (2 * L₀ z - G₀ z + R₀ z) + f₀ z - d) * u₀ z) := by
  have h2L := mapCInfConvergence_mul hU (mapCInfConvergence_const (fun _ : Z => (2 : ℝ)))
    hL (fun _ => contDiffOn_const) contDiffOn_const hLs hL₀s
  have h2Ls (n : ℕ) := (contDiffOn_const (c := (2 : ℝ))).mul (hLs n)
  have h2L₀s := (contDiffOn_const (c := (2 : ℝ))).mul hL₀s
  have hLG := mapCInfConvergence_sub_on hU h2L hG h2Ls h2L₀s hGs hG₀s
  have hLGs (n : ℕ) := (h2Ls n).sub (hGs n)
  have hLG₀s := h2L₀s.sub hG₀s
  have hLGR := mapCInfConvergence_add_on hU hLG hR hLGs hLG₀s hRs hR₀s
  have hLGRs (n : ℕ) := (hLGs n).add (hRs n)
  have hLGR₀s := hLG₀s.add hR₀s
  have ht := mapCInfConvergence_mul hU (mapCInfConvergence_const τ) hLGR
    (fun _ => hτ) hτ hLGRs hLGR₀s
  have hts (n : ℕ) := hτ.mul (hLGRs n)
  have ht₀s := hτ.mul hLGR₀s
  have htf := mapCInfConvergence_add_on hU ht hf hts ht₀s hfs hf₀s
  have htfs (n : ℕ) := (hts n).add (hfs n)
  have htf₀s := ht₀s.add hf₀s
  have htfD := mapCInfConvergence_sub_on hU htf
    (mapCInfConvergence_const (fun _ : Z => (d : ℝ))) htfs htf₀s
    (fun _ => contDiffOn_const) contDiffOn_const
  exact mapCInfConvergence_mul hU htfD hu
    (fun n => (htfs n).sub contDiffOn_const) (htf₀s.sub contDiffOn_const) hus hu₀s

omit [I.Boundaryless] in
/-- The actual Harnack density converges smoothly when the same actual density,
potential, Laplacian, gradient energy and scalar curvature do. This algebraic
assembly retains the exact dimension, time factor and density multiplier. -/
theorem mapCInfConvergence_slicePerelmanV_of_operators
    (g : ℕ → ℝ → SmoothRiemannianMetric I M) (g₀ : ℝ → SmoothRiemannianMetric I M)
    (u : ℕ → ℝ → M → ℝ) (u₀ : ℝ → M → ℝ) (p : M)
    {U : Set (ℝ × E)} (hU : IsOpen U)
    (hu : MapCInfConvergenceOnCompacts U
      (fun n z => scalarOnE (I := I) p (u n z.1) z.2)
      (fun z => scalarOnE (I := I) p (u₀ z.1) z.2))
    (hus : ∀ n, ContDiffOn ℝ ∞
      (fun z : ℝ × E => scalarOnE (I := I) p (u n z.1) z.2) U)
    (hu₀s : ContDiffOn ℝ ∞
      (fun z : ℝ × E => scalarOnE (I := I) p (u₀ z.1) z.2) U)
    (hf : MapCInfConvergenceOnCompacts U
      (fun n z => perelmanPotential (Module.finrank ℝ E) z.1 (u n z.1)
        ((extChartAt I p).symm z.2))
      (fun z => perelmanPotential (Module.finrank ℝ E) z.1 (u₀ z.1)
        ((extChartAt I p).symm z.2)))
    (hfs : ∀ n, ContDiffOn ℝ ∞
      (fun z : ℝ × E => perelmanPotential (Module.finrank ℝ E) z.1 (u n z.1)
        ((extChartAt I p).symm z.2)) U)
    (hf₀s : ContDiffOn ℝ ∞
      (fun z : ℝ × E => perelmanPotential (Module.finrank ℝ E) z.1 (u₀ z.1)
        ((extChartAt I p).symm z.2)) U)
    (hL : MapCInfConvergenceOnCompacts U
      (fun n z => laplacian (LeviCivita (g n z.1)) (g n z.1)
        (perelmanPotential (Module.finrank ℝ E) z.1 (u n z.1)) ((extChartAt I p).symm z.2))
      (fun z => laplacian (LeviCivita (g₀ z.1)) (g₀ z.1)
        (perelmanPotential (Module.finrank ℝ E) z.1 (u₀ z.1)) ((extChartAt I p).symm z.2)))
    (hLs : ∀ n, ContDiffOn ℝ ∞
      (fun z : ℝ × E => laplacian (LeviCivita (g n z.1)) (g n z.1)
        (perelmanPotential (Module.finrank ℝ E) z.1 (u n z.1)) ((extChartAt I p).symm z.2)) U)
    (hL₀s : ContDiffOn ℝ ∞
      (fun z : ℝ × E => laplacian (LeviCivita (g₀ z.1)) (g₀ z.1)
        (perelmanPotential (Module.finrank ℝ E) z.1 (u₀ z.1)) ((extChartAt I p).symm z.2)) U)
    (hG : MapCInfConvergenceOnCompacts U
      (fun n z => (g n z.1).inner ((extChartAt I p).symm z.2)
        (gradientFun (g n z.1) (perelmanPotential (Module.finrank ℝ E) z.1 (u n z.1))
          ((extChartAt I p).symm z.2))
        (gradientFun (g n z.1) (perelmanPotential (Module.finrank ℝ E) z.1 (u n z.1))
          ((extChartAt I p).symm z.2)))
      (fun z => (g₀ z.1).inner ((extChartAt I p).symm z.2)
        (gradientFun (g₀ z.1) (perelmanPotential (Module.finrank ℝ E) z.1 (u₀ z.1))
          ((extChartAt I p).symm z.2))
        (gradientFun (g₀ z.1) (perelmanPotential (Module.finrank ℝ E) z.1 (u₀ z.1))
          ((extChartAt I p).symm z.2))))
    (hGs : ∀ n, ContDiffOn ℝ ∞
      (fun z : ℝ × E => (g n z.1).inner ((extChartAt I p).symm z.2)
        (gradientFun (g n z.1) (perelmanPotential (Module.finrank ℝ E) z.1 (u n z.1))
          ((extChartAt I p).symm z.2))
        (gradientFun (g n z.1) (perelmanPotential (Module.finrank ℝ E) z.1 (u n z.1))
          ((extChartAt I p).symm z.2))) U)
    (hG₀s : ContDiffOn ℝ ∞
      (fun z : ℝ × E => (g₀ z.1).inner ((extChartAt I p).symm z.2)
        (gradientFun (g₀ z.1) (perelmanPotential (Module.finrank ℝ E) z.1 (u₀ z.1))
          ((extChartAt I p).symm z.2))
        (gradientFun (g₀ z.1) (perelmanPotential (Module.finrank ℝ E) z.1 (u₀ z.1))
          ((extChartAt I p).symm z.2))) U)
    (hR : MapCInfConvergenceOnCompacts U
      (fun n z => metricScalarAt (g n z.1) ((extChartAt I p).symm z.2))
      (fun z => metricScalarAt (g₀ z.1) ((extChartAt I p).symm z.2)))
    (hRs : ∀ n, ContDiffOn ℝ ∞
      (fun z : ℝ × E => metricScalarAt (g n z.1) ((extChartAt I p).symm z.2)) U)
    (hR₀s : ContDiffOn ℝ ∞
      (fun z : ℝ × E => metricScalarAt (g₀ z.1) ((extChartAt I p).symm z.2)) U) :
    MapCInfConvergenceOnCompacts U
      (fun n z => slicePerelmanV (g n z.1) (u n z.1) z.1 ((extChartAt I p).symm z.2))
      (fun z => slicePerelmanV (g₀ z.1) (u₀ z.1) z.1 ((extChartAt I p).symm z.2)) := by
  exact scalar_expression_convergence hU (Module.finrank ℝ E) Prod.fst
    contDiff_fst.contDiffOn hu hus hu₀s hf hfs hf₀s hL hLs hL₀s hG hGs hG₀s hR hRs hR₀s

end RicciFlow.Analysis.Entropy
