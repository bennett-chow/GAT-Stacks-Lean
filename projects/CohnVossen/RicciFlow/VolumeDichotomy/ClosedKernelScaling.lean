/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.TangentClosedRescaling
import RicciFlow.VolumeDichotomy.ClosedRawKernelMeasureScaling

/-! Exact densities and actual conjugate measures of the native chosen closed
heat kernels after rebasing and rescaling. This is the kernel-level bridge,
including terminal Dirac measures, for genuine closed-source presentations. -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [ConnectedSpace N] [CompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- Uniqueness identifies the NEW native chosen closed kernel with the exact
rescaled original density at every positive-gap spatial row. -/
theorem closed_rescaled_kernel_eq
    {a b : ℝ} (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : IsRicciFlowOn g (Icc a b)) (c : ℝ) (hc : 0 < c) (pole : ℝ) (n : ℕ)
    (hwindow : MapsTo (fun s : ℝ => pole+s/c)
      (closedPoleSlab n 0 (le_refl 0)).carrier (Icc a b))
    {s t : ℝ} (hs : s ∈ (closedPoleSlab n 0 (le_refl 0)).carrier)
    (ht : t ∈ (closedPoleSlab n 0 (le_refl 0)).carrier) (hst : s < t) (x y : N) :
    let G := rescaledMetricFamily g c hc pole
    let hG := closed_rescaled_ricciFlowOn g hg c hc pole n hwindow
    heatKernelOverOfLocallySmooth G ordConnected_Icc hG.locallySmooth x t y s =
      rescaledKernel (Module.finrank ℝ E)
        (heatKernelOverOfLocallySmooth g ordConnected_Icc hg.locallySmooth) c pole x t y s := by
  let G := rescaledMetricFamily g c hc pole
  let hG := closed_rescaled_ricciFlowOn g hg c hc pole n hwindow
  let φ := fun r : ℝ => pole+r/c
  have hφ (r : ℝ) : c*(φ r-pole) = r := by dsimp [φ]; field_simp; ring
  have hst' : φ s < φ t := by
    have hd := div_lt_div_of_pos_right hst hc
    dsimp only [φ]
    linarith
  have hK := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g ordConnected_Icc
    hg.locallySmooth (φ s) (hwindow hs) (φ t) (hwindow ht) hst'.le
  have hres := hK.rescaled hst'
    (hg.locallySmooth (φ s) (hwindow hs) (φ t) (hwindow ht) hst'.le) hc pole
  rw [hφ,hφ] at hres
  have hchosen := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth G ordConnected_Icc
    hG.locallySmooth s hs t ht hst.le
  exact hres.unique hchosen
    (show ((t,x),(s,y)) ∈ kernelDomain N s t from ⟨le_rfl,hst,le_rfl⟩)

/-- The actual new chosen-kernel conjugate measure is the original actual
measure at the exact old affine times. Equal-time Dirac measures are included. -/
theorem closed_rescaled_conjugateKernelMeasure_eq
    {a b : ℝ} (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : IsRicciFlowOn g (Icc a b)) (c : ℝ) (hc : 0 < c) (pole : ℝ) (n : ℕ)
    (hwindow : MapsTo (fun s : ℝ => pole+s/c)
      (closedPoleSlab n 0 (le_refl 0)).carrier (Icc a b))
    {s t : ℝ} (hs : s ∈ (closedPoleSlab n 0 (le_refl 0)).carrier)
    (ht : t ∈ (closedPoleSlab n 0 (le_refl 0)).carrier) (hst : s ≤ t) (x : N) :
    let G := rescaledMetricFamily g c hc pole
    let hG := closed_rescaled_ricciFlowOn g hg c hc pole n hwindow
    conjugateKernelMeasure G (heatKernelOverOfLocallySmooth G ordConnected_Icc hG.locallySmooth)
      t x s = conjugateKernelMeasure g
        (heatKernelOverOfLocallySmooth g ordConnected_Icc hg.locallySmooth)
        (pole+t/c) x (pole+s/c) := by
  let G := rescaledMetricFamily g c hc pole
  let hG := closed_rescaled_ricciFlowOn g hg c hc pole n hwindow
  let K := heatKernelOverOfLocallySmooth g ordConnected_Icc hg.locallySmooth
  let K' := heatKernelOverOfLocallySmooth G ordConnected_Icc hG.locallySmooth
  have hφ (r : ℝ) : c*((pole+r/c)-pole) = r := by field_simp; ring
  have hm := closed_conjugateKernelMeasure_rescaled_raw g K hc pole (pole+t/c) (pole+s/c) x
  rw [hφ,hφ] at hm
  change conjugateKernelMeasure G K' t x s = _
  apply Eq.trans ?_ hm
  by_cases hst' : s = t
  · subst s
    rw [conjugateKernelMeasure_self,conjugateKernelMeasure_self]
  · rw [conjugateKernelMeasure_of_lt _ _ (hst.lt_of_ne hst') x,
      conjugateKernelMeasure_of_lt _ _ (hst.lt_of_ne hst') x]
    congr 1
    funext y
    exact congrArg ENNReal.ofReal (closed_rescaled_kernel_eq g hg c hc pole n hwindow
      hs ht (hst.lt_of_ne hst') x y)

end RicciFlow.VolumeDichotomy
