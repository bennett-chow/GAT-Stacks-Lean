/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalOpenLeftRadius

/-! # Native interval Ricci data and the unchanged original kernel

The local coefficient extensions on the original closed slab yield the native
interval flow predicate on any open-left terminal subinterval. Kernel uniqueness
identifies its chosen kernel with the original closed kernel at every positive
age, including terminal poles.
-/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]

/-- Original closed-slab extensions give the native interval Ricci predicate,
with the actual metric and within-domain equation retained. -/
theorem closed_original_native_ricciFlow
    {h : ℝ} (hh : 0 ≤ h) (n : ℕ)
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : IsRicciFlowOn g (closedPoleSlab n h hh).carrier) :
    RicciFlow.Geometry.Flow.IsRicciFlowOn g (closedPoleSlab n h hh).carrier := by
  have hab : -((n : ℝ) + 1) ≤ h := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  exact ⟨hg.locallySmooth _ (left_mem_Icc.mpr hab) _ (right_mem_Icc.mpr hab) hab,
    hg.equation⟩

/-- The genuine source, restricted to an open-left terminal domain, meets
all native interval Ricci assumptions without changing the global metric. -/
theorem closed_original_native_openLeft_ricciFlow
    {h a : ℝ} (hh : 0 ≤ h) (n : ℕ)
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : IsRicciFlowOn g (closedPoleSlab n h hh).carrier)
    (hbuf : -((n : ℝ) + 1) ≤ a) :
    RicciFlow.Geometry.Flow.IsRicciFlowOn g (Ioc a h) :=
  (closed_original_native_ricciFlow hh n g hg).mono fun _ ht =>
    ⟨hbuf.trans ht.1.le, ht.2⟩

variable [CompactSpace N] [ConnectedSpace N] [NeZero (Module.finrank ℝ E)]

/-- The chosen open-left kernel equals the original closed kernel on its
entire positive-age domain. In particular their pointed Nash integrands agree. -/
theorem closed_original_openLeft_chosen_kernel_eq
    {h a : ℝ} (hh : 0 ≤ h) (n : ℕ)
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : IsRicciFlowOn g (closedPoleSlab n h hh).carrier)
    (hbuf : -((n : ℝ) + 1) ≤ a) :
    let hsub : Ioc a h ⊆ (closedPoleSlab n h hh).carrier :=
      fun _ ht => ⟨hbuf.trans ht.1.le, ht.2⟩
    let hflow := hg.mono hsub
    ∀ {s t : ℝ}, s ∈ Ioc a h → t ∈ Ioc a h → s < t → ∀ x y : N,
      heatKernelOverOfLocallySmooth g ordConnected_Ioc hflow.locallySmooth x t y s =
        heatKernelOverOfLocallySmooth g ordConnected_Icc hg.locallySmooth x t y s := by
  intro hsub hflow s t hs ht hst x y
  exact eq_heatKernelOverOfLocallySmooth_of_isEvolvingHeatKernel g ordConnected_Icc
    hg.locallySmooth (hsub hs) (hsub ht) hst _
    (forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g ordConnected_Ioc
      hflow.locallySmooth s hs t ht hst.le) x y

end RicciFlow.VolumeDichotomy
