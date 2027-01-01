/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularityScale.Interior.Chart.Naturality

/-! Transplant a compactly supported test function through a harmonic chart and extend by zero. -/
noncomputable section
open Manifold Metric Set Filter Function
open scoped ContDiff Manifold Topology
namespace DifferentialGeometry.HarmonicRadius
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] {g : SmoothRiemannianMetric (𝓡 n) M}
  {p : M} {r : ℝ} {φ : OpenPartialHomeomorph (Coordinates n) M}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The zero extension from the image of the given coordinate ball. -/
def transplant (φ : OpenPartialHomeomorph (Coordinates n) M) (r : ℝ) (u : Coordinates n → F) :
    M → F := (φ '' ball 0 r).indicator (u ∘ φ.symm)

omit [T2Space M] [NormedSpace ℝ F] in
theorem IsChart.transplant_comp (h : IsChart g p r φ) (u : Coordinates n → F) :
    EqOn (transplant φ r u ∘ φ) u (ball 0 r) := by
  intro z hz
  change (φ '' ball 0 r).indicator (u ∘ φ.symm) (φ z) = _
  rw [indicator_of_mem (mem_image_of_mem _ hz), Function.comp_apply,
    φ.left_inv (h.source_subset hz)]

omit [T2Space M] [NormedSpace ℝ F] in
theorem IsChart.support_transplant_subset (h : IsChart g p r φ) {u : Coordinates n → F}
    {K : Set (Coordinates n)} (hu : support u ⊆ K) :
    support (transplant φ r u) ⊆ φ '' (K ∩ ball 0 r) := by
  intro y hy
  by_cases hm : y ∈ φ '' ball 0 r
  · obtain ⟨z, hz, rfl⟩ := hm
    have hval := h.transplant_comp u hz
    change transplant φ r u (φ z) = u z at hval
    exact ⟨z, ⟨hu (by simpa only [mem_support, ← hval] using hy), hz⟩, rfl⟩
  · exact (hy (indicator_of_notMem hm _)).elim

/-- A smooth test function supported in a compact subset of the coordinate ball gives a
globally smooth, compactly supported function on the approximating manifold. -/
theorem IsChart.transplant_smooth_compact (h : IsChart g p r φ) {u : Coordinates n → F}
    (hu : ContDiff ℝ ∞ u) {K : Set (Coordinates n)} (hK : IsCompact K)
    (hKr : K ⊆ ball 0 r) (hs : support u ⊆ K) :
    ContMDiff (𝓡 n) 𝓘(ℝ, F) ∞ (transplant φ r u) ∧ tsupport (transplant φ r u) ⊆ φ '' K := by
  have hcomp : IsCompact (φ '' K) :=
    hK.image_of_continuousOn (φ.continuousOn.mono (hKr.trans h.source_subset))
  have hsub := (h.support_transplant_subset hs).trans (image_mono inter_subset_left)
  have ht := closure_minimal hsub hcomp.isClosed
  refine ⟨fun y => ?_, ht⟩
  by_cases hy : y ∈ φ '' ball 0 r
  · have htgt := h.coordinateDiffeomorph.open_target.mem_nhds hy
    have hvs := hu.contMDiff.contMDiffAt.comp y (h.smooth_inverse.contMDiffAt htgt)
    apply hvs.congr_of_eventuallyEq
    filter_upwards [htgt] with z hz
    exact indicator_of_mem hz _
  · have hv : y ∉ tsupport (transplant φ r u) := fun hm => hy (image_mono hKr (ht hm))
    exact (contMDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp hv)

end DifferentialGeometry.HarmonicRadius
