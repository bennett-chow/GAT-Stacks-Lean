/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularConvergence.Family
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Decompose smooth target functions into compactly supported functions of chart parameters. -/
noncomputable section
open Manifold Metric Set Filter Function
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.HarmonicRadius
variable {n : ℕ} {N : Type*} [MetricSpace N] [ChartedSpace (Coordinates n) N]
local notation "E" => Coordinates n

/-- Pull back a smooth function supported in an inner parameter disk and extend it by zero.
The model test then makes sense on every approximating coordinate ball. -/
theorem exists_compact_parameter_test (e : OpenPartialHomeomorph E N) {a b : ℝ}
    (he : e.source = ball 0 a) (hs : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e e.source)
    (hb : b < a) {F : N → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ F)
    (hF : support F ⊆ e '' ball 0 b) :
    ∃ u : E → ℝ, ContDiff ℝ ∞ u ∧ support u ⊆ closedBall 0 b ∧ EqOn u (F ∘ e) e.source := by
  classical
  let u := e.source.indicator (F ∘ e)
  have hu : support u ⊆ closedBall 0 b := by
    intro x hx
    by_cases hx' : x ∈ e.source
    · have hval : u x = F (e x) := indicator_of_mem hx' _
      obtain ⟨z, hz, hzx⟩ := hF (a := e x) (by simpa only [mem_support, ← hval] using hx)
      have hz' : z ∈ e.source := he.symm ▸ ball_subset_ball hb.le hz
      exact e.injOn hz' hx' hzx ▸ ball_subset_closedBall hz
    · exact (hx (indicator_of_notMem hx' _)).elim
  have ht : tsupport u ⊆ closedBall 0 b := closure_minimal hu isClosed_closedBall
  have hEq : EqOn u (F ∘ e) e.source := fun _ hx => indicator_of_mem hx _
  refine ⟨u, contMDiff_iff_contDiff.mp (show ContMDiff (𝓡 n) 𝓘(ℝ) ∞ u from ?_), hu, hEq⟩
  intro x
  by_cases hx : x ∈ e.source
  · exact (hf.contMDiffAt.comp x (hs.contMDiffAt (e.open_source.mem_nhds hx))).congr_of_eventuallyEq
      (hEq.eventuallyEq_of_mem (e.open_source.mem_nhds hx))
  · have hxt : x ∉ tsupport u := fun h => hx (he.symm ▸ closedBall_subset_ball hb (ht h))
    exact (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp hxt)

variable {J : Type*} [Fintype J] [IsManifold (𝓡 n) ∞ N] [SigmaCompactSpace N]

/-- A finite open cover of a compact set yields a decomposition valid on a whole
neighborhood, with each summand smooth and supported in its specified chart. -/
theorem exists_smooth_scalar_decomposition {K : Set N} (hK : IsCompact K)
    (V : J → Set N) (hV : ∀ j, IsOpen (V j)) (hcover : K ⊆ ⋃ j, V j) :
    ∃ O : Set N, IsOpen O ∧ K ⊆ O ∧ ∀ F : N → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ) ∞ F →
      ∃ f : J → N → ℝ, (∀ j, ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (f j)) ∧
        (∀ j, tsupport (f j) ⊆ V j) ∧ EqOn (fun y => ∑ j, f j y) F O := by
  let : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace E N
  obtain ⟨L, hL, hKL, hLV⟩ := exists_compact_between hK (isOpen_iUnion hV) hcover
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 n) hL.isClosed V hV hLV
  refine ⟨interior L, isOpen_interior, hKL, fun F hF =>
    ⟨fun j y => ρ j y * F y, fun j => (ρ j).contMDiff.mul hF, fun j =>
      tsupport_mul_subset_left.trans (hρ j), fun y hy => ?_⟩⟩
  change ∑ j, ρ j y * F y = F y
  rw [← Finset.sum_mul, ← finsum_eq_sum_of_fintype, ρ.sum_eq_one (interior_subset hy), one_mul]

end DifferentialGeometry.HarmonicRadius
