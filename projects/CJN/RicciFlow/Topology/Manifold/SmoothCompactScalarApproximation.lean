/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Compactness.LocallyCompact

/-!
# Smooth scalar approximation with a fixed compact cutoff

A finite-dimensional sigma-compact smooth manifold has compact smooth cutoffs
and uniformly close smooth scalar approximants. Multiplication by a fixed cutoff
retains compact support and bounds the approximation error by that same cutoff.
-/
noncomputable section
open Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

theorem exists_smooth_compact_cutoff {K : Set M} (hK : IsCompact K) :
    ∃ χ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (χ : M → ℝ) ∧
      (∀ x, χ x ∈ Icc 0 1) ∧ ∀ x ∈ K, χ x = 1 := by
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨L, hL, hKL⟩ := exists_compact_superset hK
  obtain ⟨χ, hχs, hχr, hχsupp, hχone⟩ := exists_contMDiff_support_eq_eq_one_iff I
    isOpen_interior hK.isClosed hKL (n := ⊤)
  refine ⟨⟨χ, hχs⟩, ?_, fun x => hχr (mem_range_self x), fun x hx => (hχone x).mp hx⟩
  apply hL.of_isClosed_subset (isClosed_tsupport χ)
  change closure (Function.support χ) ⊆ L
  rw [hχsupp]
  exact closure_minimal interior_subset hL.isClosed

theorem exists_smooth_uniform_approx {f : M → ℝ} (hf : Continuous f)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ g : C^∞⟮I, M; ℝ⟯, ∀ x, |g x - f x| < ε := by
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const I
    (t := fun x => Ioo (f x - ε) (f x + ε)) (fun _ => convex_Ioo _ _) (n := ⊤) (by
      intro x
      refine ⟨f x, ?_⟩
      have hnear : ∀ᶠ y in 𝓝 x, f y ∈ Ioo (f x - ε) (f x + ε) :=
        hf.continuousAt.eventually (Ioo_mem_nhds (by linarith) (by linarith))
      filter_upwards [hnear] with y hy
      constructor <;> linarith [hy.1, hy.2])
  refine ⟨g, fun x => abs_lt.mpr ?_⟩
  constructor <;> linarith [(hg x).1, (hg x).2]

theorem exists_weighted_smooth_compact_approx {f : M → ℝ} (hf : Continuous f)
    (χ : C^∞⟮I, M; ℝ⟯) (hχc : HasCompactSupport (χ : M → ℝ))
    (hχn : ∀ x, 0 ≤ χ x) (hχ : ∀ x ∈ tsupport f, χ x = 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ ψ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (ψ : M → ℝ) ∧
      ∀ x, |f x - ψ x| ≤ ε * χ x := by
  obtain ⟨g, hg⟩ := exists_smooth_uniform_approx I hf ε hε
  refine ⟨⟨fun x => χ x * g x, χ.contMDiff.mul g.contMDiff⟩, hχc.mul_right, fun x => ?_⟩
  have heq : f x = χ x * f x := by
    by_cases hx : x ∈ tsupport f
    · rw [hχ x hx, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  change |f x - χ x * g x| ≤ ε * χ x
  calc
    _ = |χ x| * |f x - g x| := by
      rw [← abs_mul]
      congr 1
      nlinarith only [heq]
    _ = χ x * |g x - f x| := by rw [abs_of_nonneg (hχn x), abs_sub_comm]
    _ ≤ χ x * ε := mul_le_mul_of_nonneg_left (hg x).le (hχn x)
    _ = ε * χ x := mul_comm _ _
end DifferentialGeometry.Topology
