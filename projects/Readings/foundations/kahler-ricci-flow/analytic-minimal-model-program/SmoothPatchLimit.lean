/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.LocalSmoothBound
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! # Smoothness of the pointwise limit in the interior

Bounds at every finite order are inputs. Their consequence is
smoothness of the same pointwise limit. Choosing a new subsequence to
prove a local differentiability assertion cannot change the function.
-/

open Set Filter
open scoped Topology ContDiff

namespace Real

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {K : Set E} {w : ℕ → E → F} {g : E → F}

/-- A pointwise limit on the interior has as many continuous
derivatives as indicated by the index of the estimates. -/
theorem BoundsThrough.regular {n : ℕ} (h : BoundsThrough K n w)
    (hk : IsCompact K) (conv : Convex ℝ K)
    (lim : ∀ z ∈ interior K, Tendsto (fun j => w j z) atTop (𝓝 (g z))) :
    ContDiffOn ℝ n g (interior K) := by
  induction n generalizing F with
  | zero =>
    obtain ⟨m, u, sm, cu, uniform⟩ := h.first.extract hk conv
    rw [Nat.cast_zero, contDiffOn_zero]
    refine (cu.mono interior_subset).congr ?_
    intro z hz
    exact tendsto_nhds_unique ((lim z hz).comp sm.tendsto_atTop)
      (uniform.tendsto_at (interior_subset hz))
  | succ n ih =>
    rw [BoundsThrough] at h
    obtain ⟨m, A, sm, _, uniform⟩ := h.2.first.extract hk conv
    have der : ∀ z ∈ interior K, HasFDerivAt g (A z) z :=
      fun _ hz => hasFDerivAt_of_tendstoUniformlyOn (f := fun j => w (m j))
        isOpen_interior (uniform.mono interior_subset)
        (fun j z hy => (h.1.diff (m j) z (interior_subset hy)).hasFDerivAt)
        (fun z hy => (lim z hy).comp sm.tendsto_atTop) hz
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_interior]
    refine ⟨fun z hz => (der z hz).differentiableAt.differentiableWithinAt, ?_, ?_⟩
    · simp
    · refine ih (h.2.reindex (S := K) Subset.rfl m) ?_
      intro z hz
      rw [(der z hz).fderiv]
      exact uniform.tendsto_at (interior_subset hz)

/-- Interior smoothness needs bounds at each order. There is no
estimate relating the constants at different orders. -/
theorem smooth_of_patch_limits (h : ∀ n, BoundsThrough K n w)
    (hk : IsCompact K) (conv : Convex ℝ K)
    (lim : ∀ z ∈ interior K, Tendsto (fun j => w j z) atTop (𝓝 (g z))) :
    ContDiffOn ℝ ∞ g (interior K) :=
  contDiffOn_infty.mpr fun n => (h n).regular hk conv lim

end Real
