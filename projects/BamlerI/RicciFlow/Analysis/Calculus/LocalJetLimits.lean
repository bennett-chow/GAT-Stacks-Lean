/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Finite-order locally uniform limits of actual spatial derivatives

Locally uniform convergence of the actual input derivatives constructs compatible
finite jets for the actual pointwise limit. No regularity or derivatives of the
limit function are assumed. Compact-core applications differentiate only on the
interior of the larger core, not at its boundary.
-/

set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {l : Filter ι} [NeBot l] {U : Set E} {n : ℕ} {f : ι → E → F} {g : E → F}
  {G : (k : ℕ) → E → E [×k]→L[ℝ] F}

private theorem hasFTaylorSeriesUpToOn_of_locally_uniform_jets
    (hU : IsOpen U) (hf : ∀ i, ContDiffOn ℝ n (f i) U)
    (hfg : ∀ x ∈ U, Tendsto (fun i => f i x) l (𝓝 (g x)))
    (hjets : ∀ k ≤ n, TendstoLocallyUniformlyOn
      (fun i x => iteratedFDeriv ℝ k (f i) x) (G k) l U) :
    HasFTaylorSeriesUpToOn n g (fun x k => G k x) U := by
  constructor
  · intro x hx
    have hzero := (continuousMultilinearCurryFin0 ℝ E F).continuous.continuousAt.tendsto.comp
      ((hjets 0 (Nat.zero_le n)).tendsto_at hx)
    have heq := tendsto_nhds_unique hzero (hfg x hx)
    exact heq
  · intro k hk x hx
    have hkn : k < n := by exact_mod_cast hk
    have hsucc : k + 1 ≤ n := Nat.succ_le_iff.mpr hkn
    let : NormedAddCommGroup (E [×k]→L[ℝ] F) :=
      ContinuousMultilinearMap.normedAddCommGroup'
    let : NormedAddCommGroup (E →L[ℝ] E [×k]→L[ℝ] F) :=
      ContinuousLinearMap.toNormedAddCommGroup
    let L : (E [×(k + 1)]→L[ℝ] F) ≃L[ℝ] (E →L[ℝ] E [×k]→L[ℝ] F) :=
      (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (k + 1) => E) F).toContinuousLinearEquiv
    have hd := hasFDerivAt_of_tendstoLocallyUniformlyOn hU
      (L.toContinuousLinearMap.uniformContinuous.comp_tendstoLocallyUniformlyOn
        (hjets (k + 1) hsucc))
      (fun i z hz => by
        have hd := (((hf i).contDiffAt (hU.mem_nhds hz)).differentiableAt_iteratedFDeriv
          (by exact_mod_cast hkn)).hasFDerivAt
        convert hd using 1
        rfl)
      (fun z hz => (hjets k hkn.le).tendsto_at hz) hx
    exact hd.hasFDerivWithinAt
  · intro k hk
    have hkn : k ≤ n := by exact_mod_cast hk
    apply (hjets k hkn).continuousOn
    apply Filter.Eventually.frequently
    apply Filter.Eventually.of_forall
    intro i
    apply ((hf i).continuousOn_iteratedFDerivWithin
      (by exact_mod_cast hkn) hU.uniqueDiffOn).congr
    intro x hx
    exact (iteratedFDerivWithin_of_isOpen k hU hx).symm

/-- A pointwise limit whose actual input derivatives converge locally uniformly through
order `n` is `C^n` on the open domain. No differentiability of the limit is assumed. -/
theorem contDiffOn_of_tendstoLocallyUniformlyOn_iteratedFDeriv
    (hU : IsOpen U) (hf : ∀ i, ContDiffOn ℝ n (f i) U)
    (hfg : ∀ x ∈ U, Tendsto (fun i => f i x) l (𝓝 (g x)))
    (hjets : ∀ k ≤ n, TendstoLocallyUniformlyOn
      (fun i x => iteratedFDeriv ℝ k (f i) x) (G k) l U) :
    ContDiffOn ℝ n g U :=
  (hasFTaylorSeriesUpToOn_of_locally_uniform_jets hU hf hfg hjets).contDiffOn

/-- The locally uniform limits of all actual input derivatives through the stated finite
order are the actual derivatives of the pointwise limit, on the open spatial domain. -/
theorem iteratedFDeriv_eq_of_tendstoLocallyUniformlyOn
    (hU : IsOpen U) (hf : ∀ i, ContDiffOn ℝ n (f i) U)
    (hfg : ∀ x ∈ U, Tendsto (fun i => f i x) l (𝓝 (g x)))
    (hjets : ∀ k ≤ n, TendstoLocallyUniformlyOn
      (fun i x => iteratedFDeriv ℝ k (f i) x) (G k) l U)
    {k : ℕ} (hk : k ≤ n) {x : E} (hx : x ∈ U) :
    iteratedFDeriv ℝ k g x = G k x := by
  rw [← iteratedFDerivWithin_of_isOpen k hU hx]
  have h := hasFTaylorSeriesUpToOn_of_locally_uniform_jets hU hf hfg hjets
  exact (h.eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hk) hU.uniqueDiffOn hx).symm

end DifferentialGeometry.Analysis
