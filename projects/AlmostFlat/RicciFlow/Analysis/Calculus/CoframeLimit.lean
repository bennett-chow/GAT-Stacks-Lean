/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.UniformSpace.LocallyUniformComposition
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! # Genuine C1 limits in an actual local coframe

Locally uniform convergence of values and actual coframe differentials
constructs the derivative of the limit. The inverse identities are required
only on the set containing those values, not on the entire target.
-/

noncomputable section
open Filter Set
open scoped Topology ContDiff
namespace LocalCoframe
variable {P Q E : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type*} {l : Filter ι} [NeBot l]

/-- Actual coframe differential convergence gives a genuine C1 limit with
exactly the prescribed coframe differential. No derivative of the limit is
assumed. The original coefficient and state norms are unchanged. -/
theorem development_of_locally_uniform_limit
    (theta : Q → Q →L[ℝ] E) (A : Q → E →L[ℝ] Q) (hA : Continuous A)
    {K : Set Q} (hinverse : ∀ z ∈ K,
      (theta z).comp (A z) = ContinuousLinearMap.id ℝ E ∧
        (A z).comp (theta z) = ContinuousLinearMap.id ℝ Q)
    {f : ι → P → Q} {u : P → Q} {omega : P → P →L[ℝ] E}
    {U : Set P} (hU : IsOpen U) (hf : ∀ n, DifferentiableOn ℝ (f n) U)
    (hfK : ∀ n, MapsTo (f n) U K) (huK : MapsTo u U K)
    (hu : TendstoLocallyUniformlyOn f u l U)
    (hform : TendstoLocallyUniformlyOn
      (fun n x => (theta (f n x)).comp (fderiv ℝ (f n) x)) omega l U)
    (homega : ContinuousOn omega U) :
    ContDiffOn ℝ 1 u U ∧
      ∀ x ∈ U, (theta (u x)).comp (fderiv ℝ u x) = omega x := by
  have hd (n : ι) (x : P) (hx : x ∈ U) :
      HasFDerivAt (f n) ((A (f n x)).comp
        ((theta (f n x)).comp (fderiv ℝ (f n) x))) x := by
    rw [← ContinuousLinearMap.comp_assoc, (hinverse _ (hfK n hx)).2,
      ContinuousLinearMap.id_comp]
    exact ((hf n x hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  have huc : ContinuousOn u U := hu.continuousOn
    (Eventually.frequently (Eventually.of_forall fun n => (hf n).continuousOn))
  have hcont : Continuous (fun p : Q × (P →L[ℝ] E) => (A p.1).comp p.2) :=
    (hA.comp continuous_fst).clm_comp continuous_snd
  have hder := (hu.prodMk hform).continuous_comp (huc.prodMk homega) hcont
  have hdu (x : P) (hx : x ∈ U) : HasFDerivAt u ((A (u x)).comp (omega x)) x :=
    hasFDerivAt_of_tendstoLocallyUniformlyOn hU hder hd (fun y hy => hu.tendsto_at hy) hx
  refine ⟨?_, ?_⟩
  · rw [show (1 : ℕ∞ω) = 0 + 1 from rfl,
      contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hU.uniqueDiffOn]
    exact ⟨by simp, (fun x => (A (u x)).comp (omega x)),
      contDiffOn_zero.mpr ((hA.comp_continuousOn huc).clm_comp homega),
      fun x hx => (hdu x hx).hasFDerivWithinAt⟩
  · intro x hx
    rw [(hdu x hx).fderiv, ← ContinuousLinearMap.comp_assoc,
      (hinverse _ (huK hx)).1, ContinuousLinearMap.id_comp]

end LocalCoframe
