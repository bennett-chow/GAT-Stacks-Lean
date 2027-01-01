import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! Selected donor MvfderivCLM declarations at the preserved Integration pins.
Exact source revisions and adaptations are recorded in Evidence/donor-provenance.json. -/

open Set
open scoped Manifold

variable {k E F G : Type*} [NontriviallyNormedField k]
  [NormedAddCommGroup E] [NormedSpace k E]
  [NormedAddCommGroup F] [NormedSpace k F]
  [NormedAddCommGroup G] [NormedSpace k G]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners k E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {s : Set M} {x : M} {A : M → F →L[k] G} {v : M → F}

theorem MDifferentiableWithinAt.mvfderivWithin_clm_apply
    (hA : MDifferentiableWithinAt I 𝓘(k, F →L[k] G) A s x)
    (hv : MDifferentiableWithinAt I 𝓘(k, F) v s x) (hs : UniqueMDiffWithinAt I s x) :
    mvfderivWithin I (fun y => A y (v y)) s x =
      (A x).comp (mvfderivWithin I v s x) +
        (ContinuousLinearMap.apply k G (v x)).comp (mvfderivWithin I A s x) := by
  refine HasMFDerivWithinAt.mfderivWithin ⟨hA.1.clm_apply hv.1, ?_⟩ hs
  convert! hA.hasMFDerivWithinAt.2.clm_apply hv.hasMFDerivWithinAt.2 using 1
  simp
  rfl

theorem MDifferentiableAt.mvfderiv_clm_apply
    (hA : MDifferentiableAt I 𝓘(k, F →L[k] G) A x)
    (hv : MDifferentiableAt I 𝓘(k, F) v x) :
    mvfderiv I (fun y => A y (v y)) x =
      (A x).comp (mvfderiv I v x) +
        (ContinuousLinearMap.apply k G (v x)).comp (mvfderiv I A x) := by
  simpa only [mvfderivWithin_univ] using
    hA.mdifferentiableWithinAt.mvfderivWithin_clm_apply
      hv.mdifferentiableWithinAt (uniqueMDiffWithinAt_univ I)
