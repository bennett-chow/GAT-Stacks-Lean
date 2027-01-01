/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique

/-! # Local characteristics through every point of a smooth regular chart -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Bundle Filter
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M]

/-- A time-dependent field smooth near one point has a two-sided characteristic through
that point, with the original time as parameter. The manifold may be incomplete. -/
theorem exists_local_time_dependent_regular_characteristic
    (V : ℝ → (x : M) → TangentSpace I x) (t : ℝ) (x : M)
    (smooth : ContMDiffAt (𝓘(ℝ).prod I) I.tangent 1
      (fun p : ℝ × M => (⟨p.2,V p.1 p.2⟩ : TangentBundle I M)) (t,x)) :
    ∃ (a b : ℝ) (γ : ℝ → M), t ∈ Ioo a b ∧ γ t = x ∧ ∀ r ∈ Ioo a b,
      HasMFDerivAt 𝓘(ℝ) I γ r ((1 : ℝ →L[ℝ] ℝ).smulRight (V r (γ r))) := by
  let Z (p : ℝ × M) : TangentSpace (𝓘(ℝ).prod I) p := (1,V p.1 p.2)
  have clock : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ).tangent 1
      (fun p : ℝ × M => (⟨p.1,(1 : ℝ)⟩ : TangentBundle 𝓘(ℝ) ℝ)) (t,x) := by
    apply contMDiffAt_totalSpace.mpr
    exact ⟨contMDiffAt_fst,by simpa using contMDiffAt_const (c := (1 : ℝ))⟩
  have susp : ContMDiffAt (𝓘(ℝ).prod I) (𝓘(ℝ).prod I).tangent 1
      (fun p => (⟨p,Z p⟩ : TangentBundle (𝓘(ℝ).prod I) (ℝ × M))) (t,x) :=
    contMDiff_equivTangentBundleProd_symm.contMDiffAt.comp (t,x) (clock.prodMk smooth)
  obtain ⟨η,initial,sol⟩ := exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless t susp
  obtain ⟨a,b,ht,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp sol
  have time (r : ℝ) (hr : r ∈ Ioo a b) : HasDerivAt (fun s => (η s).1) 1 r := by
    have q := (hasMFDerivAt_fst (I := 𝓘(ℝ)) (I' := I) (η r)).comp r (hs hr)
    rw [hasDerivAt_iff_hasFDerivAt, ← hasMFDerivAt_iff_hasFDerivAt]
    apply q.congr_mfderiv
    apply ContinuousLinearMap.ext
    intro a
    rfl
  have idtime (r : ℝ) (hr : r ∈ Ioo a b) : (η r).1 = r := by
    have zero (s : ℝ) (h : s ∈ Ioo a b) : HasDerivAt (fun k => (η k).1-k) 0 s := by
      simpa only [sub_self,id_eq] using (time s h).fun_sub (hasDerivAt_id s)
    have eq := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s h => (zero s h).differentiableAt.differentiableWithinAt)
      (fun s h => (zero s h).deriv) hr ht
    simpa [initial,sub_eq_zero] using eq
  refine ⟨a,b,fun r => (η r).2,ht,congrArg Prod.snd initial,?_⟩
  intro r hr
  have q := (hasMFDerivAt_snd (I := 𝓘(ℝ)) (I' := I) (η r)).comp r (hs hr)
  have eq : (ContinuousLinearMap.snd ℝ ℝ (TangentSpace I (η r).2)).comp
      ((1 : ℝ →L[ℝ] ℝ).smulRight (Z (η r))) =
      (1 : ℝ →L[ℝ] ℝ).smulRight (V r (η r).2) := by
    apply ContinuousLinearMap.ext
    intro a
    change a • V (η r).1 (η r).2 = a • V r (η r).2
    rw [idtime r hr]
  exact eq ▸ q

end RicciFlow.VolumeDichotomy
