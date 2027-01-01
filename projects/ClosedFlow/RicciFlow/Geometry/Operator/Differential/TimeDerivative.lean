/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Bundle.PartialMfderiv.TimeDerivativeWithin
import DifferentialGeometry.Geometry.Operator.Hessian.Trace.Realization
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import DifferentialGeometry.Bundle.PartialMfderiv.Interior

/-! # Closed-band time derivative of the actual differential one-form -/

set_option autoImplicit false
noncomputable section
open Set Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Operator
section Coordinates
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem hasDerivWithinAt_spatialFDeriv {G : ℝ → E → F} {sₜ : Set ℝ} {V : Set E}
    (hsₜ : UniqueDiffOn ℝ sₜ) (hsacc : sₜ ⊆ closure (interior sₜ)) (hV : IsOpen V)
    {t : ℝ} (ht : t ∈ sₜ) {x : E} (hx : x ∈ V)
    (hG : ContDiffOn ℝ 2 (Function.uncurry G) (sₜ ×ˢ V)) :
    HasDerivWithinAt (fun s => fderiv ℝ (fun y => G s y) x)
      (fderiv ℝ (fun y => derivWithin (fun s => G s y) sₜ t) x) sₜ t := by
  set H : ℝ × E → F := Function.uncurry G with hHdef
  set S : Set (ℝ × E) := sₜ ×ˢ V with hSdef
  have hUD : UniqueDiffOn ℝ S := UniqueDiffOn.prod hsₜ hV.uniqueDiffOn
  have hSacc : S ⊆ closure (interior S) := by
    have hsub : interior sₜ ×ˢ V ⊆ interior S := by
      rw [hSdef, interior_prod_eq, hV.interior_eq]
    refine fun q hq => closure_mono hsub ?_
    rw [hSdef] at hq
    rw [closure_prod_eq]
    exact ⟨hsacc hq.1, subset_closure hq.2⟩
  have hmem : (t, x) ∈ S := ⟨ht, hx⟩
  have hHcdOn : ContDiffOn ℝ 2 H S := hG
  have hHdiffOn : DifferentiableOn ℝ H S := hHcdOn.differentiableOn (by simp)
  have hHcdOn1 : ContDiffOn ℝ 1 (fderivWithin ℝ H S) S :=
    hHcdOn.fderivWithin hUD (by norm_num)
  have hHdiffOn1 : DifferentiableOn ℝ (fderivWithin ℝ H S) S := hHcdOn1.differentiableOn (by simp)
  have h2le : (minSmoothness ℝ 2 : WithTop ℕ∞) ≤ 2 := by
    simp
  have hsymm : IsSymmSndFDerivWithinAt ℝ H S (t, x) :=
    (hHcdOn.contDiffWithinAt hmem).isSymmSndFDerivWithinAt h2le hUD (hSacc hmem) hmem
  have hDs : Set.EqOn (fun y => derivWithin (fun s => G s y) sₜ t)
      (fun y => fderivWithin ℝ H S (t, y) (1, 0)) V := by
    intro y hy
    have hmaps : Set.MapsTo (fun s : ℝ => ((s, y) : ℝ × E)) sₜ S := fun s hs => ⟨hs, hy⟩
    have hpair : HasDerivWithinAt (fun s : ℝ => ((s, y) : ℝ × E)) (1, 0) sₜ t :=
      (hasDerivWithinAt_id t sₜ).prodMk (hasDerivWithinAt_const t sₜ y)
    exact ((hHdiffOn (t, y) ⟨ht, hy⟩).hasFDerivWithinAt.comp_hasDerivWithinAt t hpair
      hmaps).derivWithin
      (hsₜ t ht)
  have hFy : Set.EqOn (fun s => fderiv ℝ (fun y => G s y) x)
      (fun s => (fderivWithin ℝ H S (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) sₜ := by
    intro s hs
    have hmaps : Set.MapsTo (fun y : E => ((s, y) : ℝ × E)) V S := fun y hy => ⟨hs, hy⟩
    have hpair : HasFDerivWithinAt (fun y : E => ((s, y) : ℝ × E)) (ContinuousLinearMap.inr ℝ ℝ E) V
      x :=
      ((hasFDerivAt_const (s : ℝ) x).prodMk (hasFDerivAt_id x)).hasFDerivWithinAt
    exact (((hHdiffOn (s, x) ⟨hs, hx⟩).hasFDerivWithinAt.comp x hpair hmaps).hasFDerivAt
      (hV.mem_nhds hx)).fderiv
  rw [(Filter.eventuallyEq_of_mem (hV.mem_nhds hx) hDs).fderiv_eq]
  have hLHS : fderiv ℝ (fun y => fderivWithin ℝ H S (t, y) (1, 0)) x
      = ((fderivWithin ℝ (fderivWithin ℝ H S) S (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)).flip
          (1, 0) := by
    have hmaps : Set.MapsTo (fun y : E => ((t, y) : ℝ × E)) V S := fun y hy => ⟨ht, hy⟩
    have hpair : HasFDerivWithinAt (fun y : E => ((t, y) : ℝ × E)) (ContinuousLinearMap.inr ℝ ℝ E) V
      x :=
      ((hasFDerivAt_const (t : ℝ) x).prodMk (hasFDerivAt_id x)).hasFDerivWithinAt
    have hcomp : HasFDerivWithinAt (fun y : E => fderivWithin ℝ H S (t, y))
        ((fderivWithin ℝ (fderivWithin ℝ H S) S (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) V x :=
      (hHdiffOn1 (t, x) ⟨ht, hx⟩).hasFDerivWithinAt.comp x hpair hmaps
    have happly := (ContinuousLinearMap.apply ℝ F
      ((1, 0) : ℝ × E)).hasFDerivAt.comp_hasFDerivWithinAt
      x hcomp
    have happlyFDeriv := (happly.hasFDerivAt (hV.mem_nhds hx)).fderiv
    change fderiv ℝ (fun y => fderivWithin ℝ H S (t, y) (1, 0)) x =
      (ContinuousLinearMap.apply ℝ F (1, 0)).comp
        ((fderivWithin ℝ (fderivWithin ℝ H S) S (t, x)).comp
          (ContinuousLinearMap.inr ℝ ℝ E)) at happlyFDeriv
    rw [happlyFDeriv]
    ext z
    rfl
  have hmaps : Set.MapsTo (fun s : ℝ => ((s, x) : ℝ × E)) sₜ S :=
    fun s hs => ⟨hs, hx⟩
  have hpair : HasDerivWithinAt (fun s : ℝ => ((s, x) : ℝ × E)) (1, 0) sₜ t :=
    (hasDerivWithinAt_id t sₜ).prodMk (hasDerivWithinAt_const t sₜ x)
  have hcomp := (hHdiffOn1 (t, x) hmem).hasFDerivWithinAt.comp_hasDerivWithinAt
    t hpair hmaps
  have hder := ((ContinuousLinearMap.compL ℝ E (ℝ × E) F).flip
    (ContinuousLinearMap.inr ℝ ℝ E)).hasFDerivAt.comp_hasDerivWithinAt t hcomp
  apply (hder.congr_of_mem hFy ht).congr_deriv
  rw [hLHS]
  ext u
  exact hsymm.eq (1, 0) (0, u)

end Coordinates

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- On a nondegenerate closed primary time band, the actual cotangent differential
has within time derivative equal to the differential of the actual within time derivative. -/
theorem hasDerivWithinAt_differential1FormFun_time_Icc
    (c d : ℝ) (hcd : c < d) (f : ℝ → M → ℝ)
    (hf : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) 2
      (Function.uncurry f) (Icc c d ×ˢ (univ : Set M)))
    (x : M) (hx : I.IsInteriorPoint x) (t : ℝ) (ht : t ∈ Icc c d) :
    HasDerivWithinAt
      (fun r => differential1FormFun (I := I) (f r) x)
      (differential1FormFun (I := I)
        (fun z => derivWithin (fun r => f r z) (Icc c d) t) x)
      (Icc c d) t
 := by
  let V : Set E := interior (extChartAt I x).target
  let ξ := extChartAt I x x
  let G : ℝ → E → ℝ := fun r y => f r ((extChartAt I x).symm y)
  have hV : IsOpen V := isOpen_interior
  have hξ : ξ ∈ V := by
    apply mem_interior_iff_mem_nhds.mpr
    have h := extChartAt_target_mem_nhdsWithin (I := I) x
    rwa [nhdsWithin_eq_nhds.mpr (range_mem_nhds_isInteriorPoint hx)] at h
  have hchart : ContMDiffOn 𝓘(ℝ, E) I 2 (extChartAt I x).symm V :=
    (contMDiffOn_extChartAt_symm (I := I) x).mono interior_subset
  have harg : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ).prod I) 2
      (fun p : ℝ × E => (p.1, (extChartAt I x).symm p.2)) (Icc c d ×ˢ V) :=
    contMDiffOn_fst.prodMk (hchart.comp contMDiffOn_snd fun _ hp => hp.2)
  have hG : ContDiffOn ℝ 2 (Function.uncurry G) (Icc c d ×ˢ V) := by
    have hh := hf.comp harg (fun _ hp => ⟨hp.1, mem_univ _⟩)
    rw [chartedSpaceSelf_prod, ← modelWithCornersSelf_prod] at hh
    exact hh.contDiffOn
  have hacc : Icc c d ⊆ closure (interior (Icc c d)) := by
    rw [interior_Icc, closure_Ioo hcd.ne]
  have hraw := hasDerivWithinAt_spatialFDeriv (uniqueDiffOn_Icc hcd) hacc hV ht hξ hG
  have hfdiff (r : ℝ) (hr : r ∈ Icc c d) : MDifferentiableAt I 𝓘(ℝ) (f r) x := by
    have hh : ContMDiffOn I 𝓘(ℝ) 2 (f r) univ :=
      hf.comp (contMDiffOn_const.prodMk contMDiffOn_id) fun _ _ => ⟨hr, mem_univ _⟩
    exact (contMDiffOn_univ.mp hh).contMDiffAt.mdifferentiableAt (by norm_num)
  have htdiff : MDifferentiableAt I 𝓘(ℝ)
      (fun z => derivWithin (fun r => f r z) (Icc c d) t) x := by
    have hh := hf.time_derivWithin (m := 1) (uniqueDiffOn_Icc hcd) (by norm_num)
    have hs : ContMDiffOn I 𝓘(ℝ) 1
        (fun z => derivWithin (fun r => f r z) (Icc c d) t) univ :=
      hh.comp (contMDiffOn_const.prodMk contMDiffOn_id) fun _ _ => ⟨ht, mem_univ _⟩
    exact (contMDiffOn_univ.mp hs).contMDiffAt.mdifferentiableAt (by norm_num)
  let L : (E →L[ℝ] ℝ) →L[ℝ] Tensor0SSpace 1 I x :=
    (tensor0SSpaceContinuousLinearEquiv (I := I) (M := M) 1 x).symm.toContinuousLinearMap.comp
      (continuousMultilinearCurryFin1 ℝ E ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hrepr (u : M → ℝ) (hu : MDifferentiableAt I 𝓘(ℝ) u x) :
      differential1FormFun (I := I) u x =
        L (fderiv ℝ (fun y => u ((extChartAt I x).symm y)) ξ) := by
    ext v
    have hv : v = fun _ : Fin 1 => v 0 := by
      funext i
      fin_cases i
      rfl
    rw [hv, differential1FormFun_apply_eq_mvfderiv,
      mvfderiv_eq_fderiv_of_isInteriorPoint hx hu]
    rfl
  have hh := L.hasFDerivAt.comp_hasDerivWithinAt t hraw
  apply (hh.congr_of_mem (fun r hr => hrepr (f r) (hfdiff r hr)) ht).congr_deriv
  exact (hrepr _ htdiff).symm

end DifferentialGeometry.Geometry.Operator
