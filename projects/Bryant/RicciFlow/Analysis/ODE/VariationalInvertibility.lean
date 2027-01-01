/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.ODE.LinearEvolution
import RicciFlow.Analysis.ODE.ParametricRegularity

/-!
# Actual spatial derivatives of ODE solutions remain invertible

The variational equation is derived from the actual solution equation by
commuting time and spatial derivatives. Identity initial data and uniqueness
for linear evolution then preserve invertibility on the whole connected
controlled time interval, without a short-time smallness assumption.
-/

noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace ParametricODE

/-- The actual spatial derivative of a jointly smooth family of solutions
satisfies the variational equation on its original open time interval. -/
theorem hasDerivAt_fderiv_solution {E X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {I : Set ℝ} {A : Set E} {V : Set X}
    (hI : IsOpen I) (hA : IsOpen A) (hV : IsOpen V)
    {v : ℝ → X → X} (hv : ∀ t ∈ I, DifferentiableOn ℝ (v t) V)
    {γ : E → ℝ → X}
    (hs : ContDiffOn ℝ ∞ (fun q : ℝ × E => γ q.2 q.1) (I ×ˢ A))
    (hγ : ∀ x ∈ A, ∀ t ∈ I, HasDerivAt (γ x) (v t (γ x t)) t)
    (hstay : ∀ x ∈ A, ∀ t ∈ I, γ x t ∈ V)
    {x : E} (hx : x ∈ A) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s => fderiv ℝ (fun y => γ y s) x)
      ((fderiv ℝ (v t) (γ x t)).comp (fderiv ℝ (fun y => γ y t) x)) t := by
  have hDs : ContDiffOn ℝ ∞ (fun q : ℝ × E => fderiv ℝ (fun y => γ y q.1) q.2)
      (I ×ˢ A) := DifferentialGeometry.Analysis.spatialFDeriv_contDiffOn
        (G := fun t y => γ y t) hI.uniqueDiffOn hA hs
  have hslice : ContDiffOn ℝ ∞ (fun s => fderiv ℝ (fun y => γ y s) x) I :=
    hDs.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hu => ⟨hu, hx⟩)
  have hcomm := DifferentialGeometry.Analysis.fderiv_derivWithin_time_comm
    (G := fun t y => γ y t) hI.uniqueDiffOn
    (by rw [hI.interior_eq]; exact subset_closure) hA ht hx hs
  have he : (fun y => derivWithin (γ y) I t) =ᶠ[𝓝 x] (fun y => v t (γ y t)) := by
    filter_upwards [hA.mem_nhds hx] with y hy
    exact (hγ y hy t ht).hasDerivWithinAt.derivWithin (hI.uniqueDiffOn t ht)
  have hys : ContDiffOn ℝ ∞ (fun y => γ y t) A :=
    hs.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hy => ⟨ht, hy⟩)
  have hy : DifferentiableAt ℝ (fun y => γ y t) x :=
    (hys.contDiffAt (hA.mem_nhds hx)).differentiableAt (by simp)
  have hvt : DifferentiableAt ℝ (v t) (γ x t) :=
    (hv t ht _ (hstay x hx t ht)).differentiableAt (hV.mem_nhds (hstay x hx t ht))
  have hd := ((hslice.contDiffAt (hI.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
  apply hd.congr_deriv
  rw [← derivWithin_of_isOpen hI ht, ← hcomm, he.fderiv_eq]
  exact fderiv_comp x hvt hy

/-- The actual spatial derivative of a smooth ODE solution with identity
initial data is invertible at every point of the entire controlled interval.
The solution's joint smoothness is derived from its actual ODE and initial data. -/
theorem isInvertible_fderiv_solution {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {A : Set X} {I J : Set ℝ} {V : Set X}
    (hA : IsOpen A) (hI : IsOpen I) (hIconv : Convex ℝ I) (hzero : (0 : ℝ) ∈ I)
    (hJ : IsOpen J) (hV : IsOpen V) (hIJ : I ⊆ J)
    {v : ℝ → X → X} (hv : ContDiffOn ℝ ∞ (Function.uncurry v) (J ×ˢ V))
    {γ : X → ℝ → X} (hinit : ∀ x ∈ A, γ x 0 = x)
    (hγ : ∀ x ∈ A, ∀ t ∈ I, HasDerivAt (γ x) (v t (γ x t)) t)
    (hstay : ∀ x ∈ A, ∀ t ∈ I, γ x t ∈ V)
    {x : X} (hx : x ∈ A) {t : ℝ} (ht : t ∈ I) :
    (fderiv ℝ (fun y => γ y t) x).IsInvertible := by
  have hs : ContDiffOn ℝ ∞ (fun q : ℝ × X => γ q.2 q.1) (I ×ˢ A) :=
    contDiffOn_solution (γ := fun _ : Unit => γ) hA hI hIconv hzero hJ hV hIJ
      (fun _ => hv) (fun _ => contDiffOn_id) (fun _ => hinit) (fun _ => hγ)
      (fun _ => hstay) ()
  have hvs (s : ℝ) (hs : s ∈ I) : DifferentiableOn ℝ (v s) V :=
    (hv.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ hy => ⟨hIJ hs, hy⟩)).differentiableOn (by simp)
  have hW (s : ℝ) (hsI : s ∈ I) :=
    (hasDerivAt_fderiv_solution hI hA hV hvs hs hγ hstay hx hsI).hasDerivWithinAt (s := I)
  have hpartial := DifferentialGeometry.Analysis.ODE.continuousOn_partialFDeriv_uncurry
    (hv.of_le (by simp) : ContDiffOn ℝ 1 (Function.uncurry v) (J ×ˢ V)) hJ hV
  have hc : ContinuousOn (fun s => fderiv ℝ (v s) (γ x s)) I :=
    hpartial.comp (continuousOn_id.prodMk (fun s hs =>
      (hγ x hx s hs).continuousAt.continuousWithinAt))
      (fun s hs => ⟨hIJ hs, hstay x hx s hs⟩)
  have hW₀ : fderiv ℝ (fun y => γ y 0) x = ContinuousLinearMap.id ℝ X := by
    have he : (fun y => γ y 0) =ᶠ[𝓝 x] id :=
      Filter.eventuallyEq_of_mem (hA.mem_nhds hx) hinit
    rw [he.fderiv_eq, fderiv_id]
  have hi : (fderiv ℝ (fun y => γ y 0) x).IsInvertible := by
    rw [hW₀]
    exact ⟨ContinuousLinearEquiv.refl ℝ X, rfl⟩
  exact ContinuousLinearMap.isInvertible_of_hasDerivWithinAt_eq_comp
    hIconv.ordConnected hc hW hzero ht hi

end ParametricODE
