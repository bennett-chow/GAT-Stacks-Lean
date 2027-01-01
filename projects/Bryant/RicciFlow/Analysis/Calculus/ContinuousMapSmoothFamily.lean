/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.ContinuousMapFrechet

/-!
# Smooth compact families in the actual supremum norm

Smooth pointwise slices and jointly continuous actual spatial jets imply
smoothness into the original compact continuous-map Banach space. The compact
parameter needs only a topology; no derivatives in that parameter are assumed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ContinuousMap
universe uP uE uF
variable {P : Type uP} {E : Type uE} {F : Type uF} [TopologicalSpace P] [CompactSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem exists_derivative_family
    {U : Set E} (hU : IsOpen U) (f : E → C(P, F))
    (hs : ∀ p, ContDiffOn ℝ ∞ (fun x => f x p) U)
    (hc : ∀ m : ℕ, ContinuousOn
      (fun q : E × P => iteratedFDeriv ℝ m (fun x => f x q.2) q.1) (U ×ˢ univ)) :
    ∃ g : E → C(P, E →L[ℝ] F),
      (∀ p, ContDiffOn ℝ ∞ (fun x => g x p) U) ∧
      (∀ m : ℕ, ContinuousOn
        (fun q : E × P => iteratedFDeriv ℝ m (fun x => g x q.2) q.1) (U ×ˢ univ)) ∧
      ∀ x ∈ U, HasFDerivAt f (flipLinear (g x)) x := by
  classical
  have hdc : ContinuousOn (fun q : E × P => fderiv ℝ (fun x => f x q.2) q.1)
      (U ×ˢ univ) := by
    have hh := (continuousMultilinearCurryFin1 ℝ E F).continuous.comp_continuousOn (hc 1)
    apply hh.congr
    intro q _
    ext v
    exact (iteratedFDeriv_one_apply (fun _ => v)).symm
  have hslice (x : E) (hx : x ∈ U) :
      Continuous (fun p => fderiv ℝ (fun y => f y p) x) :=
    hdc.comp_continuous (f := fun p : P => (x, p)) (continuous_const.prodMk continuous_id)
      (fun _ => ⟨hx, mem_univ _⟩)
  let g : E → C(P, E →L[ℝ] F) := fun x =>
    if hx : x ∈ U then ⟨fun p => fderiv ℝ (fun y => f y p) x, hslice x hx⟩ else 0
  have he (x : E) (hx : x ∈ U) (p : P) : g x p = fderiv ℝ (fun y => f y p) x := by
    simp only [g, dite_eq_left hx, ContinuousMap.coe_mk]
  have hg : ContinuousOn g U := by
    apply continuousOn_of_continuousOn_uncurry g
    exact hdc.congr (fun q hq => he q.1 hq.1 q.2)
  have hgs (p : P) : ContDiffOn ℝ ∞ (fun x => g x p) U :=
    ((hs p).fderiv_of_isOpen hU (m := ∞) (by simp)).congr (fun x hx => he x hx p)
  have hgc (m : ℕ) : ContinuousOn
      (fun q : E × P => iteratedFDeriv ℝ m (fun x => g x q.2) q.1) (U ×ˢ univ) := by
    have hh := (continuousMultilinearCurryRightEquiv' ℝ m E F).continuous.comp_continuousOn
      (hc (m + 1))
    apply hh.congr
    intro q hq
    have heq : (fun x => g x q.2) =ᶠ[𝓝 q.1] fderiv ℝ (fun x => f x q.2) :=
      Filter.eventually_of_mem (hU.mem_nhds hq.1) (fun x hx => he x hx q.2)
    dsimp only [Function.comp_apply]
    rw [(heq.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_succ_eq_comp_right]
    exact (LinearIsometryEquiv.apply_symm_apply _ _).symm
  have hd (x : E) (hx : x ∈ U) : HasFDerivAt f (flipLinear (g x)) x := by
    apply hasFDerivAt_of_hasFDerivAt_apply (hg.continuousAt (hU.mem_nhds hx))
    filter_upwards [hU.mem_nhds hx] with y hy
    intro p
    rw [he y hy p]
    exact (((hs p).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  exact ⟨g, hgs, hgc, hd⟩

private theorem contDiffOn_nat_aux (n : ℕ)
    {F : Type (max uE uF)} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (hU : IsOpen U) (f : E → C(P, F))
    (hs : ∀ p, ContDiffOn ℝ ∞ (fun x => f x p) U)
    (hc : ∀ m : ℕ, ContinuousOn
      (fun q : E × P => iteratedFDeriv ℝ m (fun x => f x q.2) q.1) (U ×ˢ univ)) :
    ContDiffOn ℝ n f U := by
  induction n generalizing F with
  | zero =>
    apply contDiffOn_zero.mpr
    apply continuousOn_of_continuousOn_uncurry f
    have hh := (continuousMultilinearCurryFin0 ℝ E F).continuous.comp_continuousOn (hc 0)
    exact hh.congr (fun q _ => rfl)
  | succ n ih =>
    obtain ⟨g, hgs, hgc, hd⟩ := exists_derivative_family hU f hs hc
    have hgd := ih g hgs hgc
    rw [Nat.cast_succ, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hU.uniqueDiffOn]
    refine ⟨by simp, fun x => flipLinear (g x), ?_, fun x hx => (hd x hx).hasFDerivWithinAt⟩
    exact (flipLinearCLM (P := P) (E := E) (F := F)).contDiff.comp_contDiffOn hgd

/-- The actual compact continuous family is smooth in the supremum norm
when every pointwise spatial order is smooth and its actual jets are jointly
continuous with the compact parameter. -/
theorem contDiffOn_infty_of_continuous_jets_apply
    {U : Set E} (hU : IsOpen U) (f : E → C(P, F))
    (hs : ∀ p, ContDiffOn ℝ ∞ (fun x => f x p) U)
    (hc : ∀ m : ℕ, ContinuousOn
      (fun q : E × P => iteratedFDeriv ℝ m (fun x => f x q.2) q.1) (U ×ˢ univ)) :
    ContDiffOn ℝ ∞ f U := by
  obtain ⟨g, hgs, hgc, hd⟩ := exists_derivative_family hU f hs hc
  have hg : ContDiffOn ℝ ∞ g U := by
    rw [contDiffOn_infty]
    exact fun n => contDiffOn_nat_aux n hU g hgs hgc
  rw [contDiffOn_infty_iff_fderiv_of_isOpen hU]
  refine ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt, ?_⟩
  apply ((flipLinearCLM (P := P) (E := E) (F := F)).contDiff.comp_contDiffOn hg).congr
  intro x hx
  exact (hd x hx).fderiv

/-- Smooth compact pointwise families retain every finite order in the
actual supremum norm; this statement is polymorphic in all three universes. -/
theorem contDiffOn_nat_of_continuous_jets_apply (n : ℕ)
    {U : Set E} (hU : IsOpen U) (f : E → C(P, F))
    (hs : ∀ p, ContDiffOn ℝ ∞ (fun x => f x p) U)
    (hc : ∀ m : ℕ, ContinuousOn
      (fun q : E × P => iteratedFDeriv ℝ m (fun x => f x q.2) q.1) (U ×ˢ univ)) :
    ContDiffOn ℝ n f U :=
  (contDiffOn_infty_of_continuous_jets_apply hU f hs hc).of_le (by simp)

end ContinuousMap
