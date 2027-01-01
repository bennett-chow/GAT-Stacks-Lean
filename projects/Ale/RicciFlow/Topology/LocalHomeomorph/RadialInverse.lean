/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.LocalHomeomorph.CompactLift
import Mathlib.Analysis.Normed.Module.Basic

/-! # A global inverse from compactly trapped radial lifts

Global coordinates on the target provide one continuous family of radial paths.
The compact-fence continuation theorem constructs their lifts. Joint continuity
of actual local-homeomorphism lifts gives a global section; connectedness of the
source and uniqueness of lifts turn that section into the actual inverse.
-/

noncomputable section
open Function Set Topology unitInterval
namespace IsLocalHomeomorph
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [FirstCountableTopology X] [T2Space X] [T2Space Y] [PreconnectedSpace X]
  {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- Compact trapping of partial lifts of the actual coordinate radial paths
makes a local homeomorphism a global homeomorphism. Neither a global section,
surjectivity, injectivity, nor a lift of any full path is assumed. -/
theorem exists_homeomorph_of_radial_compact (F : X → Y) (hF : IsLocalHomeomorph F)
    (c : Q ≃ₜ Y) (x₀ : X) (hc : c 0 = F x₀)
    (hfence : ∀ y : Y, ∃ K : Set X, IsCompact K ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ η : ℝ → X,
        ContinuousOn η (Icc 0 t) → η 0 = x₀ →
        EqOn (F ∘ η) (fun s : ℝ => c (s • c.symm y)) (Icc 0 t) → η t ∈ K) :
    ∃ e : X ≃ₜ Y, (e : X → Y) = F := by
  have hlift (y : Y) : ∃ η : ℝ → X, ContinuousOn η (Icc 0 1) ∧ η 0 = x₀ ∧
      EqOn (F ∘ η) (fun s : ℝ => c (s • c.symm y)) (Icc 0 1) := by
    obtain ⟨K, hK, htrap⟩ := hfence y
    apply hF.exists_liftOn_of_compact (by norm_num)
      (c.continuous.comp (continuous_id.smul continuous_const)).continuousOn _ hK htrap
    change F x₀ = c ((0 : ℝ) • c.symm y)
    simpa only [zero_smul] using hc.symm
  choose η hη using hlift
  let H : C(unitInterval × Y, Y) := ⟨fun p => c ((p.1 : ℝ) • c.symm p.2),
    c.continuous.comp ((continuous_subtype_val.comp continuous_fst).smul
      (c.symm.continuous.comp continuous_snd))⟩
  let g : unitInterval × Y → X := fun p => η p.2 (p.1 : ℝ)
  have hglift : F ∘ g = H := by
    funext p
    exact (hη p.2).2.2 p.1.property
  have hgzero : Continuous (fun y : Y => g (0, y)) := by
    have heq : (fun y : Y => g (0, y)) = fun _ => x₀ :=
      funext fun y => (hη y).2.1
    rw [heq]
    exact continuous_const
  have hgpath (y : Y) : Continuous (fun t : unitInterval => g (t, y)) :=
    continuousOn_iff_continuous_domRestrict.mp (hη y).1
  have hg : Continuous g :=
    hF.continuous_lift (T2Space.isSeparatedMap F) H hglift hgzero hgpath
  let S : Y → X := fun y => g (1, y)
  have hS : Continuous S := hg.comp (continuous_const.prodMk continuous_id)
  have hFS : Function.RightInverse S F := by
    intro y
    have h := congrFun hglift (1, y)
    change F (S y) = c ((1 : ℝ) • c.symm y) at h
    simpa only [one_smul, c.apply_symm_apply] using h
  have hcomp : F ∘ id = F ∘ (S ∘ F) := by
    funext x
    exact (hFS (F x)).symm
  have heq : id = S ∘ F :=
    (T2Space.isSeparatedMap F).eq_of_comp_eq hF.isLocallyInjective continuous_id
      (hS.comp hF.continuous) hcomp (S (F x₀)) (by
        change S (F x₀) = S (F (S (F x₀)))
        rw [hFS])
  refine ⟨{ toEquiv := ⟨F, S, fun x => (congrFun heq x).symm, hFS⟩
            continuous_toFun := hF.continuous
            continuous_invFun := hS }, rfl⟩

end IsLocalHomeomorph
