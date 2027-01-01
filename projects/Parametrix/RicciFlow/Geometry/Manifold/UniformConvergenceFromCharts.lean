/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Basic
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-! # Uniform convergence from the same covering coordinate maps -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology
namespace RicciFlow.Geometry.Manifold
open DifferentialGeometry.CheegerGromovCompactness
variable {M E F κ : Type*} [TopologicalSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Canonical compact smooth convergence on an open coordinate domain implies
local uniform convergence of the same original sequence there. -/
theorem tendstoLocallyUniformlyOn_of_mapCInf {U : Set E} (hU : IsOpen U)
    {f : ℕ → E → F} {g : E → F} (h : MapCInfConvergenceOnCompacts U f g) :
    TendstoLocallyUniformlyOn f g atTop U := by
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mpr
  intro K hKU hK
  exact tendstoUniformlyOn_of_cPConvergence (h K hK hKU 0)

variable {A B : Type*} [TopologicalSpace A] [UniformSpace B]

/-- Local uniform convergence in a genuine covering family of coordinates
passes to the original space, with the same sequence and same limit. -/
theorem tendstoLocallyUniformlyOn_of_chart_cover
    (S : Set M) (chart : κ → OpenPartialHomeomorph M A) (V : κ → Set A)
    (hV : ∀ i, IsOpen (V i))
    (hcover : ∀ x ∈ S, ∃ i, x ∈ (chart i).source ∧ chart i x ∈ V i)
    (f : ℕ → M → B) (g : M → B)
    (hconv : ∀ i, TendstoLocallyUniformlyOn
      (fun n y => f n ((chart i).symm y)) (fun y => g ((chart i).symm y)) atTop (V i)) :
    TendstoLocallyUniformlyOn f g atTop S := by
  let U := fun i => (chart i).source ∩ chart i ⁻¹' V i
  have hU (i : κ) : IsOpen (U i) :=
    (chart i).continuousOn.isOpen_inter_preimage (chart i).open_source (hV i)
  have hc (i : κ) : TendstoLocallyUniformlyOn f g atTop (U i) := by
    have hh := (hconv i).comp (t := U i) (chart i) (fun _ hx => hx.2)
      ((chart i).continuousOn.mono (fun _ hx => hx.1))
    have hs := hh.congr (fun n x hx => congrArg (f n) ((chart i).left_inv hx.1))
    exact hs.congr_right (fun x hx => congrArg g ((chart i).left_inv hx.1))
  exact (tendstoLocallyUniformlyOn_iUnion hU hc).mono (fun x hx => by
    obtain ⟨i, hi, hVi⟩ := hcover x hx
    exact mem_iUnion.mpr ⟨i, hi, hVi⟩)

end RicciFlow.Geometry.Manifold
