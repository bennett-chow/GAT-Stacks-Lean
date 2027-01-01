/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.UnmarkedGraphs

/-! # Pullback of spatial jets to the compressed graph parameter

The Jacobian in each slot includes the fixed angular ball parametrization
as well as the genuinely moving level graph.
-/
open Set Filter
open scoped ContDiff Topology
open DifferentialGeometry.CheegerGromovCompactness
noncomputable section
namespace BryantBlueprint.SphericalEnd

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Smoothly converging immersions into a common regular patch pull back
smoothly converging bilinear fields to smoothly converging bilinear fields. -/
theorem mapCInf_pullback_forms {D : Set E} (hD : IsOpen D)
    (j : ℕ → P → E) (l : P → E) (hj : MapCInfConvergenceOnCompacts univ j l)
    (hcj : ∀ n, ContDiff ℝ ∞ (j n)) (hcl : ContDiff ℝ ∞ l)
    (hjm : ∀ n x, j n x ∈ D) (hlm : ∀ x, l x ∈ D)
    (A : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ) (B : E → E →L[ℝ] E →L[ℝ] ℝ)
    (h : MapCInfConvergenceOnCompacts D A B) (ha : ∀ n, ContDiffOn ℝ ∞ (A n) D)
    (hb : ContDiffOn ℝ ∞ B D) :
    MapCInfConvergenceOnCompacts univ
      (fun n x => pullbackForm (A n (j n x), fderiv ℝ (j n) x))
      (fun x => pullbackForm (B (l x), fderiv ℝ l x)) := by
  let fs := fun n => A n ∘ j n
  let f := B ∘ l
  have hcs (n : ℕ) : ContDiffOn ℝ ∞ (fs n) univ :=
    (ha n).comp (hcj n).contDiffOn (fun x _ => hjm n x)
  have hc : ContDiffOn ℝ ∞ f univ := hb.comp hcl.contDiffOn (fun x _ => hlm x)
  have hf : MapCInfConvergenceOnCompacts univ fs f :=
    MapCInfConvergenceOnCompacts.comp_of_finiteDimensional isOpen_univ hD hj h
      (fun n => (hcj n).contDiffOn) hcl.contDiffOn ha hb (fun x _ => hlm x) (fun n x _ => hjm n x)
  have hd := MapCInfConvergenceOnCompacts.fderivOn isOpen_univ hj
    (fun n => (hcj n).contDiffOn) hcl.contDiffOn
  have hds (n : ℕ) := ((hcj n).fderiv_right (m := ∞) le_rfl).contDiffOn (s := univ)
  have hd₀ := (hcl.fderiv_right (m := ∞) le_rfl).contDiffOn (s := univ)
  have hpair := mapCInfConvergence_prodMk isOpen_univ hf hd hcs hc hds hd₀
  exact MapCInfConvergenceOnCompacts.comp_of_finiteDimensional isOpen_univ isOpen_univ hpair
    (mapCInfConvergence_const pullbackForm) (fun n => (hcs n).prodMk (hds n)) (hc.prodMk hd₀)
    (fun _ => pullbackForm.contDiff.contDiffOn) pullbackForm.contDiff.contDiffOn
    (mapsTo_univ _ _) (fun _ => mapsTo_univ _ _)

omit [FiniteDimensional ℝ P] in
/-- Read a scalar component of a smoothly converging bilinear field. -/
theorem mapCInf_forms_apply {U : Set P} (hU : IsOpen U)
    (A : ℕ → P → E →L[ℝ] E →L[ℝ] ℝ) (B : P → E →L[ℝ] E →L[ℝ] ℝ)
    (h : MapCInfConvergenceOnCompacts U A B) (ha : ∀ n, ContDiffOn ℝ ∞ (A n) U)
    (hb : ContDiffOn ℝ ∞ B U) (v w : E) :
    MapCInfConvergenceOnCompacts U (fun n x => A n x v w) (fun x => B x v w) := by
  let read : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ w).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v)
  exact MapCInfConvergenceOnCompacts.comp_of_finiteDimensional (B := A) (Binf := B)
    (A := fun _ => ⇑read) (Ainf := ⇑read) hU isOpen_univ h (mapCInfConvergence_const ⇑read)
    ha hb (fun _ => read.contDiff.contDiffOn) read.contDiff.contDiffOn (mapsTo_univ _ _)
    (fun _ => mapsTo_univ _ _)

namespace CenteredCylindricalGraphs
variable {D : Set (P × ℝ)} {F : ℕ → P × ℝ → ℝ} (G : CenteredCylindricalGraphs F D)

/-- Compress all projected graph parameters by the same smooth map. -/
theorem compressed_graph_convergence (b : P → P) (hb : ContDiff ℝ ∞ b)
    (him : ∀ x, b x ∈ G.angular) :
    MapCInfConvergenceOnCompacts univ (fun n x => G.graph n (b x)) (fun x => (b x, (0 : ℝ))) :=
  MapCInfConvergenceOnCompacts.comp_of_finiteDimensional
    (B := fun _ => b) (Binf := b) (A := G.graph) (Ainf := fun p => (p, (0 : ℝ)))
    isOpen_univ G.open_angular (mapCInfConvergence_const b) G.graph_convergence
    (fun _ => hb.contDiffOn) hb.contDiffOn
    G.graph_smooth (contDiffOn_id.prodMk contDiffOn_const) (fun x _ => him x) (fun _ x _ => him x)

omit [FiniteDimensional ℝ P] in
theorem compressed_graph_smooth (b : P → P) (hb : ContDiff ℝ ∞ b)
    (him : ∀ x, b x ∈ G.angular) (n : ℕ) : ContDiff ℝ ∞ (fun x => G.graph n (b x)) := by
  apply contDiffOn_univ.mp
  exact (G.graph_smooth n).comp hb.contDiffOn (fun x _ => him x)

end CenteredCylindricalGraphs
end BryantBlueprint.SphericalEnd
