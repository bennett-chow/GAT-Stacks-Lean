import IndexTheory.Index.RetainedHalfspaceAtlas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.PositiveHalfspaceChart
open Set Topology
open scoped ContDiff
open FixedBoundaryModel
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Smooth interior reparametrization into the positive part of the SAME
halfspace model. This changes model coordinates only, not any original point. -/
def ambientExp (p : X × ℝ) : X × ℝ := (p.1,Real.exp p.2)

def ambientLog (p : X × ℝ) : X × ℝ := (p.1,Real.log p.2)

def chart : OpenPartialHomeomorph (X × ℝ) (Halfspace X) where
  toFun p := ⟨ambientExp p,(Real.exp_pos _).le⟩
  invFun p := ambientLog p.val
  source := univ
  target := {p | 0<p.val.2}
  map_source' _ _ := Real.exp_pos _
  map_target' _ _ := mem_univ _
  left_inv' p _ := Prod.ext rfl (Real.log_exp p.2)
  right_inv' p hp := Subtype.ext (Prod.ext rfl (Real.exp_log hp))
  open_source := isOpen_univ
  open_target := isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)
  continuousOn_toFun := ((continuous_fst.prodMk (Real.continuous_exp.comp continuous_snd)).subtype_mk _).continuousOn
  continuousOn_invFun := by
    intro p hp
    have hv : ContinuousAt (fun q : Halfspace X => q.val) p := continuous_subtype_val.continuousAt
    have hl : ContinuousAt (fun q : Halfspace X => Real.log q.val.2) p :=
      (Real.continuousAt_log (ne_of_gt hp)).comp (f := fun q : Halfspace X => q.val.2) hv.snd
    exact (hv.fst.prodMk hl).continuousWithinAt

theorem ambientExp_smooth : ContDiff ℝ ∞ (ambientExp : X × ℝ → X × ℝ) :=
  contDiff_fst.prodMk (Real.contDiff_exp.comp contDiff_snd)

theorem ambientLog_smooth : ContDiffOn ℝ ∞ (ambientLog : X × ℝ → X × ℝ) {p | 0<p.2} := by
  intro p hp
  exact (contDiffAt_fst.prodMk ((Real.contDiffAt_log.mpr (ne_of_gt hp)).comp p contDiffAt_snd)).contDiffWithinAt

omit [NormedSpace ℝ X] in
@[simp] theorem chart_source : (chart (X:=X)).source=univ := rfl

omit [NormedSpace ℝ X] in
@[simp] theorem chart_target : (chart (X:=X)).target={p | 0<p.val.2} := rfl

omit [NormedSpace ℝ X] in
@[simp] theorem chart_apply_val (p : X × ℝ) : (chart p).val=ambientExp p := rfl

omit [NormedSpace ℝ X] in
@[simp] theorem chart_symm_apply (p : Halfspace X) : chart.symm p=ambientLog p.val := rfl

/-- Postcomposing an actual interior chart preserves its entire original
source and represents it in the strictly positive part of the common model. -/
def interiorChart {Q : Type*} [TopologicalSpace Q]
    (e : OpenPartialHomeomorph Q (X × ℝ)) : OpenPartialHomeomorph Q (Halfspace X) := e.trans chart

omit [NormedSpace ℝ X] in
@[simp] theorem interiorChart_source {Q : Type*} [TopologicalSpace Q]
    (e : OpenPartialHomeomorph Q (X × ℝ)) : (interiorChart e).source=e.source := by
  simp [interiorChart]

omit [NormedSpace ℝ X] in
theorem interiorChart_target_positive {Q : Type*} [TopologicalSpace Q]
    (e : OpenPartialHomeomorph Q (X × ℝ)) {p : Halfspace X}
    (hp : p ∈ (interiorChart e).target) : 0<p.val.2 := hp.1

end IndexTheory.Index.PositiveHalfspaceChart
#lint- only unusedArguments simpNF synTaut
