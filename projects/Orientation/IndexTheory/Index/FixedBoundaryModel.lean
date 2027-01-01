import IndexTheory.Index.FixedFiniteDimensionalModel
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.FixedBoundaryModel
open Set Topology
open scoped ContDiff
variable {X Y X' Y' : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup X'] [NormedSpace ℝ X']
  [NormedAddCommGroup Y'] [NormedSpace ℝ Y']

/-- The original closed halfspace, with its inherited subtype topology. -/
abbrev Halfspace (X : Type*) := {p : X × ℝ // 0≤p.2}

/-- Change only the tangential coordinates. The signed radial coordinate is
literally unchanged; the original maximum product norm is not replaced. -/
def ambientCoordinates (c : X ≃L[ℝ] X') : (X × ℝ) ≃L[ℝ] (X' × ℝ) :=
  c.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)

@[simp] theorem ambientCoordinates_apply (c : X ≃L[ℝ] X') (p : X × ℝ) :
    ambientCoordinates c p=(c p.1,p.2) := rfl

@[simp] theorem ambientCoordinates_symm_apply (c : X ≃L[ℝ] X') (p : X' × ℝ) :
    (ambientCoordinates c).symm p=(c.symm p.1,p.2) := rfl

/-- The actual halfspaces are homeomorphic by the restriction of a bounded
linear ambient coordinate change, retaining their original relative topologies. -/
def halfspaceCoordinates (c : X ≃L[ℝ] X') : Halfspace X ≃ₜ Halfspace X' :=
  (ambientCoordinates c).toHomeomorph.subtype (fun _ => Iff.rfl)

@[simp] theorem halfspaceCoordinates_val (c : X ≃L[ℝ] X') (p : Halfspace X) :
    (halfspaceCoordinates c p).val=(c p.val.1,p.val.2) := rfl

@[simp] theorem halfspaceCoordinates_symm_val (c : X ≃L[ℝ] X') (p : Halfspace X') :
    ((halfspaceCoordinates c).symm p).val=(c.symm p.val.1,p.val.2) := rfl

/-- Transport a genuine quotient chart to the common boundary model. -/
def transportChart {Q : Type*} [TopologicalSpace Q] (c : X ≃L[ℝ] X')
    (q : OpenPartialHomeomorph Q (Halfspace X)) : OpenPartialHomeomorph Q (Halfspace X') :=
  q.transHomeomorph (halfspaceCoordinates c)

@[simp] theorem transportChart_source {Q : Type*} [TopologicalSpace Q] (c : X ≃L[ℝ] X')
    (q : OpenPartialHomeomorph Q (Halfspace X)) : (transportChart c q).source=q.source := rfl

@[simp] theorem transportChart_target {Q : Type*} [TopologicalSpace Q] (c : X ≃L[ℝ] X')
    (q : OpenPartialHomeomorph Q (Halfspace X)) :
    (transportChart c q).target=(halfspaceCoordinates c).symm ⁻¹' q.target := rfl

@[simp] theorem transportChart_apply {Q : Type*} [TopologicalSpace Q] (c : X ≃L[ℝ] X')
    (q : OpenPartialHomeomorph Q (Halfspace X)) (x : Q) :
    (transportChart c q x).val=(c (q x).val.1,(q x).val.2) := rfl

@[simp] theorem transportChart_symm_apply {Q : Type*} [TopologicalSpace Q] (c : X ≃L[ℝ] X')
    (q : OpenPartialHomeomorph Q (Halfspace X)) (v : Halfspace X') :
    (transportChart c q).symm v=q.symm ((halfspaceCoordinates c).symm v) := rfl

/-- The actual boundary center retains signed radial coordinate zero. -/
theorem transportChart_boundary_center {Q : Type*} [TopologicalSpace Q] (c : X ≃L[ℝ] X')
    (q : OpenPartialHomeomorph Q (Halfspace X)) (x : Q) (v : X)
    (h : (q x).val=(v,0)) : (transportChart c q x).val=(c v,0) := by
  rw [transportChart_apply,h]

/-- Ambient smooth overlap changes remain smooth after the tangential model
transport. The smooth original overlap remains an explicit mathematical premise. -/
theorem conjugate_smooth (c : X ≃L[ℝ] X') (d : Y ≃L[ℝ] Y')
    (t : OpenPartialHomeomorph (X × ℝ) (Y × ℝ))
    (ht : ContDiffOn ℝ ∞ t t.source) (hti : ContDiffOn ℝ ∞ t.symm t.target) :
    ContDiffOn ℝ ∞ (FixedFiniteDimensionalModel.conjugate
      (ambientCoordinates c) (ambientCoordinates d) t)
      (FixedFiniteDimensionalModel.conjugate (ambientCoordinates c) (ambientCoordinates d) t).source ∧
    ContDiffOn ℝ ∞ (FixedFiniteDimensionalModel.conjugate
      (ambientCoordinates c) (ambientCoordinates d) t).symm
      (FixedFiniteDimensionalModel.conjugate (ambientCoordinates c) (ambientCoordinates d) t).target :=
  FixedFiniteDimensionalModel.conjugate_smooth _ _ t ht hti

/-- An actual overlap preserving signed radius still preserves it in the
common boundary model. Consequently nonnegative radius is preserved exactly. -/
theorem conjugate_preserves_radius (c : X ≃L[ℝ] X') (d : Y ≃L[ℝ] Y')
    (t : OpenPartialHomeomorph (X × ℝ) (Y × ℝ))
    (ht : ∀ p ∈ t.source, (t p).2=p.2) {p : X' × ℝ}
    (hp : p ∈ (FixedFiniteDimensionalModel.conjugate
      (ambientCoordinates c) (ambientCoordinates d) t).source) :
    (FixedFiniteDimensionalModel.conjugate (ambientCoordinates c) (ambientCoordinates d) t p).2=p.2 := by
  exact ht _ hp

end IndexTheory.Index.FixedBoundaryModel
#lint- only unusedArguments simpNF synTaut
