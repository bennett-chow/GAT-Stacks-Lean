import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.PartialHomeomorph.Defs
import Mathlib.Tactic
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.FixedFiniteDimensionalModel
open Set Topology
open scoped ContDiff

variable {X Y X' Y' : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup X'] [NormedSpace ℝ X']
  [NormedAddCommGroup Y'] [NormedSpace ℝ Y']

/-- A finite-dimensional inherited normed space has bounded linear coordinates
in the prescribed Euclidean model. The source norm is retained unchanged. -/
def coordinates [FiniteDimensional ℝ X] (n : ℕ) (hn : Module.finrank ℝ X=n) :
    X ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ContinuousLinearEquiv.ofFinrankEq (hn.trans (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm)

/-- The actual integer index-dimension identity determines the model dimension;
no independently chosen nonnegative index is assumed. -/
def coordinatesOfIndex [FiniteDimensional ℝ X] (k : ℤ)
    (hk : (Module.finrank ℝ X : ℤ)=2*k-1) :
    X ≃L[ℝ] EuclideanSpace ℝ (Fin (2*k-1).toNat) :=
  coordinates (2*k-1).toNat (by rw [← hk,Int.toNat_natCast])

/-- Exact model domain: inverse coordinate image of the original open domain. -/
def modelDomain (c : X ≃L[ℝ] X') (U : Set X) : Set X' := c.symm ⁻¹' U

theorem isOpen_modelDomain (c : X ≃L[ℝ] X') {U : Set X} (hU : IsOpen U) :
    IsOpen (modelDomain c U) := hU.preimage c.symm.continuous

/-- The original parameter-domain subtype and its Euclidean coordinate domain
are homeomorphic with their inherited topologies and exact point maps. -/
def domainHomeomorph (c : X ≃L[ℝ] X') (U : Set X) : U ≃ₜ modelDomain c U :=
  c.toHomeomorph.subtype (fun x => by
    change x ∈ U ↔ c.symm (c x) ∈ U
    rw [c.symm_apply_apply])

/-- Conjugate the genuine coordinate change by two bounded linear model maps.
Its source and target are exactly the transported original overlap domains. -/
def conjugate (c : X ≃L[ℝ] X') (d : Y ≃L[ℝ] Y')
    (t : OpenPartialHomeomorph X Y) : OpenPartialHomeomorph X' Y' where
  toFun x := d (t (c.symm x))
  invFun y := c (t.symm (d.symm y))
  source := modelDomain c t.source
  target := modelDomain d t.target
  map_source' x hx := by
    change d.symm (d (t (c.symm x))) ∈ t.target
    rw [d.symm_apply_apply]
    exact t.map_source hx
  map_target' y hy := by
    change c.symm (c (t.symm (d.symm y))) ∈ t.source
    rw [c.symm_apply_apply]
    exact t.map_target hy
  left_inv' x hx := by
    rw [d.symm_apply_apply,t.left_inv hx,c.apply_symm_apply]
  right_inv' y hy := by
    rw [c.symm_apply_apply,t.right_inv hy,d.apply_symm_apply]
  open_source := isOpen_modelDomain c t.open_source
  open_target := isOpen_modelDomain d t.open_target
  continuousOn_toFun := d.continuous.comp_continuousOn
    (t.continuousOn.comp c.symm.continuous.continuousOn (fun _ hx => hx))
  continuousOn_invFun := c.continuous.comp_continuousOn
    (t.symm.continuousOn.comp d.symm.continuous.continuousOn (fun _ hy => hy))

/-- Both directions of a smooth inherited-kernel transition remain smooth in
fixed Euclidean coordinates; no quotient smooth structure is presumed. -/
theorem conjugate_smooth (c : X ≃L[ℝ] X') (d : Y ≃L[ℝ] Y')
    (t : OpenPartialHomeomorph X Y)
    (ht : ContDiffOn ℝ ∞ t t.source) (hti : ContDiffOn ℝ ∞ t.symm t.target) :
    ContDiffOn ℝ ∞ (conjugate c d t) (conjugate c d t).source ∧
      ContDiffOn ℝ ∞ (conjugate c d t).symm (conjugate c d t).target :=
  ⟨d.contDiff.comp_contDiffOn (ht.comp c.symm.contDiff.contDiffOn (fun _ hx => hx)),
    c.contDiff.comp_contDiffOn (hti.comp d.symm.contDiff.contDiffOn (fun _ hy => hy))⟩

/-- Ambient representatives are unchanged by the model-coordinate transport. -/
theorem conjugate_representation {A : Type*} (c : X ≃L[ℝ] X') (d : Y ≃L[ℝ] Y')
    (t : OpenPartialHomeomorph X Y) (p : X → A) (q : Y → A) (N : A → A)
    (h : ∀ x ∈ t.source, q (t x)=N (p x)) {v : X'}
    (hv : v ∈ (conjugate c d t).source) :
    q (d.symm ((conjugate c d t) v))=N (p (c.symm v)) := by
  change q (d.symm (d (t (c.symm v))))=_
  rw [d.symm_apply_apply]
  exact h _ hv

end IndexTheory.Index.FixedFiniteDimensionalModel
#lint- only unusedArguments simpNF synTaut
