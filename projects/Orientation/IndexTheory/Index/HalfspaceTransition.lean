import IndexTheory.Index.FixedBoundaryModel
import IndexTheory.Index.RadiusPhaseTransition

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.HalfspaceTransition
open Set Topology
open scoped ContDiff
open FixedBoundaryModel
variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]

/-- Restrict an actual ambient coordinate change preserving signed radius to
closed halfspaces, with the inherited relative topology and exact full overlap. -/
def restrict (t : OpenPartialHomeomorph (X × ℝ) (Y × ℝ))
    (ht : ∀ p, (t p).2=p.2) (hti : ∀ q, (t.symm q).2=q.2) :
    OpenPartialHomeomorph (Halfspace X) (Halfspace Y) where
  toFun p := ⟨t p.val,by rw [ht];exact p.property⟩
  invFun q := ⟨t.symm q.val,by rw [hti];exact q.property⟩
  source := Subtype.val ⁻¹' t.source
  target := Subtype.val ⁻¹' t.target
  map_source' := fun _ hp => t.map_source hp
  map_target' := fun _ hq => t.map_target hq
  left_inv' := fun _ hp => Subtype.ext (t.left_inv hp)
  right_inv' := fun _ hq => Subtype.ext (t.right_inv hq)
  open_source := t.open_source.preimage continuous_subtype_val
  open_target := t.open_target.preimage continuous_subtype_val
  continuousOn_toFun := fun p hp => tendsto_subtype_rng.mpr
    ((t.continuousOn.comp continuous_subtype_val.continuousOn (fun _ h => h)) p hp)
  continuousOn_invFun := fun q hq => tendsto_subtype_rng.mpr
    ((t.symm.continuousOn.comp continuous_subtype_val.continuousOn (fun _ h => h)) q hq)

@[simp] theorem restrict_val (t : OpenPartialHomeomorph (X × ℝ) (Y × ℝ))
    (ht : ∀ p, (t p).2=p.2) (hti : ∀ q, (t.symm q).2=q.2) (p : Halfspace X) :
    (restrict t ht hti p).val=t p.val := rfl

@[simp] theorem restrict_source (t : OpenPartialHomeomorph (X × ℝ) (Y × ℝ))
    (ht : ∀ p, (t p).2=p.2) (hti : ∀ q, (t.symm q).2=q.2) :
    (restrict t ht hti).source=Subtype.val ⁻¹' t.source := rfl

@[simp] theorem restrict_target (t : OpenPartialHomeomorph (X × ℝ) (Y × ℝ))
    (ht : ∀ p, (t p).2=p.2) (hti : ∀ q, (t.symm q).2=q.2) :
    (restrict t ht hti).target=Subtype.val ⁻¹' t.target := rfl

variable [NormedSpace ℝ X] [NormedSpace ℝ Y]

/-- The genuine halfspace transition extends to the supplied smooth ambient
map on its entire exact overlap. No manifold or boundary smoothness is assumed. -/
theorem smooth_extension (t : OpenPartialHomeomorph (X × ℝ) (Y × ℝ))
    (ht : ∀ p, (t p).2=p.2) (hti : ∀ q, (t.symm q).2=q.2)
    (hs : ContDiffOn ℝ ∞ t t.source) (hsi : ContDiffOn ℝ ∞ t.symm t.target) :
    ContDiffOn ℝ ∞ t t.source ∧ ContDiffOn ℝ ∞ t.symm t.target ∧
      (∀ p : Halfspace X, (restrict t ht hti p).val=t p.val) ∧
      (∀ q : Halfspace Y, ((restrict t ht hti).symm q).val=t.symm q.val) ∧
      (∀ p : Halfspace X, (restrict t ht hti p).val.2=0 ↔ p.val.2=0) ∧
      (∀ p : Halfspace X, 0<(restrict t ht hti p).val.2 ↔ 0<p.val.2) :=
  ⟨hs,hsi,fun _ => rfl,fun _ => rfl,
    fun p => by rw [restrict_val,ht],fun p => by rw [restrict_val,ht]⟩

end IndexTheory.Index.HalfspaceTransition
#lint- only unusedArguments simpNF synTaut
