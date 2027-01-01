/- Selected original producer at IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252.
Import and receiving API adaptations are recorded separately. -/

import Continuation.DeterminantThom.Donor.OrbitLineLocalThom
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.CochainHomotopy
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeCohomologyVanishing

/-! # OrbitLineContractibleChart
Original integral Thom producer dependency on the actual carriers. -/

noncomputable section
namespace IndexTheory.Index.OrbitLineContractibleChart
open Set Topology Bundle OrbitPrincipalFiber OrbitAssociatedLine OrbitLineFiberThom
open DifferentialGeometry.Topology ComplexLocalThomClass

/-- Actual pair homeomorphisms induce bijections of the original relative
integral cohomology, by their literal inverse maps and functoriality. -/
theorem pairHomeomorph_bijective {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ B) (S : Set A) (T : Set B)
    (hf : MapsTo (ContinuousMap.ofClass e) S T) (hg : MapsTo (ContinuousMap.ofClass e.symm) T S)
    (k : ℕ) : Function.Bijective (integralRelativeCohomologyMap k (ContinuousMap.ofClass e) hf)
      := by
  have hfg : (ContinuousMap.ofClass e).comp (ContinuousMap.ofClass e.symm) = ContinuousMap.id B :=
    by
    ext b
    exact e.apply_symm_apply b
  have hgf : (ContinuousMap.ofClass e.symm).comp (ContinuousMap.ofClass e) = ContinuousMap.id A :=
    by
    ext a
    exact e.symm_apply_apply a
  have hl := integralRelativeCohomologyMap_comp k (ContinuousMap.ofClass e.symm)
    (ContinuousMap.ofClass e) hg hf
  have hr := integralRelativeCohomologyMap_comp k (ContinuousMap.ofClass e)
    (ContinuousMap.ofClass e.symm) hf hg
  simp only [hfg, integralRelativeCohomologyMap_id] at hl
  simp only [hgf, integralRelativeCohomologyMap_id] at hr
  exact ⟨(show Function.LeftInverse
    (integralRelativeCohomologyMap k (ContinuousMap.ofClass e.symm) hg)
    (integralRelativeCohomologyMap k (ContinuousMap.ofClass e) hf) from
      fun a => (LinearMap.congr_fun hl a).symm).injective,
    (show Function.RightInverse
    (integralRelativeCohomologyMap k (ContinuousMap.ofClass e.symm) hg)
    (integralRelativeCohomologyMap k (ContinuousMap.ofClass e) hf) from
      fun a => (LinearMap.congr_fun hr a).symm).surjective⟩

variable (B : Type) [TopologicalSpace B]
def puncturedProduct : Set (B × ℂ) := {p | p.2 ∈ puncturedPlane}
def productCoordinate : C(B × ℂ, ℂ) := ⟨Prod.snd, continuous_snd⟩
theorem productCoordinate_mapsTo : MapsTo (productCoordinate B) (puncturedProduct B)
  puncturedPlane :=
  fun _ hs => hs

def puncturedProductHomeomorph : puncturedProduct B ≃ₜ B × puncturedPlane where
  toFun p := (p.val.1, ⟨p.val.2, p.property⟩)
  invFun p := ⟨(p.1, p.2.val), p.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  continuous_invFun := (continuous_fst.prodMk (continuous_subtype_val.comp
    continuous_snd)).subtype_mk _

end IndexTheory.Index.OrbitLineContractibleChart
