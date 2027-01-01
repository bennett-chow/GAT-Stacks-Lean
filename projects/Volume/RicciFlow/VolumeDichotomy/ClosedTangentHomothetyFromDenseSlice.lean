/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.UniformSpace.UniformEmbedding

/-! # Extension of regular characteristic maps to complete metric slices -/
noncomputable section
open Function Set
open scoped NNReal
namespace RicciFlow.VolumeDichotomy

/-- Complete the distance-scaling map on a dense regular atlas. Both complete slices may
contain singular points. Surjectivity follows from completeness of the source and density
of the regular image. The map is uniquely determined by the prescribed regular points. -/
theorem exists_unique_homothety_of_dense_slice_maps
    {X Y A : Type*} [MetricSpace X] [MetricSpace Y] [CompleteSpace X] [CompleteSpace Y]
    (e : A → X) (f : A → Y) (de : DenseRange e) (df : DenseRange f)
    {c : ℝ≥0} (hc : 0 < c) (scale : ∀ a b, dist (f a) (f b) = c * dist (e a) (e b)) :
    ∃ F : X → Y, (∀ a, F (e a) = f a) ∧ (∀ x y, dist (F x) (F y) = c * dist x y) ∧
      Surjective F ∧ ∀ G : X → Y, Continuous G → (∀ a, G (e a) = f a) → G = F := by
  classical
  let choose (p : range e) := p.property.choose
  have chosen (p : range e) : e (choose p) = p.val := p.property.choose_spec
  let g (p : range e) := f (choose p)
  have scaled (p q : range e) : dist (g p) (g q) = c * dist p q := by
    simpa only [g,chosen,Subtype.dist_eq] using scale (choose p) (choose q)
  have lip : LipschitzWith c g := LipschitzWith.of_dist_le_mul fun p q => (scaled p q).le
  have dense : Dense (range e) := de
  let F := dense.extend g
  have uc : UniformContinuous F := dense.uniformContinuous_extend lip.uniformContinuous
  have agrees (a : A) : F (e a) = f a := by
    let p : range e := ⟨e a,mem_range_self a⟩
    have eq : F p = g p := dense.extend_of_ind lip.uniformContinuous p
    refine eq.trans (dist_eq_zero.mp ?_)
    simpa only [g,chosen,show (p : X) = e a from rfl,dist_self,mul_zero] using scale (choose p) a
  have sc (x y : X) : dist (F x) (F y) = c * dist x y := by
    apply de.induction_on₂ (p := fun x y => dist (F x) (F y) = c * dist x y) _ _ x y
    · exact isClosed_eq ((uc.continuous.comp continuous_fst).dist
        (uc.continuous.comp continuous_snd)) (continuous_const.mul continuous_dist)
    · intro a b
      simpa only [agrees] using scale a b
  have anti : AntilipschitzWith c⁻¹ F := AntilipschitzWith.of_le_mul_dist fun x y => by
    rw [sc,NNReal.coe_inv,← mul_assoc,inv_mul_cancel₀ (NNReal.coe_ne_zero.mpr hc.ne'),one_mul]
  have denseF : DenseRange F := (show Dense (range f) from df).mono (by
    rintro _ ⟨a,rfl⟩
    exact ⟨e a,agrees a⟩)
  have closureF : closure (range F) = univ := denseF.closure_eq
  have surj : Surjective F := range_eq_univ.mp
    ((anti.isClosed_range uc).closure_eq.symm.trans closureF)
  exact ⟨F,agrees,sc,surj,fun G cG agree =>
    de.equalizer cG uc.continuous (funext fun a => (agree a).trans (agrees a).symm)⟩

end RicciFlow.VolumeDichotomy
