/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module
public import Smoothability.Topology.SpinFourMonodromy
public import TauCeti.Topology.MappingSpace.Based
public import TauCeti.Topology.Sphere.StandardCircle
public import TauCeti.Topology.Homotopy.GenLoop.Homotopic
public import TauCeti.Topology.Homotopy.Homotopic.With

/-! # Actual Spin(4) monodromy classification of normalized circle maps. -/

public section

open TauCeti CliffordAlgebra
open scoped unitInterval Topology Topology.Homotopy

noncomputable section

namespace Smoothability

local notation "SO₄" => QuadraticMap.specialOrthogonalGroup (realCliffordForm 4 0)

private def spinFourCircleGenLoopHomeomorph :
    BasedMap Sphere1 SO₄ Sphere1.east (1 : SO₄) ≃ₜ
      GenLoop (Fin 1) SO₄ (1 : SO₄) :=
  BasedMap.homeomorphGenLoop circleLoop Sphere1.east circleLoop_eq_east_iff
    circleLoop_surjective (fun _ _ h => eq_or_of_circleLoop_eq h)

/-- The two-element code is the accepted monodromy of the original circle map,
precomposed with the standard counterclockwise circle parametrization. -/
def spinFourCircleCode (f : C(Sphere1, SO₄)) (hf : f Sphere1.east = 1) :
    Multiplicative (ZMod 2) :=
  spinFourCoverMonodromyEquiv
    (HomotopyGroup.pi1EquivFundamentalGroup
      (⟦spinFourCircleGenLoopHomeomorph ⟨f, hf⟩⟧ : π_ 1 SO₄ (1 : SO₄)))

/-- Equal codes are exactly homotopy through circle maps normalized at east. -/
theorem spinFourCircleCode_eq_iff_homotopicWith
    (f g : C(Sphere1, SO₄)) (hf : f Sphere1.east = 1) (hg : g Sphere1.east = 1) :
    spinFourCircleCode f hf = spinFourCircleCode g hg ↔
      f.HomotopicWith g (fun k => k Sphere1.east = 1) := by
  constructor
  · intro h
    have hquot :
        (⟦spinFourCircleGenLoopHomeomorph ⟨f, hf⟩⟧ : π_ 1 SO₄ (1 : SO₄)) =
          ⟦spinFourCircleGenLoopHomeomorph ⟨g, hg⟩⟧ :=
      HomotopyGroup.pi1EquivFundamentalGroup.injective
        (spinFourCoverMonodromyEquiv.injective h)
    have hloop : GenLoop.Homotopic
        (spinFourCircleGenLoopHomeomorph ⟨f, hf⟩)
        (spinFourCircleGenLoopHomeomorph ⟨g, hg⟩) := Quotient.exact hquot
    have hjoin : Joined (⟨f, hf⟩ : BasedMap Sphere1 SO₄ Sphere1.east (1 : SO₄))
        ⟨g, hg⟩ := by
      simpa only [Homeomorph.symm_apply_apply] using
        (GenLoop.homotopic_iff_joined.mp hloop).map
          spinFourCircleGenLoopHomeomorph.symm.continuous
    exact (ContinuousMap.homotopicWith_iff_joined hf hg).2 hjoin
  · intro h
    have hjoin := (ContinuousMap.homotopicWith_iff_joined hf hg).1 h
    have hloop : GenLoop.Homotopic
        (spinFourCircleGenLoopHomeomorph ⟨f, hf⟩)
        (spinFourCircleGenLoopHomeomorph ⟨g, hg⟩) :=
      GenLoop.homotopic_iff_joined.mpr
        (hjoin.map spinFourCircleGenLoopHomeomorph.continuous)
    have hquot :
        (⟦spinFourCircleGenLoopHomeomorph ⟨f, hf⟩⟧ : π_ 1 SO₄ (1 : SO₄)) =
          ⟦spinFourCircleGenLoopHomeomorph ⟨g, hg⟩⟧ := Quotient.sound hloop
    exact congrArg (fun a : π_ 1 SO₄ (1 : SO₄) =>
      spinFourCoverMonodromyEquiv (HomotopyGroup.pi1EquivFundamentalGroup a)) hquot

/-- Equal Spin monodromy codes give an actual homotopy of the original circle maps. -/
theorem spinFourCircleCode_eq_imp_homotopic
    (f g : C(Sphere1, SO₄)) (hf : f Sphere1.east = 1) (hg : g Sphere1.east = 1)
    (h : spinFourCircleCode f hf = spinFourCircleCode g hg) :
    f.Homotopic g :=
  ⟨((spinFourCircleCode_eq_iff_homotopicWith f g hf hg).1 h).some.toHomotopy⟩

end Smoothability
