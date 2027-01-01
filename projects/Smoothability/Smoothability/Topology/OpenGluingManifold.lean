/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.OpenGluing
public import TauCeti.Geometry.Manifold.Gluing

/-! # The charted structure on a gluing of two open manifold pieces -/

public section

noncomputable section

open CategoryTheory Topology TopologicalSpace

namespace Smoothability.OpenGluing

universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {U : Opens X} {V : Opens Y} (e : U ≃ₜ V)

/-- The gluing of two charted spaces carries the charts transported from the open pieces. -/
instance chartedSpace {H : Type*} [TopologicalSpace H]
    [ChartedSpace H X] [ChartedSpace H Y] : ChartedSpace H (OpenGluing e) := by
  let D := openGluingData e
  let : ∀ i, ChartedSpace H (D.U i) := by
    rintro ⟨i⟩
    cases i
    · exact inferInstanceAs (ChartedSpace H X)
    · exact inferInstanceAs (ChartedSpace H Y)
  exact TauCeti.chartedSpaceOfIsOpenEmbedding
    (fun i => D.ι_isOpenEmbedding i) (fun x => D.ι_jointly_surjective x)

/-- A finite gluing of second-countable pieces is second countable. -/
instance secondCountableTopology [SecondCountableTopology X] [SecondCountableTopology Y] :
    SecondCountableTopology (OpenGluing e) := by
  let D := openGluingData e
  let : ∀ i, SecondCountableTopology (D.U i) := by
    rintro ⟨i⟩
    cases i
    · exact inferInstanceAs (SecondCountableTopology X)
    · exact inferInstanceAs (SecondCountableTopology Y)
  let : Countable D.J := inferInstanceAs (Countable (ULift.{u} Bool))
  exact TopCat.GlueData.secondCountableTopology D

/-- Local compactness passes from the two open pieces to the glued space. -/
instance locallyCompactSpace [LocallyCompactSpace X] [LocallyCompactSpace Y] :
    LocallyCompactSpace (OpenGluing e) := by
  let D := openGluingData e
  let : ∀ i, LocallyCompactSpace (D.U i) := by
    rintro ⟨i⟩
    cases i
    · exact inferInstanceAs (LocallyCompactSpace X)
    · exact inferInstanceAs (LocallyCompactSpace Y)
  exact TopCat.GlueData.locallyCompactSpace D

end Smoothability.OpenGluing
