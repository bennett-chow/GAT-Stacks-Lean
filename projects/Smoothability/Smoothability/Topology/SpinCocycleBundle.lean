/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.CechCocycleBundleAction
public import Smoothability.Topology.SpinTransitionObstruction

/-! # The actual Spin bundle supplied by a vanishing singular obstruction

The SO bundle is the bundle of the specified original SO transitions. A lifted Čech cocycle
constructs a principal Spin bundle and an equivariant two-sheeted covering of that SO bundle.
-/

public section
noncomputable section
open CategoryTheory Limits Bundle TopologicalSpace TauCeti

namespace Smoothability
variable {X ι : Type} [TopologicalSpace X]
  (U : ι → Opens X) (hU : ⋃ i, (U i : Set X) = Set.univ) (n : ℕ) [NeZero n]
  (g : CechContinuousCochain (fun i => (U i : Set X))
    (QuadraticMap.specialOrthogonalGroup (realCliffordForm n 0)) 1)
  (hg : IsCechOneCocycle (fun i => (U i : Set X)) g)
  (l : CechContinuousCochain (fun i => (U i : Set X)) (spinGroup (realCliffordForm n 0)) 1)
  (hl : IsCechOneCocycle (fun i => (U i : Set X)) l)
  (hp : ∀ (a : Fin 2 → ι) (x : cechOverlap (fun i => (U i : Set X)) a),
    (CliffordAlgebra.realCliffordSpinDoubleCoverZero n).rightHom (l a x) = g a x)

local notation "L" => cechCocycleBundleCore U l hl hU
local notation "Z" => cechCocycleBundleCore U g hg hU

/-- The actual Clifford projection on the total spaces of the two original cocycle bundles. -/
@[expose] def spinCechBundleProjection : C((L).TotalSpace, (Z).TotalSpace) :=
  cechCocycleBundleMap U hU l hl g hg (CliffordAlgebra.realCliffordSpinProjectionZero n)
    (by simpa only [CliffordAlgebra.coe_realCliffordSpinProjectionZero] using hp)

/-- The Spin covering lies over the original base point. -/
theorem spinCechBundleProjection_proj (p : (L).TotalSpace) :
    (spinCechBundleProjection U hU n g hg l hl hp p).proj = p.proj := rfl

/-- In every actual chart the projection is exactly the Clifford Spin homomorphism. -/
theorem spinCechBundleProjection_localTriv (i : ι) (p : (L).TotalSpace) (hi : p.proj ∈ U i) :
    (Z).localTriv i (spinCechBundleProjection U hU n g hg l hl hp p) =
      (p.proj, CliffordAlgebra.realCliffordSpinProjectionZero n ((L).localTriv i p).2) :=
  cechCocycleBundleMap_localTriv _ _ _ _ _ _ _ _ i p hi

/-- The actual total-space projection is a covering map. -/
theorem spinCechBundleProjection_isCoveringMap :
    IsCoveringMap (spinCechBundleProjection U hU n g hg l hl hp) :=
  cechCocycleBundleMap_isCoveringMap _ _ _ _ _ _ _ _
    (CliffordAlgebra.isCoveringMap_realCliffordSpinProjectionZero n)

/-- Every point of the specified SO bundle has a Spin lift. -/
theorem spinCechBundleProjection_surjective :
    Function.Surjective (spinCechBundleProjection U hU n g hg l hl hp) :=
  cechCocycleBundleMap_surjective _ _ _ _ _ _ _ _
    (by
      simpa only [CliffordAlgebra.coe_realCliffordSpinProjectionZero] using
        (CliffordAlgebra.realCliffordSpinDoubleCoverZero n).rightHom_surjective)

/-- Exactly two Spin-bundle points project to each point of the specified SO bundle. -/
theorem spinCechBundleProjection_card_fiber (p : (Z).TotalSpace) :
    Nat.card {q : (L).TotalSpace // spinCechBundleProjection U hU n g hg l hl hp q = p} = 2 := by
  have he := cechCocycleBundleMap_card_fiber U hU l hl g hg
    (CliffordAlgebra.realCliffordSpinProjectionZero n)
    (by simpa only [CliffordAlgebra.coe_realCliffordSpinProjectionZero] using hp) p
  apply he.trans
  rw [CliffordAlgebra.coe_realCliffordSpinProjectionZero]
  exact CliffordAlgebra.card_fiber_realCliffordSpinDoubleCoverZero_rightHom n _

/-- The projection intertwines the actual Spin and SO principal right actions. -/
theorem spinCechBundleProjection_equivariant (s : spinGroup (realCliffordForm n 0))
    (p : (L).TotalSpace) :
    spinCechBundleProjection U hU n g hg l hl hp (cechCocycleBundleRightTranslation U hU l hl s p) =
      cechCocycleBundleRightTranslation U hU g hg
        (CliffordAlgebra.realCliffordSpinProjectionZero n s)
        (spinCechBundleProjection U hU n g hg l hl hp p) :=
  cechCocycleBundleMap_equivariant _ _ _ _ _ _ _ _ s p

variable [LocallyPathConnectedSpace X]
  (hsc : ∀ a : Fin 2 → ι, Nonempty (cechOverlap (fun i => (U i : Set X)) a) →
    SimplyConnectedSpace (cechOverlap (fun i => (U i : Set X)) a))

/-- A vanishing ordinary singular obstruction constructs a principal Spin cocycle bundle with an
actual equivariant two-sheeted covering of the SO bundle of the original transitions. -/
theorem exists_spinCechBundle_of_obstruction_zero
    (hz : spinTransitionObstruction U hU n g hg hsc = 0) :
    ∃ (m : CechContinuousCochain (fun i => (U i : Set X)) (spinGroup (realCliffordForm n 0)) 1)
      (hm : IsCechOneCocycle (fun i => (U i : Set X)) m)
      (hp : ∀ (a : Fin 2 → ι) (x : cechOverlap (fun i => (U i : Set X)) a),
        (CliffordAlgebra.realCliffordSpinDoubleCoverZero n).rightHom (m a x) = g a x),
      IsCoveringMap (spinCechBundleProjection U hU n g hg m hm hp) ∧
      Function.Surjective (spinCechBundleProjection U hU n g hg m hm hp) ∧
      (∀ p, Nat.card {q : (cechCocycleBundleCore U m hm hU).TotalSpace //
        spinCechBundleProjection U hU n g hg m hm hp q = p} = 2) ∧
      (∀ s p, spinCechBundleProjection U hU n g hg m hm hp
        (cechCocycleBundleRightTranslation U hU m hm s p) =
          cechCocycleBundleRightTranslation U hU g hg
            (CliffordAlgebra.realCliffordSpinProjectionZero n s)
            (spinCechBundleProjection U hU n g hg m hm hp p)) := by
  obtain ⟨m, hp, hm⟩ := (spinTransitionObstruction_eq_zero_iff U hU n g hg hsc).mp hz
  exact ⟨m, hm, hp, spinCechBundleProjection_isCoveringMap U hU n g hg m hm hp,
    spinCechBundleProjection_surjective U hU n g hg m hm hp,
    spinCechBundleProjection_card_fiber U hU n g hg m hm hp,
    spinCechBundleProjection_equivariant U hU n g hg m hm hp⟩

end Smoothability
