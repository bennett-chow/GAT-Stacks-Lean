/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.TangentSpinMetric
public import Smoothability.Topology.GroupCocycleBundle
public import Smoothability.Topology.FiberBundleCoreMap

/-! # The bundle determined by the actual Kummer Spin cocycle

The standard fibre-bundle core glues the actual continuous Spin(4) transitions on the
original tangent chart cover. Its group action is continuous and its projected transitions
are the original metric tangent coordinate changes.
-/

public section
noncomputable section
open Bundle Set TauCeti
open scoped Manifold

namespace Smoothability.Kummer
local notation "IC" => 𝓘(ℂ, ℂ × ℂ)
local notation "SpinFour" => spinGroup (realCliffordForm 4 0)

private abbrev frameDomain (a : Surface) : Set Surface :=
  (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet

private def extendedTransition (a b x : Surface) : SpinFour := by
  classical
  exact if hx : x ∈ frameDomain a ∩ frameDomain b then
    surfaceTangentSpinTransition a b ⟨x, hx⟩ else 1

private theorem extendedTransition_eq (a b x : Surface)
    (ha : x ∈ frameDomain a) (hb : x ∈ frameDomain b) :
    extendedTransition a b x = surfaceTangentSpinTransition a b ⟨x, ha, hb⟩ := by
  simp only [extendedTransition,
    dite_eq_left (show x ∈ frameDomain a ∩ frameDomain b from ⟨ha, hb⟩)]

private theorem extendedTransition_continuousOn (a b : Surface) :
    ContinuousOn (extendedTransition a b) (frameDomain a ∩ frameDomain b) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply (surfaceTangentSpinTransition_continuous a b).congr
  intro x
  exact (extendedTransition_eq a b x x.2.1 x.2.2).symm

private theorem extendedTransition_self (a x : Surface) (hx : x ∈ frameDomain a) :
    extendedTransition a a x = 1 := by
  rw [extendedTransition_eq a a x hx hx, surfaceTangentSpinTransition_self a x hx]

private theorem extendedTransition_mul (a b c x : Surface)
    (ha : x ∈ frameDomain a) (hb : x ∈ frameDomain b) (hc : x ∈ frameDomain c) :
    extendedTransition b c x * extendedTransition a b x = extendedTransition a c x := by
  rw [extendedTransition_eq b c x hb hc, extendedTransition_eq a b x ha hb,
    extendedTransition_eq a c x ha hc, surfaceTangentSpinTransition_mul a b c x ha hb hc]

/-- The genuine locally trivial bundle glued from the actual Spin(4) tangent cocycle. -/
def surfaceSpinBundleCore : FiberBundleCore Surface Surface SpinFour :=
  groupCocycleFiberBundleCore frameDomain
    (fun a => (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).open_baseSet) id
    (mem_baseSet_trivializationAt (ℂ × ℂ) (TangentSpace IC)) extendedTransition
    extendedTransition_continuousOn extendedTransition_self extendedTransition_mul

/-- The Spin bundle uses the original tangent chart domains. -/
theorem surfaceSpinBundleCore_baseSet (a : Surface) :
    surfaceSpinBundleCore.baseSet a =
      (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet := by
  rw [surfaceSpinBundleCore]
  rfl

/-- The selected Spin chart is the original chart selected at the same base point. -/
theorem surfaceSpinBundleCore_indexAt (x : Surface) : surfaceSpinBundleCore.indexAt x = x := by
  rw [surfaceSpinBundleCore]
  rfl

/-- On each original overlap the Spin bundle has precisely the constructed transition. -/
theorem surfaceSpinBundleCore_coordChange (a b x : Surface)
    (ha : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet)
    (hb : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) b).baseSet) (s : SpinFour) :
    surfaceSpinBundleCore.coordChange a b x s =
      surfaceTangentSpinTransition a b ⟨x, ha, hb⟩ * s := by
  rw [surfaceSpinBundleCore, groupCocycleFiberBundleCore_coordChange,
    extendedTransition_eq a b x ha hb]

/-- The Spin bundle is nonempty over every original base point. -/
theorem surfaceSpinBundleCore_surjective : Function.Surjective surfaceSpinBundleCore.proj := by
  intro x
  exact ⟨⟨x, (1 : SpinFour)⟩, rfl⟩

/-- Right translation is a homeomorphism of the actual glued Spin bundle. -/
def surfaceSpinBundleRightTranslation (s : SpinFour) :
    surfaceSpinBundleCore.TotalSpace ≃ₜ surfaceSpinBundleCore.TotalSpace := by
  rw [surfaceSpinBundleCore]
  exact groupCocycleFiberBundleCore_rightMulHomeomorph frameDomain _ id _ extendedTransition
    extendedTransition_continuousOn extendedTransition_self extendedTransition_mul s

/-- The right action preserves the original surface point. -/
theorem surfaceSpinBundleRightTranslation_proj (s : SpinFour)
    (p : surfaceSpinBundleCore.TotalSpace) :
    (surfaceSpinBundleRightTranslation s p).proj = p.proj := by
  rw [surfaceSpinBundleRightTranslation]
  rfl

/-- The right action has the actual group value in each fibre. -/
theorem surfaceSpinBundleRightTranslation_snd (s : SpinFour)
    (p : surfaceSpinBundleCore.TotalSpace) :
    (surfaceSpinBundleRightTranslation s p).2 = (id (α := SpinFour) p.2) * s := by
  rw [surfaceSpinBundleRightTranslation]
  rfl

/-- The right action is jointly continuous, including its group parameter. -/
theorem surfaceSpinBundleRightTranslation_continuous :
    Continuous (fun p : surfaceSpinBundleCore.TotalSpace × SpinFour =>
      surfaceSpinBundleRightTranslation p.2 p.1) := by
  change Continuous (fun p : surfaceSpinBundleCore.TotalSpace × SpinFour =>
    (⟨p.1.proj, (id (α := SpinFour) p.1.2) * p.2⟩ : surfaceSpinBundleCore.TotalSpace))
  exact groupCocycleFiberBundleCore_continuous_rightMul frameDomain _ id _ extendedTransition
    extendedTransition_continuousOn extendedTransition_self extendedTransition_mul

/-- The SO(4) bundle determined by projection of the actual Spin tangent transitions. -/
def surfaceSpecialOrthogonalBundleCore : FiberBundleCore Surface Surface
    (TauCeti.QuadraticMap.specialOrthogonalGroup (realCliffordForm 4 0)) :=
  groupCocycleFiberBundleCore frameDomain
    (fun a => (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).open_baseSet) id
    (mem_baseSet_trivializationAt (ℂ × ℂ) (TangentSpace IC))
    (fun a b x => CliffordAlgebra.realCliffordSpinProjectionZero 4 (extendedTransition a b x))
    (fun a b => (CliffordAlgebra.realCliffordSpinProjectionZero 4).continuous.comp_continuousOn
      (extendedTransition_continuousOn a b))
    (by intro a x hx; rw [extendedTransition_self a x hx, map_one])
    (by intro a b c x ha hb hc; rw [← map_mul, extendedTransition_mul a b c x ha hb hc])

/-- The projected group bundle uses the same original chart domains. -/
theorem surfaceSpecialOrthogonalBundleCore_baseSet (a : Surface) :
    surfaceSpecialOrthogonalBundleCore.baseSet a =
      (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet := by
  rw [surfaceSpecialOrthogonalBundleCore]
  rfl

/-- The projected bundle selects the same original base chart. -/
theorem surfaceSpecialOrthogonalBundleCore_indexAt (x : Surface) :
    surfaceSpecialOrthogonalBundleCore.indexAt x = x := by
  rw [surfaceSpecialOrthogonalBundleCore]
  rfl

/-- On the original overlaps the SO(4) bundle transitions are the actual Spin projections. -/
theorem surfaceSpecialOrthogonalBundleCore_coordChange (a b x : Surface)
    (ha : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet)
    (hb : x ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) b).baseSet)
    (q : TauCeti.QuadraticMap.specialOrthogonalGroup (realCliffordForm 4 0)) :
    surfaceSpecialOrthogonalBundleCore.coordChange a b x q =
      CliffordAlgebra.realCliffordSpinProjectionZero 4
        (surfaceTangentSpinTransition a b ⟨x, ha, hb⟩) * q := by
  rw [surfaceSpecialOrthogonalBundleCore, groupCocycleFiberBundleCore_coordChange,
    extendedTransition_eq a b x ha hb]

/-- The actual Spin projection induces a continuous map of the glued bundles over the surface. -/
def surfaceSpinBundleProjection :
    C(surfaceSpinBundleCore.TotalSpace, surfaceSpecialOrthogonalBundleCore.TotalSpace) :=
  fiberBundleCoreMap surfaceSpinBundleCore surfaceSpecialOrthogonalBundleCore (by rfl) (by rfl)
    (CliffordAlgebra.realCliffordSpinProjectionZero 4).toContinuousMap
    (by
      intro a b x _ _ v
      change _ * _ = CliffordAlgebra.realCliffordSpinProjectionZero 4
        (extendedTransition a b x * v)
      exact (map_mul _ _ _).symm)

/-- The Spin bundle projection preserves the actual base point. -/
theorem surfaceSpinBundleProjection_proj (p : surfaceSpinBundleCore.TotalSpace) :
    (surfaceSpinBundleProjection p).proj = p.proj := by
  rw [surfaceSpinBundleProjection]
  rfl

/-- The projection has exactly the original Clifford Spin covering map on every fibre. -/
theorem surfaceSpinBundleProjection_snd (p : surfaceSpinBundleCore.TotalSpace) :
    (surfaceSpinBundleProjection p).2 = CliffordAlgebra.realCliffordSpinProjectionZero 4 p.2 := by
  rw [surfaceSpinBundleProjection]
  rfl

/-- In every original chart the bundle projection is precisely the Spin covering map. -/
theorem surfaceSpinBundleProjection_localTriv (a : Surface)
    (p : surfaceSpinBundleCore.TotalSpace)
    (hp : p.proj ∈ (trivializationAt (ℂ × ℂ) (TangentSpace IC) a).baseSet) :
    surfaceSpecialOrthogonalBundleCore.localTriv a (surfaceSpinBundleProjection p) =
      (p.proj, CliffordAlgebra.realCliffordSpinProjectionZero 4
        (surfaceSpinBundleCore.localTriv a p).2) := by
  rw [surfaceSpinBundleProjection]
  apply fiberBundleCoreMap_localTriv
  rwa [surfaceSpinBundleCore_baseSet]

/-- The concrete tangent Spin projection is a covering map of the actual total spaces. -/
theorem surfaceSpinBundleProjection_isCoveringMap :
    IsCoveringMap surfaceSpinBundleProjection := by
  rw [surfaceSpinBundleProjection]
  apply fiberBundleCoreMap_isCoveringMap
  exact CliffordAlgebra.isCoveringMap_realCliffordSpinProjectionZero 4

/-- Every actual projected orthogonal-bundle point has a Spin-bundle lift. -/
theorem surfaceSpinBundleProjection_surjective :
    Function.Surjective surfaceSpinBundleProjection := by
  rw [surfaceSpinBundleProjection]
  apply fiberBundleCoreMap_surjective
  change Function.Surjective (CliffordAlgebra.realCliffordSpinProjectionZero 4)
  rw [CliffordAlgebra.coe_realCliffordSpinProjectionZero]
  exact (CliffordAlgebra.realCliffordSpinDoubleCoverZero 4).rightHom_surjective

/-- The actual tangent Spin covering has exactly two points over every orthogonal-bundle point. -/
theorem surfaceSpinBundleProjection_card_fiber
    (p : surfaceSpecialOrthogonalBundleCore.TotalSpace) :
    Nat.card {q : surfaceSpinBundleCore.TotalSpace // surfaceSpinBundleProjection q = p} = 2 := by
  have he : Nat.card {q : surfaceSpinBundleCore.TotalSpace //
      surfaceSpinBundleProjection q = p} =
        Nat.card ((CliffordAlgebra.realCliffordSpinProjectionZero 4) ⁻¹' {p.2}) := by
    rw [surfaceSpinBundleProjection]
    exact fiberBundleCoreMap_card_fiber _ _ _ _ _ _ _
  apply he.trans
  rw [CliffordAlgebra.coe_realCliffordSpinProjectionZero]
  exact CliffordAlgebra.card_fiber_realCliffordSpinDoubleCoverZero_rightHom 4 _

/-- Right translation by the identity fixes every point. -/
theorem surfaceSpinBundleRightTranslation_one (p : surfaceSpinBundleCore.TotalSpace) :
    surfaceSpinBundleRightTranslation 1 p = p := by
  exact groupCocycleFiberBundleCore_rightMulHomeomorph_one frameDomain _ id _
    extendedTransition extendedTransition_continuousOn extendedTransition_self
    extendedTransition_mul p

/-- Successive right translations multiply in the original Spin group. -/
theorem surfaceSpinBundleRightTranslation_mul (s t : SpinFour)
    (p : surfaceSpinBundleCore.TotalSpace) :
    surfaceSpinBundleRightTranslation t (surfaceSpinBundleRightTranslation s p) =
      surfaceSpinBundleRightTranslation (s * t) p := by
  exact groupCocycleFiberBundleCore_rightMulHomeomorph_mul frameDomain _ id _
    extendedTransition extendedTransition_continuousOn extendedTransition_self
    extendedTransition_mul s t p

/-- The actual right action is free on each fibre. -/
theorem surfaceSpinBundleRightTranslation_free (p : surfaceSpinBundleCore.TotalSpace)
    (s t : SpinFour)
    (h : surfaceSpinBundleRightTranslation s p = surfaceSpinBundleRightTranslation t p) :
    s = t := by
  exact groupCocycleFiberBundleCore_rightMulHomeomorph_free frameDomain _ id _
    extendedTransition extendedTransition_continuousOn extendedTransition_self
    extendedTransition_mul p s t h

/-- Two points over the same surface point differ by a unique actual Spin element. -/
theorem surfaceSpinBundleRightTranslation_existsUnique (p q : surfaceSpinBundleCore.TotalSpace)
    (h : p.proj = q.proj) : ∃! s : SpinFour, surfaceSpinBundleRightTranslation s p = q := by
  exact groupCocycleFiberBundleCore_rightMulHomeomorph_existsUnique frameDomain _ id _
    extendedTransition extendedTransition_continuousOn extendedTransition_self
    extendedTransition_mul p q h

end Smoothability.Kummer
