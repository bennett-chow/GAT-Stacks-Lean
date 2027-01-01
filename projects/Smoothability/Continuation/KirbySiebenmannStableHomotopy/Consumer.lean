import Continuation.KirbySiebenmannStableHomotopy.All
import IndexTheory.Donaldson.Model4

/-! A finite representative and null-class test in the actual stable third homotopy group. -/
noncomputable section
open CategoryTheory SSet Smoothability.TopologicalHomeomorphismFamily IndexTheory.Donaldson

example (a : KanComplex.π 3 (stableTopPLCosetSSet Model4) (stableTopPLIdentityVertex Model4)) :
    ∃ k b, stableCosetStagePi Model4 k 3 b = a := stableCosetPi_exists_stage Model4 3 a

private def stageNull (k : ℕ) :
    KanComplex.π 3 ((topPLCosetTower Model4).obj k)
      (topPLIdentityVertex (realAxisModel Model4 k)) :=
  KanComplex.π.mk (X := (topPLCosetTower Model4).obj k) .const

example (a : KanComplex.π 3 ((topPLCosetTower Model4).obj 0) (topPLIdentityVertex Model4)) :
    stableCosetStagePi Model4 0 3 a = 1 ↔
      ∃ (m : ℕ) (u : 0 ⟶ m), cosetTowerPi Model4 u 3 a = stageNull m := by
  have h := stableCosetPi_eq_iff_common_stage Model4 2 0 0 a (stageNull 0)
  have hstable : stableCosetStagePi Model4 0 3 (stageNull 0) = 1 :=
    KanComplex.π.map_one (X := (topPLCosetTower Model4).obj 0) (Y := stableTopPLCosetSSet Model4)
      _ (stableCoset_stage_vertex Model4 0)
  have hstage (m : ℕ) (u : 0 ⟶ m) : cosetTowerPi Model4 u 3 (stageNull 0) = stageNull m :=
    KanComplex.π.map_one (X := (topPLCosetTower Model4).obj 0) (Y := (topPLCosetTower Model4).obj m)
      _ (cosetTower_map_vertex Model4 u)
  rw [hstable] at h
  rw [h]
  constructor
  · rintro ⟨m, u, v, huv⟩
    exact ⟨m, u, huv.trans (hstage m v)⟩
  · rintro ⟨m, u, hu⟩
    exact ⟨m, u, u, hu.trans (hstage m u).symm⟩
