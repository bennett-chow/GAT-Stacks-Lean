/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedSampleGrid
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedRoundMotion

/-! # Spatial uniqueness and gluing of synchronous round markings -/
noncomputable section
open Set Filter Topology DifferentialGeometry
open scoped Topology
namespace BryantBlueprint.SphericalEnd.RoundMotion

/-- An open set of arbitrarily small size determines the entire cylinder motion. -/
theorem eq_of_eqOn_open {A B : RoundMotion} {U : Set RoundCylinder} (hu : IsOpen U)
    (hn : U.Nonempty) (h : EqOn A.map B.map U) : A = B := by
  obtain ⟨G, hG⟩ := exists_carrierGrid_in_open id IsOpenMap.id hu hn
  have he (i k) := h (hG i k)
  have hgrid (i k) : A.map (G.angle i, G.height k) = B.map (G.angle i, G.height k) := by
    have hx := G.image i k
    change G.mark i k = _ at hx
    simpa only [hx] using he i k
  have hrot : A.rotation = B.rotation := by
    have hlin : A.rotation.toLinearEquiv.toLinearMap = B.rotation.toLinearEquiv.toLinearMap := by
      apply G.basis.ext
      intro i
      rw [← G.angle_basis i]
      exact congrArg (fun q : RoundCylinder => (q.1 : Euc 4)) (hgrid i 0)
    exact LinearIsometryEquiv.ext fun v => DFunLike.congr_fun hlin v
  have hez (k : Fin 2) : A.sign * G.height k + A.shift = B.sign * G.height k + B.shift :=
    congrArg Prod.snd (hgrid 0 k)
  have hmul : (A.sign - B.sign) * (G.height 0 - G.height 1) = 0 := by
    linarith only [hez 0, hez 1]
  have hs := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr G.distinct))
  have hshift : A.shift = B.shift := by simpa only [hs, add_right_inj] using hez 0
  cases A
  cases B
  congr

/-- Local synchronous comparisons on spatially overlapping patches produce
one global round motion on any preconnected portion of the union. -/
theorem exists_eq_for_cover {ι : Type*} (U : ι → Set RoundCylinder) (hU : ∀ i, IsOpen (U i))
    (A : ι → RoundMotion)
    (hcompat : ∀ i j, EqOn (A i).map (A j).map (U i ∩ U j))
    (K : Set RoundCylinder) (hK : IsPreconnected K) (hcover : K ⊆ ⋃ i, U i) :
    ∃ B : RoundMotion, ∀ i, (K ∩ U i).Nonempty → A i = B := by
  classical
  let : Nonempty RoundMotion := ⟨⟨LinearIsometryEquiv.refl ℝ _, 1, Or.inl rfl, 0⟩⟩
  let : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp hK
  choose j hj using fun x : K => mem_iUnion.mp (hcover x.2)
  have he (x : K) (i : ι) (hi : x.val ∈ U i) : A (j x) = A i :=
    eq_of_eqOn_open ((hU _).inter (hU i)) ⟨x.val, hj x, hi⟩ (hcompat _ _)
  have hlocal : IsLocallyConstant fun x : K => A (j x) := by
    apply ((IsLocallyConstant.tfae _).out 2 1).mp
    intro x
    filter_upwards [continuous_subtype_val.continuousAt.tendsto ((hU (j x)).mem_nhds (hj x))]
      with z hz
    exact he z (j x) hz
  obtain ⟨B, hB⟩ := hlocal.exists_eq_const
  refine ⟨B, fun i ⟨x, hx, hi⟩ => ?_⟩
  exact (he ⟨x, hx⟩ i hi).symm.trans (congrFun hB ⟨x, hx⟩)

end BryantBlueprint.SphericalEnd.RoundMotion
