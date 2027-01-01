/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.WorldlineEndpointCapture
import RicciFlow.VolumeDichotomy.WorldlinePairNonexpansion
import Mathlib.Analysis.Convex.Topology

/-! # Forward endpoint closure from actual complete nonnegative-Ricci slices -/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Geometry RicciFlow.Geometry.RicciFlowSpacetime
open Bamler Bamler.MetricFlow
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
universe u
variable {I : Set ℝ} (F : MetricFlow.{u} I)
  (hI : I.OrdConnected) (hIn : I.Nontrivial)
  (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)

/-- Two actual worldlines of the same dimension have finite distance whenever
they meet a connected genuine slice. -/
theorem worldline_pair_sliceEDist_ne_top {t₀ t₁ s : ℝ} (n : ℕ)
    (p : SliceManifold F t₀ n) (q : SliceManifold F t₁ n)
    (hp : s ∈ (F.regularPartSpacetime hI hIn hcompat).survivalTimes (p : F.regularPart))
    (hq : s ∈ (F.regularPartSpacetime hI hIn hcompat).survivalTimes (q : F.regularPart))
    [ConnectedSpace (SliceManifold F s n)] :
    let S := F.regularPartSpacetime hI hIn hcompat
    S.sliceEDist s (S.survivalPoint (p : F.regularPart) s)
      (S.survivalPoint (q : F.regularPart) s) ≠ ⊤ := by
  intro S
  let := SliceManifold.sigmaCompactSpace (F := F) (t := s) (n := n) hI hIn
  obtain ⟨p', hp'⟩ := SliceManifold.exists_survivalPoint_eq hI hIn hcompat p hp
  obtain ⟨q', hq'⟩ := SliceManifold.exists_survivalPoint_eq hI hIn hcompat q hq
  rw [← hp',← hq',SliceManifold.sliceEDist_eq_riemannianEDistOf hI hIn hcompat]
  exact riemannianEDistOf_ne_top _ _ _

/-- A forward interior endpoint of an actual worldline cannot be missing when
all genuine slices are complete and connected with nonnegative Ricci. The
bounded-distance premise is derived by transporting actual paths and first exit. -/
theorem worldline_mem_survivalTimes_of_forward_sequence
    {t₀ b : ℝ} (n : ℕ) [NeZero n] (x : SliceManifold F t₀ n)
    (hstart : t₀ ≤ b) (hb : b ∈ interior I)
    (hconnected : ∀ s ∈ interior I, ConnectedSpace (SliceManifold F s n))
    (hcomplete : ∀ s ∈ interior I, CompleteWorldlineSlice F hI hIn s n)
    (hRic : ∀ s ∈ I, ∀ y : SliceManifold F s n, ∀ w : TangentSpace (𝓡 n) y,
      0 ≤ ricciTensor (SliceManifold.metric F s n) y w w)
    (u : ℕ → ℝ)
    (hu : ∀ j, u j ∈ (F.regularPartSpacetime hI hIn hcompat).survivalTimes (x : F.regularPart))
    (ht : Tendsto u atTop (𝓝 b)) :
    b ∈ (F.regularPartSpacetime hI hIn hcompat).survivalTimes (x : F.regularPart) := by
  classical
  let S := F.regularPartSpacetime hI hIn hcompat
  by_contra hstop
  have ht₀ : t₀ ∈ S.survivalTimes (x : F.regularPart) := by
    simpa only [show S.time (x : F.regularPart) = t₀ from x.time_val] using
      S.time_mem_survivalTimes (x : F.regularPart)
  have hlt (j : ℕ) : u j < b := by
    by_contra h
    exact hstop ((S.ordConnected_survivalTimes (x : F.regularPart)).out
      ht₀ (hu j) ⟨hstart,le_of_not_gt h⟩)
  let := hconnected b hb
  let p : SliceManifold F b n := Classical.choice inferInstance
  have hpb : b ∈ S.survivalTimes (p : F.regularPart) := by
    simpa only [show S.time (p : F.regularPart) = b from p.time_val] using
      S.time_mem_survivalTimes (p : F.regularPart)
  have hpn := worldline_survivalTimes_mem_nhdsWithin S (p : F.regularPart) hpb
  rw [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hb)] at hpn
  have hnear := ht.eventually hpn
  have hinside := ht.eventually (isOpen_interior.mem_nhds hb)
  obtain ⟨N,hNp,hNI⟩ := (hnear.and hinside).exists
  let a := u N
  have ha : a < b := hlt N
  have hInt : (interior I).OrdConnected :=
    (show Convex ℝ I from hI.convex).interior.ordConnected
  let d := S.sliceEDist a (S.survivalPoint (p : F.regularPart) a)
    (S.survivalPoint (x : F.regularPart) a)
  have hbound : ∀ᶠ j in atTop, S.sliceEDist (u j)
      (S.survivalPoint (p : F.regularPart) (u j))
      (S.survivalPoint (x : F.regularPart) (u j)) ≤ ENNReal.ofReal d.toReal := by
    filter_upwards [hnear,hinside,ht.eventually (Ioi_mem_nhds ha)] with j hjp hjI haj
    have hw : Icc a (u j) ⊆ interior I := hInt.out hNI hjI
    have hpw : Icc a (u j) ⊆ S.survivalTimes (p : F.regularPart) :=
      (S.ordConnected_survivalTimes (p : F.regularPart)).out hNp hjp
    have hxw : Icc a (u j) ⊆ S.survivalTimes (x : F.regularPart) :=
      (S.ordConnected_survivalTimes (x : F.regularPart)).out (hu N) (hu j)
    have hdist := worldline_pair_distance_nonincrease F hI hIn hcompat n p x haj.le
      hw hpw hxw (fun s hs => hconnected s (hw hs))
      (fun s hs => hcomplete s (hw hs)) hRic
    let := hconnected (u j) hjI
    have hf := worldline_pair_sliceEDist_ne_top F hI hIn hcompat n p x hjp (hu j)
    rw [← ENNReal.ofReal_toReal hf]
    exact ENNReal.ofReal_le_ofReal hdist
  obtain ⟨ε,hε,hext⟩ := worldline_continues_of_bounded_distance_to_complete_slice
    F hI hIn hcompat n x p u hu ht hb (hcomplete b hb) ENNReal.toReal_nonneg hbound
  exact hstop (hext ⟨by linarith,by linarith⟩)

end RicciFlow.VolumeDichotomy
