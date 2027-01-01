/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.JetAlgebra
import DifferentialGeometry.Analysis.Calculus.Inverse.RingBounds

/-! # Spatial derivative bounds for families in a moving chart

The external index can contain the scale, time and observation point. Every
derivative below keeps that index fixed. The bound is uniform along its filter.
-/

noncomputable section
open Filter Set
open scoped Topology ContDiff
namespace BryantLaw
variable {ι D E F G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Uniform bounds for the first `n` ordinary spatial jets, including the value. -/
def MovingJetBound (L : Filter ι) (p : ι → D) (n : ℕ) (u : ι → D → F) : Prop :=
  ∃ K ≥ (1 : ℝ), ∀ᶠ i in L, ∀ j ≤ n, ‖iteratedFDeriv ℝ j (u i) (p i)‖ ≤ K

namespace MovingJetBound
variable {L : Filter ι} {p : ι → D} {n : ℕ} {u : ι → D → F}

theorem mono (h : MovingJetBound L p n u) {m : ℕ} (hm : m ≤ n) : MovingJetBound L p m u := by
  obtain ⟨K,hK,h⟩ := h
  exact ⟨K,hK,h.mono fun _ hi j hj => hi j (hj.trans hm)⟩

theorem of_orders (h : ∀ j ≤ n, ∃ K : ℝ, ∀ᶠ i in L, ‖iteratedFDeriv ℝ j (u i) (p i)‖ ≤ K) :
    MovingJetBound L p n u := by
  classical
  choose K hK using fun j : Fin (n+1) => h j (by omega)
  let B := max 1 (∑ j, |K j|)
  refine ⟨B,le_max_left .., ?_⟩
  filter_upwards [eventually_all.mpr hK] with i hi
  intro j hj
  let a : Fin (n+1) := ⟨j, by omega⟩
  exact (hi a).trans ((le_abs_self _).trans ((Finset.single_le_sum
    (f := fun s => |K s|) (fun s _ => abs_nonneg _) (Finset.mem_univ a)).trans (le_max_right ..)))

theorem zero_iff : MovingJetBound L p 0 u ↔ ∃ K : ℝ, ∀ᶠ i in L, ‖u i (p i)‖ ≤ K := by
  constructor
  · rintro ⟨K,_,h⟩
    exact ⟨K,h.mono fun _ hi => by simpa using hi 0 le_rfl⟩
  · rintro ⟨K,h⟩
    apply of_orders
    intro j hj
    obtain rfl : j = 0 := by omega
    exact ⟨K,by simpa using h⟩

theorem congr (h : MovingJetBound L p n u) {v : ι → D → F}
    (he : ∀ᶠ i in L, u i =ᶠ[𝓝 (p i)] v i) : MovingJetBound L p n v := by
  obtain ⟨K,hK,h⟩ := h
  refine ⟨K,hK,?_⟩
  filter_upwards [h,he] with i hi hei
  intro j hj
  exact (hei.iteratedFDeriv ℝ j).eq_of_nhds ▸ hi j hj

theorem clm (h : MovingJetBound L p n u) (A : F →L[ℝ] G)
    (hs : ∀ᶠ i in L, ContDiffAt ℝ ∞ (u i) (p i)) :
    MovingJetBound L p n (fun i => A ∘ u i) := by
  obtain ⟨K,hK,h⟩ := h
  apply of_orders
  intro j hj
  refine ⟨‖A‖ * K,?_⟩
  filter_upwards [h,hs] with i hi hsi
  exact (A.norm_iteratedFDeriv_comp_left hsi (by simp)).trans
    (mul_le_mul_of_nonneg_left (hi j hj) (norm_nonneg _))

theorem add (h : MovingJetBound L p n u) {v : ι → D → F} (hv : MovingJetBound L p n v)
    (hs : ∀ᶠ i in L, ContDiffAt ℝ ∞ (u i) (p i) ∧ ContDiffAt ℝ ∞ (v i) (p i)) :
    MovingJetBound L p n (fun i y => u i y + v i y) := by
  obtain ⟨K,hK,h⟩ := h
  obtain ⟨J,hJ,hv⟩ := hv
  refine ⟨K+J,by linarith,?_⟩
  filter_upwards [h,hv,hs] with i hi hvi hsi
  intro j hj
  change ‖iteratedFDeriv ℝ j (u i + v i) (p i)‖ ≤ K + J
  rw [iteratedFDeriv_add_apply (hsi.1.of_le (by simp)) (hsi.2.of_le (by simp))]
  exact (norm_add_le ..).trans (add_le_add (hi j hj) (hvi j hj))

theorem bilinear {v : ι → D → E} (hu : MovingJetBound L p n u) (hv : MovingJetBound L p n v)
    (B : F →L[ℝ] E →L[ℝ] G)
    (hs : ∀ᶠ i in L, ContDiffAt ℝ ∞ (u i) (p i) ∧ ContDiffAt ℝ ∞ (v i) (p i)) :
    MovingJetBound L p n (fun i y => B (u i y) (v i y)) := by
  obtain ⟨A,hA,hu⟩ := hu
  obtain ⟨C,hC,hv⟩ := hv
  apply of_orders
  intro j hj
  refine ⟨‖B‖ * ∑ k ∈ Finset.range (j+1), (j.choose k : ℝ) * A * C, ?_⟩
  filter_upwards [hu,hv,hs] with i hui hvi hsi
  apply (BryantBlueprint.JetBoundAlong.norm_bilinear_at B hsi.1 hsi.2 j).trans
  gcongr with k hk
  · exact hui _ (by have := Finset.mem_range.mp hk; omega)
  · exact hvi _ (by omega)

end MovingJetBound
end BryantLaw
