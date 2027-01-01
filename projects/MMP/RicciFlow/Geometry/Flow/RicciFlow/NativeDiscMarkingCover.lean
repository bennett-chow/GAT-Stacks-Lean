/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingSheets

/-! # A countable cover by bounded inverse graphs -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

/-- Countably many open sheets, with exact relative images and
a single multiplicity bound for each of finitely many projections. -/
def nativeDiscMarkingSheetCover {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S U : Set E) (x : E) : Prop :=
  ∃ (j m N : ℕ) (p : Fin m → E → EuclideanSpace ℂ (Fin j)) (K : Set E),
    let D := EuclideanSpace ℂ (Fin j)
    0 < j ∧ IsCompact K ∧ K ⊆ U ∧ K ∈ 𝓝 x ∧
    (∀ i, ∀ z ∈ K, ContDiffAt ℂ 2 (p i) z) ∧
    ∃ (t : Set E) (i : t → Fin m) (O : t → Set E) (W : t → Set D) (G : t → D → E),
      t.Countable ∧ K ∩ S ⊆ ⋃ a, O a ∧
      (∀ a, IsOpen (O a) ∧ IsOpen (W a) ∧ G a '' W a = S ∩ O a ∧
        (∀ z ∈ O a, ContDiffAt ℂ 2 (p (i a)) z) ∧
        ∀ b ∈ W a, ContDiffAt ℂ 2 (G a) b ∧ ‖fderiv ℂ (G a) b‖ ≤ 3 ∧
          p (i a) (G a b) = b) ∧
      ∀ l (b : D) (B : Set E),
        (∀ z ∈ B, ∃ a, i a = l ∧ b ∈ W a ∧ G a b = z) →
        B.Finite ∧ B.ncard ≤ N

/-- Pass to regular graph neighborhoods without assuming the
smooth piece closed at any missing point. -/
def nativeDiscMarkingCoverContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (S U : Set E) (x : E), nativeDiscMarkingLocalGraphs S U x → nativeDiscMarkingSheetCover S U x

private lemma open_graph {D F : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (S : Set F) (z : F) (p : F → D) (G : D → F)
    (hp : ContDiffAt ℂ 2 p z) (he : G (p z) = z) (hg : ContDiffAt ℂ 2 G (p z))
    (hle : ‖fderiv ℂ G (p z)‖ ≤ 2) (hs : ∀ᶠ a in 𝓝 (p z), G a ∈ S ∧ p (G a) = a)
    (hr : ∀ᶠ w in 𝓝[S] z, G (p w) = w) :
    ∃ (O : Set F) (W : Set D), z ∈ O ∧ IsOpen O ∧ IsOpen W ∧ G '' W = S ∩ O ∧
      (∀ w ∈ O, ContDiffAt ℂ 2 p w) ∧
      ∀ b ∈ W, ContDiffAt ℂ 2 G b ∧ ‖fderiv ℂ G b‖ ≤ 3 ∧ p (G b) = b := by
  obtain ⟨V, hV, hVo, hz⟩ := mem_nhds_iff.mp
    ((hp.eventually (by decide)).and (eventually_nhdsWithin_iff.mp hr))
  have hn : ∀ᶠ b in 𝓝 (p z), ‖fderiv ℂ G b‖ < 3 :=
    (hg.fderiv_right (m := 1) (by decide)).continuousAt.norm.eventually
      (gt_mem_nhds (show ‖fderiv ℂ G (p z)‖ < 3 by linarith))
  have hv : ∀ᶠ b in 𝓝 (p z), G b ∈ V :=
    hg.continuousAt.preimage_mem_nhds (hVo.mem_nhds (by rwa [he]))
  obtain ⟨W, hW, hWo, hw⟩ := mem_nhds_iff.mp
    ((hg.eventually (by decide)).and (hn.and (hs.and hv)))
  refine ⟨V ∩ p ⁻¹' W, W, ⟨hz, hw⟩, ?_, hWo, ?_, fun _ h => (hV h.1).1, ?_⟩
  · apply isOpen_iff_mem_nhds.mpr
    intro w h
    exact inter_mem (hVo.mem_nhds h.1)
      ((hV h.1).1.continuousAt.preimage_mem_nhds (hWo.mem_nhds h.2))
  · ext w
    constructor
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨_, _, ⟨hs', he'⟩, hv'⟩ := hW hb
      exact ⟨hs', hv', show p (G b) ∈ W by rwa [he']⟩
    · exact fun h => ⟨p w, h.2.2, (hV h.2.1).2 h.1⟩
  · intro b hb
    obtain ⟨hd, hn', ⟨_, he'⟩, _⟩ := hW hb
    exact ⟨hd, hn'.le, he'⟩

/-- Restrict all local inverses to open graphs, take a countable
subcover and use each graph as a section at every point of its domain. -/
theorem native_disc_marking_cover : nativeDiscMarkingCoverContract := by
  classical
  intro E _ _ _ S U x h
  obtain ⟨j, m, N, p, K, hj, hK, hku, hkx, hp, hg, hcnt⟩ := h
  let D := EuclideanSpace ℂ (Fin j)
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  have hex (z : ↥(K ∩ S)) : ∃ i, ∃ (G : D → E) (O : Set E) (W : Set D),
      z.val ∈ O ∧ IsOpen O ∧ IsOpen W ∧ G '' W = S ∩ O ∧
      (∀ w ∈ O, ContDiffAt ℂ 2 (p i) w) ∧
      ∀ b ∈ W, ContDiffAt ℂ 2 G b ∧ ‖fderiv ℂ G b‖ ≤ 3 ∧ p i (G b) = b := by
    obtain ⟨i, G, he, hd, hn, hs, hr⟩ := hg z z.property
    exact ⟨i, G, open_graph S z (p i) G (hp i z z.property.1) he hd hn hs hr⟩
  choose i G O W hO using hex
  let f := fun z : E => if hz : z ∈ K ∩ S then O ⟨z, hz⟩ else ∅
  have hf : ∀ z ∈ K ∩ S, f z ∈ 𝓝[K ∩ S] z := by
    intro z hz
    rw [show f z = O ⟨z, hz⟩ from dite_eq_left hz]
    exact nhdsWithin_le_nhds ((hO ⟨z, hz⟩).2.1.mem_nhds (hO _).1)
  obtain ⟨t, ht, htc, hcov⟩ :=
    TopologicalSpace.countable_cover_nhdsWithin hf
  let e := fun a : t => (⟨a.val, ht a.property⟩ : ↥(K ∩ S))
  refine ⟨j, m, N, p, K, hj, hK, hku, hkx, hp, t, i ∘ e, O ∘ e, W ∘ e, G ∘ e,
    htc, ?_, fun a => (hO (e a)).2, ?_⟩
  · intro z hz
    obtain ⟨a, ha, hza⟩ := mem_iUnion₂.mp (hcov hz)
    rw [show f a = O ⟨a, ht ha⟩ from dite_eq_left (ht ha)] at hza
    exact mem_iUnion.mpr ⟨⟨a, ha⟩, hza⟩
  intro l b B hB
  have hS (a : t) (u : D) (hu : u ∈ W (e a)) : G (e a) u ∈ S := by
    have hh : G (e a) u ∈ S ∩ O (e a) := by
      rw [← (hO (e a)).2.2.2.1]
      exact ⟨u, hu, rfl⟩
    exact hh.1
  apply hcnt l b B
  · intro z hz
    obtain ⟨a, _, hb, rfl⟩ := hB z hz
    exact hS a b hb
  intro z hz
  obtain ⟨a, rfl, hb, rfl⟩ := hB z hz
  have hG := (hO (e a)).2.2.2.2.2
  refine ⟨(hG b hb).2.2, G (e a), rfl, (hG b hb).1.differentiableAt (by decide), ?_⟩
  filter_upwards [(hO (e a)).2.2.1.mem_nhds hb] with u hu
  exact ⟨hS a u hu, (hG u hu).2.2⟩

end DifferentialGeometry.PDE.RicciFlow
end
