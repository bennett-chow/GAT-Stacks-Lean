/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the incoming heat rows.
-/
import TerminalRows
import LabelIsometry

/-! # Recover the distance before specifying the terminal completion -/

noncomputable section

open Metric GromovHausdorff
open Set Filter MeasureTheory Manifold Bundle ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow FCapacityReferenceVolumeRicciProof
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology BoundedContinuousFunction

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {V Z : Type} [TopologicalSpace V] [TopologicalSpace Z]
    [ChartedSpace F V] [ChartedSpace F Z]
    [IsManifold 𝓘(ℂ, F) ∞ V] [IsManifold 𝓘(ℂ, F) ∞ Z]
    [T2Space V] [T2Space Z] [SigmaCompactSpace V] [SigmaCompactSpace Z]
    [ConnectedSpace V] [ConnectedSpace Z]

private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩
private local instance : MeasurableSpace Z := borel Z
private local instance : BorelSpace Z := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, F)

local notation "vol" => riemannianVolumeMeasure II Z

variable {Y N W : Type} [TopologicalSpace Y] [TopologicalSpace N]

/-- Proper rows, the two extrema and the uniform limit. No choice of
target chart or of terminal open occurs. -/
def RowDistance {T τ : ℝ} (hτ : τ ∈ Ioo 0 T) (g : ℝ → SmoothRiemannianMetric II Z)
    (P : Z → N) (ρ : ℝ → N → Measure Z) (D : N → N → ℝ) : Prop :=
  TerminalRows hτ g P ρ ∧
    let G := fun s y z =>
      let : LocallyCompactSpace Z := Manifold.locallyCompact_of_finiteDimensional II
      let : PseudoMetricSpace Z := (g s).toPseudoMetricSpace
      nativeDiscCompletedGap (ρ s y) (ρ s z)
    (∀ s ∈ Ioo 0 T,
      let : LocallyCompactSpace Z := Manifold.locallyCompact_of_finiteDimensional II
      let : PseudoMetricSpace Z := (g s).toPseudoMetricSpace
      ∀ y z, IsGreatest (completedTestValues (ρ s y) (ρ s z)) (G s y z)) ∧
    (∀ y z, IsLUB ((fun s => G s y z) '' Ioo 0 T) (D y z)) ∧
    TendstoUniformly (fun s (w : N × N) => G s w.1 w.2)
      (fun w => D w.1 w.2) (𝓝[<] T) ∧
    (∀ y z, D y z = limUnder (𝓝[<] T) (fun s => G s y z))

/-- The induced distance is specified alongside the very marking
and family of slices that give the sharp bounds. -/
def MarkedTarget (T : ℝ) (g : ℝ → SmoothRiemannianMetric II Z)
    (p : Z → Y) (πC : Y → N) {S X : Type} [MetricSpace X]
    (i : S → X) (l : S → N) (D : N → N → ℝ) : Prop :=
  ∃ _ : CompactSpace X, ∃ _ : Nonempty X, ∃ e : X ≃ₜ N, (∀ x, e (i x) = l x) ∧
  (∀ u : X → N, Continuous u → (∀ x, u (i x) = l x) → u = e) ∧
  (∀ y z, dist (e.symm y) (e.symm z) = D y z) ∧
    ∃ L : ℝ → Slice.{0} X, (∀ t ∈ Ioo (-T) 0, Represents (g (T + t)) p πC e (L t)) ∧
      let mark := fun t => (L t).map
      let E := graphError mark
      let H₀ := fun t => ghDist (L t).space X
      let R₀ := fun t => ⨆ y, diam ((mark t) ⁻¹' {y})
      markedAt mark (𝓝[<] 0) ∧ (∀ t, H₀ t ≤ E t / 2 ∧ R₀ t ≤ E t) ∧
        Tendsto E (𝓝[<] 0) (𝓝 0) ∧ Tendsto H₀ (𝓝[<] 0) (𝓝 0) ∧
        Tendsto R₀ (𝓝[<] 0) (𝓝 0)

/-- Separate the consequences for the proper rows from the realization
of their distance on the specified completion. -/
theorem split_prescribed_heat {T τ : ℝ} {hτ : τ ∈ Ioo 0 T} {g : ℝ → SmoothRiemannianMetric II Z}
    {p : Z → Y} {πC : Y → N} {S X : Type} [MetricSpace X] {i : S → X} {l : S → N}
    (h : PrescribedHeat (F := F) hτ g p πC i l) :
    ∃ ρ D, RowDistance (F := F) hτ g (πC ∘ p) ρ D ∧ MarkedTarget (F := F) T g p πC i l D := by
  obtain ⟨cx, nx, e, he, hu, hQ, ρ, hp, hc, ht, hm, hs, hf, hv, hmark⟩ := h
  exact ⟨ρ, fun y z => dist (e.symm y) (e.symm z),
    ⟨⟨hQ, hp, hc, ht⟩, hm, hs, hf, hv⟩, cx, nx, e, he, hu, fun _ _ => rfl, hmark⟩

/-- The least upper bound uses only the proper clocks. The two extensions
of the rows to other real times can be unrelated. -/
theorem row_distance_unique {T τ : ℝ} {hτ : τ ∈ Ioo 0 T} {g : ℝ → SmoothRiemannianMetric II Z}
    {P : Z → N} (hd : DenseRange P)
    {ρ σ : ℝ → N → Measure Z} {D D' : N → N → ℝ}
    (hr : RowDistance (F := F) hτ g P ρ D) (hs : RowDistance (F := F) hτ g P σ D') : D = D' := by
  have he := terminal_rows_unique (F := F) hd hr.1 hs.1
  let G := fun (r : ℝ → N → Measure Z) s y z =>
    let : LocallyCompactSpace Z := Manifold.locallyCompact_of_finiteDimensional II
    let : PseudoMetricSpace Z := (g s).toPseudoMetricSpace
    nativeDiscCompletedGap (r s y) (r s z)
  funext y z
  have heq : (fun s => G ρ s y z) '' Ioo 0 T = (fun s => G σ s y z) '' Ioo 0 T := by
    apply Set.EqOn.image_eq
    intro s h
    dsimp only [G]
    rw [he s h]
  have hm : IsLUB ((fun s => G ρ s y z) '' Ioo 0 T) (D y z) := hr.2.2.1 y z
  rw [heq] at hm
  exact hm.unique (hs.2.2.1 y z)

omit [SigmaCompactSpace Z] in
/-- The target identifications forced by the open labels determine a
unique isometry, including at labels outside both opens. -/
theorem marked_target_isometry {T : ℝ} {g : ℝ → SmoothRiemannianMetric II Z}
    {p : Z → Y} {πC : Y → N} {S X : Type} [MetricSpace X] {i : S → X} {l : S → N}
    {S' X' : Type} [MetricSpace X'] {i' : S' → X'} {l' : S' → N}
    {D : N → N → ℝ} (h : MarkedTarget (F := F) T g p πC i l D)
    (h' : MarkedTarget (F := F) T g p πC i' l' D)
    (e : X ≃ₜ N) (he : ∀ x, e (i x) = l x) (e' : X' ≃ₜ N) (he' : ∀ x, e' (i' x) = l' x) :
    ∃! a : X ≃ᵢ X', ∀ x, e' (a x) = e x := by
  obtain ⟨_, _, b, _, hb, hd, _⟩ := h
  obtain ⟨_, _, b', _, hb', hd', _⟩ := h'
  have h₁ : e = b := Homeomorph.ext (congrFun (hb e e.continuous he))
  have h₂ : e' = b' := Homeomorph.ext (congrFun (hb' e' e'.continuous he'))
  subst b b'
  exact label_isometry e e' D hd hd'

end MMPCheck
end
