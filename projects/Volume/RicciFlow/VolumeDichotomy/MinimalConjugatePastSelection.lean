/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Proposition22

/-! # The selected original rows and their geometry depend only on strict-past measures -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} {N : Type u} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M]
  [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- Every transported row at s<h queries the original kernel at negative time. -/
theorem transportedPoleMeasure_congr_past
    {μ ν : M → ℝ → Measure M} (heq : ∀ x t, t < 0 → μ x t = ν x t)
    {q h s : ℝ} (hh : h < q) (hs : s < h) (p : M) :
    transportedPoleMeasure hn μ q h p s = transportedPoleMeasure hn ν q h p s := by
  dsimp only [transportedPoleMeasure]
  rw [heq _ _ (div_neg_of_neg_of_pos (sub_neg.mpr hs) (sub_pos.mpr hh))]

/-- The physical comparison maps and rows are unchanged; only the model
moment term uses the measure family, and every one of those times is negative. -/
theorem CandidateCanonicalLimitWitness.retainsScalarBuffer_congr_past
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    {μ ν : M → ℝ → Measure M} (heq : ∀ x t, t < 0 → μ x t = ν x t)
    (n i : ℕ) (p : M) {q h : ℝ} (hq : 0 < q) (hs : h ≤ q / 2) (K U : Set M) :
    W.retainsScalarBuffer μ n i p hq hs K U ↔ W.retainsScalarBuffer ν n i p hq hs K U := by
  have hmeq (t : ℝ) (ht : t ∈ bufferWindow h n) :
      transportedPoleMeasure hn μ q h p t = transportedPoleMeasure hn ν q h p t := by
    have hden : 0 < 1/((n : ℝ)+2) := by positivity
    have hth : t < h := by have hu := ht.2; linarith
    exact transportedPoleMeasure_congr_past heq (hs.trans_lt (half_lt_self hq)) hth p
  unfold CandidateCanonicalLimitWitness.retainsScalarBuffer
  constructor
  · rintro ⟨hsource,hrest⟩
    refine ⟨hsource,?_⟩
    intro t ht
    rw [← hmeq t ht]
    exact hrest t ht
  · rintro ⟨hsource,hrest⟩
    refine ⟨hsource,?_⟩
    intro t ht
    rw [hmeq t ht]
    exact hrest t ht

variable {W : CandidateCanonicalLimitWitness (N := N) g f hn o}
  {μ ν : M → ℝ → Measure M} {p : ℕ → M} {hp : ∀ n, 0 < metricScalarAt g (p n)}
  {h : ℝ} {hh : 0 < h} {hs : ∀ n, h ≤ metricScalarAt g (p n) / 2} {R : ℝ}
  {extra : ℕ → Set M → ℕ → Prop}

/-- Reuse exactly the physical row/core/buffer selection, with its actual
moment comparison transferred across equality of the prescribed past rows. -/
def SelectedScalarRows.congr_past
    (A : SelectedScalarRows W μ p hp hh hs R extra)
    (heq : ∀ x t, t < 0 → μ x t = ν x t) : SelectedScalarRows W ν p hp hh hs R extra :=
  { A with retained := A.retained.mono fun n hret =>
      ⟨(W.retainsScalarBuffer_congr_past heq n (A.row n) (p n) (hp n) (hs n)
        (A.core n) (A.buffer n)).mp hret.1,hret.2⟩ }

/-- The regular pole geometry is literally the same object over the same
physical rows. This preserves the original-kernel SelectedScalarLimit result. -/
def SelectedScalarLimit.congr_past
    (Z : SelectedScalarLimit W μ p hp hh hs R extra)
    (heq : ∀ x t, t < 0 → μ x t = ν x t) : SelectedScalarLimit W ν p hp hh hs R extra :=
  ⟨Z.1.congr_past heq,Z.2⟩

@[simp] theorem SelectedScalarLimit.congr_past_limit
    (Z : SelectedScalarLimit W μ p hp hh hs R extra)
    (heq : ∀ x t, t < 0 → μ x t = ν x t) :
    (Z.congr_past heq).limit = Z.limit := rfl

end RicciFlow.VolumeDichotomy
