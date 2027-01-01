/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingResidual

/-! # Two inverse maps in the ambient resolution chart -/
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

/-- A complex parametrization in an ambient open, including a
local inverse defined and smooth in the ambient space. -/
def nativeDiscMarkingPatch {N : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N]
    (S : Set N) (y : N) (j : ℕ) : Prop :=
  let D := EuclideanSpace ℂ (Fin j)
  ∃ (G : D → N) (L : N → D),
    G 0 = y ∧ L y = 0 ∧ ContDiffAt ℂ 2 G 0 ∧ ContDiffAt ℂ 2 L y ∧
    (∀ᶠ z in 𝓝 (0 : D), G z ∈ S ∧ L (G z) = z) ∧
    ∀ᶠ w in 𝓝[S] y, G (L w) = w

/-- Transport the fixed dimension through the local return and
the ambient chart at a possibly missing point of the piece. -/
def nativeDiscMarkingPatchContract : Prop :=
  ∀ {N : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N]
    {Y : Type*} [TopologicalSpace Y] {n j : ℕ}
    (A : Set Y) (R : Set (Fin n → ℂ)) (u : Y → Fin n → ℂ) (y : Y)
    (a b : OpenPartialHomeomorph Y N) (U : Set N) (r : (Fin n → ℂ) → N) (f : N → Fin n → ℂ),
    y ∈ A → u y ∈ R → y ∈ a.source → y ∈ b.source → U ∈ 𝓝 (b y) →
    ContDiffAt ℂ 2 (b ∘ a.symm) (a y) →
    r (u y) = a y → ContDiffAt ℂ 2 r (u y) →
    (∀ᶠ w in 𝓝[A] y, r (u w) = a w) →
    (∀ᶠ w in 𝓝[R] (u y), a.symm (r w) ∈ A ∧ u (a.symm (r w)) = w) →
    ContDiffAt ℂ 2 f (b y) → (∀ᶠ z in 𝓝 (b y), b.symm z ∈ A → f z = u (b.symm z)) →
    nativeDiscMarkingPatch R (u y) j →
    nativeDiscMarkingPatch (U ∩ b.symm ⁻¹' {w ∈ A | u w ∈ R}) (b y) j

/-- Use the return map in a chart centered on the piece. The
forward and reverse identities are local in the new ambient chart. -/
theorem native_disc_marking_patch : nativeDiscMarkingPatchContract := by
  intro N _ _ Y _ n j A R u y a b U r f hy hm ha hb hu hba hr hdr hleft hright hf hfu hp
  obtain ⟨G, L, hG, hL, hg, hl, h₁, h₂⟩ := hp
  let W := fun z => a.symm (r (G z))
  let J := b ∘ W
  let K := L ∘ f
  let S := U ∩ b.symm ⁻¹' {w ∈ A | u w ∈ R}
  have hw : W 0 = y := by rw [show W 0 = a.symm (r (G 0)) from rfl, hG, hr, a.left_inv ha]
  have hj : J 0 = b y := by rw [show J 0 = b (W 0) from rfl, hw]
  have he : f (b y) = u y := by
    simpa only [b.left_inv hb] using hfu.self_of_nhds (by rwa [b.left_inv hb])
  have hrg : ContDiffAt ℂ 2 (r ∘ G) 0 := (hG.symm ▸ hdr : ContDiffAt ℂ 2 r (G 0)).comp 0 hg
  have hr₀ : (r ∘ G) 0 = a y := by rw [Function.comp_apply, hG, hr]
  have hJ : ContDiffAt ℂ 2 J 0 := by
    rw [← hr₀] at hba
    exact hba.comp 0 hrg
  have hK : ContDiffAt ℂ 2 K (b y) :=
    (he.symm ▸ hl : ContDiffAt ℂ 2 L (f (b y))).comp _ hf
  refine ⟨J, K, hj, by rw [show K (b y) = L (f (b y)) from rfl, he, hL], hJ, hK, ?_, ?_⟩
  · have ht : Tendsto G (𝓝 0) (𝓝[R] (u y)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hG ▸ hg.continuousAt.tendsto, h₁.mono fun _ h => h.1⟩
    have ht' : Tendsto J (𝓝 0) (𝓝 (b y)) := hj ▸ hJ.continuousAt.tendsto
    have hw' : Tendsto W (𝓝 0) (𝓝 y) := by
      have h := (a.continuousAt_symm (a.map_source ha)).tendsto
      rw [a.left_inv ha] at h
      exact h.comp (hr₀ ▸ hrg.continuousAt.tendsto : Tendsto (r ∘ G) (𝓝 0) (𝓝 (a y)))
    filter_upwards [ht.eventually hright, h₁, ht'.eventually hfu, ht' hu,
      hw' (b.open_source.mem_nhds hb)] with z hz hg' hff hzU hwz
    have hin : W z ∈ A := hz.1
    have hu' : u (W z) = G z := hz.2
    have hi : b.symm (J z) = W z := b.left_inv hwz
    refine ⟨⟨hzU, ?_⟩, ?_⟩
    · change b.symm (J z) ∈ A ∧ u (b.symm (J z)) ∈ R
      rw [hi, hu']
      exact ⟨hin, hg'.1⟩
    change L (f (J z)) = z
    rw [hff (hi.symm ▸ hin), hi, hu', hg'.2]
  have ht : Tendsto b.symm (𝓝[S] b y) (𝓝[A] y) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h := (b.continuousAt_symm (b.map_source hb)).tendsto
      rw [b.left_inv hb] at h
      exact h.mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact hz.2.1
  have ht' : Tendsto f (𝓝[S] b y) (𝓝[R] (u y)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (he ▸ hf.continuousAt.tendsto : Tendsto f (𝓝 (b y)) (𝓝 (u y))).mono_left
        nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hfu.filter_mono nhdsWithin_le_nhds] with z hz he'
    rw [he' hz.2.1]
    exact hz.2.2
  filter_upwards [self_mem_nhdsWithin, ht.eventually hleft, ht'.eventually h₂,
    hfu.filter_mono nhdsWithin_le_nhds, ht (nhdsWithin_le_nhds (a.open_source.mem_nhds ha)),
    nhdsWithin_le_nhds (b.open_target.mem_nhds (b.map_source hb))] with z hz hL' hG' he' haz hbz
  change b (a.symm (r (G (L (f z))))) = z
  rw [hG', he' hz.2.1, hL', a.left_inv haz, b.right_inv hbz]

end DifferentialGeometry.PDE.RicciFlow
end
