/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscLogStokes

/-! # Restrict Green to a relatively clopen part of a smooth piece -/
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

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- Restriction to a relatively open and closed part of a piece.
The missing center need not belong to the piece. -/
def nativeDiscPieceSplitContract : Prop :=
  ∀ {N : Type*} [NormedAddCommGroup N] [InnerProductSpace ℂ N] [FiniteDimensional ℂ N]
    [MeasurableSpace N] [BorelSpace N] (S A K : Set N) (x : N),
    A ⊆ S → (∀ y ∈ S, ∀ᶠ z in 𝓝[S] y, z ∈ A ↔ y ∈ A) →
    nativeDiscLogGreen S K x → nativeDiscLogGreen A K x

private lemma split_open {N : Type*} [MetricSpace N] {S A : Set N} (ha : A ⊆ S)
    (hl : ∀ y ∈ S, ∀ᶠ z in 𝓝[S] y, z ∈ A ↔ y ∈ A) :
    (∀ y ∈ S, y ∈ closure A → y ∈ A) ∧
      ∃ U : Set N, IsOpen U ∧ A ⊆ U ∧ ∀ y ∈ S, y ∉ A → Uᶜ ∈ 𝓝 y := by
  have h (y) (hy : y ∈ S) (hc : y ∈ closure A) : y ∈ A := by
    obtain ⟨z, hz, he⟩ := ((mem_closure_iff_frequently.mp hc).and_eventually
      (eventually_nhdsWithin_iff.mp (hl y hy))).exists
    exact (he (ha hz)).mp hz
  have h₁ : Disjoint (closure A) (S \ A) :=
    Set.disjoint_left.mpr fun _ hc hs => hs.2 (h _ hs.1 hc)
  have h₂ : Disjoint A (closure (S \ A)) := by
    refine Set.disjoint_left.mpr fun y hy hc => ?_
    obtain ⟨z, hz, he⟩ := ((mem_closure_iff_frequently.mp hc).and_eventually
      (eventually_nhdsWithin_iff.mp (hl y (ha hy)))).exists
    exact hz.2 ((he hz.1).mpr hy)
  obtain ⟨U, V, hu, hv, hau, hsv, hd⟩ :=
    separatedNhds_iff_disjoint.mpr (completely_normal h₁ h₂)
  refine ⟨h, U, hu, hau, fun y hy hn => ?_⟩
  exact mem_of_superset (hv.mem_nhds (hsv ⟨hy, hn⟩)) (fun _ hz hu' =>
    Set.disjoint_left.mp hd hu' hz)

section Localization

variable {N : Type*} [NormedAddCommGroup N] [InnerProductSpace ℂ N] {j : ℕ}
  {U S A K : Set N}

private lemma local_trace (v : N → Fin j → N) {f g : N → ℝ} {z : N}
    (h : f =ᶠ[𝓝 z] g) : nativeDiscPlaneTrace v f z = nativeDiscPlaneTrace v g z := by
  have he' := (h.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
  simp only [nativeDiscPlaneTrace, nativeDiscLevi, he']

private lemma local_product (v : N → Fin j → N) (f g : N → ℝ)
    (hu : IsOpen U) (hau : A ⊆ U) (hs : ∀ y ∈ S, y ∉ A → Uᶜ ∈ 𝓝 y)
    (z : N) (hz : z ∈ S) :
    U.indicator f z * nativeDiscPlaneTrace v (U.indicator g) z =
      U.indicator (fun y => f y * nativeDiscPlaneTrace v g y) z := by
  by_cases h : z ∈ A
  · have he : U.indicator g =ᶠ[𝓝 z] g := by
      filter_upwards [hu.mem_nhds (hau h)] with y hy
      exact indicator_of_mem hy _
    rw [indicator_of_mem (hau h), indicator_of_mem (hau h), local_trace v he]
  have hn : z ∉ U := mem_of_mem_nhds (hs z hz h)
  rw [indicator_of_notMem hn, indicator_of_notMem hn, zero_mul]

private lemma local_smooth (f : N → ℝ) (hu : IsOpen U)
    (hau : A ⊆ U) (hs : ∀ y ∈ S, y ∉ A → Uᶜ ∈ 𝓝 y)
    (hf : ∀ y ∈ A, ContDiffAt ℝ ∞ f y) (z : N) (hz : z ∈ S) :
    ContDiffAt ℝ ∞ (U.indicator f) z := by
  by_cases h : z ∈ A
  · apply (hf z h).congr_of_eventuallyEq
    filter_upwards [hu.mem_nhds (hau h)] with y hy
    exact indicator_of_mem hy _
  apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
  filter_upwards [hs z hz h] with y hy
  exact indicator_of_notMem hy _

private lemma local_green [MeasurableSpace N] [BorelSpace N]
    {μ : Measure N} {v : N → Fin j → N} (hμ : ∀ᵐ z ∂μ, z ∈ S)
    (ha : A ⊆ S) (hu : IsOpen U) (hau : A ⊆ U) (hs : ∀ y ∈ S, y ∉ A → Uᶜ ∈ 𝓝 y)
    (hc : nativeDiscCompactGreen μ v S K) : nativeDiscCompactGreen (μ.restrict U) v A K := by
  intro f g hf hg hd
  let T := nativeDiscPlaneTrace v
  obtain ⟨D, hD, hsub, hmem⟩ := hd
  have hd' : ∃ D : Set N, IsCompact D ∧ D ⊆ S ∩ interior K ∧
      ∀ z ∈ S, U.indicator g z ≠ 0 → z ∈ D := by
    refine ⟨D, hD, hsub.trans (inter_subset_inter ha Subset.rfl), ?_⟩
    intro z hz hn
    by_cases h : z ∈ A
    · rw [indicator_of_mem (hau h)] at hn
      exact hmem z h hn
    exact (hn (indicator_of_notMem (mem_of_mem_nhds (hs z hz h)) _)).elim
  obtain ⟨h₁, h₂, h₃⟩ := hc (U.indicator f) (U.indicator g) (local_smooth f hu hau hs hf)
    (local_smooth g hu hau hs hg) hd'
  have h (u w : N → ℝ) :
      (fun z => U.indicator u z * T (U.indicator w) z) =ᵐ[μ]
        U.indicator (fun z => u z * T w z) :=
    hμ.mono fun z hz => local_product v u w hu hau hs z hz
  refine ⟨(integrable_indicator_iff hu.measurableSet).mp (h₁.congr (h f g)),
    (integrable_indicator_iff hu.measurableSet).mp (h₂.congr (h g f)), ?_⟩
  rw [← integral_indicator hu.measurableSet, ← integral_indicator hu.measurableSet]
  exact (integral_congr_ae (h f g)).symm.trans (h₃.trans (integral_congr_ae (h g f)))

end Localization

/-- Separate the two parts by disjoint open neighborhoods. On the piece
both indicator extensions are smooth, and the localized measure sees
every sufficiently small ball at each retained center. -/
theorem native_disc_piece_split : nativeDiscPieceSplitContract := by
  intro N _ _ _ _ _ S A K x ha hl h
  obtain ⟨μ, j, c, v, hμ, hS, hj, hc, hm, hv, hd, hg, F, hf, hn, he⟩ := h
  obtain ⟨hcl, U, hu, hau, hs⟩ := split_open ha hl
  refine ⟨μ.restrict U, j, c, v, inferInstance, ?_, hj, hc, hm, ae_restrict_of_ae hv, ?_,
    local_green hS ha hu hau hs hg, F, hf, fun z hz => hn z (ha hz),
    fun z hz hne => hcl z (he z (closure_mono ha hz) hne) hz⟩
  · filter_upwards [ae_restrict_of_ae hS, ae_restrict_mem hu.measurableSet] with z hz hz'
    by_contra h'
    exact (show z ∉ U from mem_of_mem_nhds (hs z hz h')) hz'
  filter_upwards [hd.filter_mono (nhdsWithin_mono x ha), self_mem_nhdsWithin] with y hy hy'
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds (hau hy'))
  filter_upwards [hy, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with t ht ht'
  have hsub := (Metric.ball_subset_ball (x := y) (le_of_lt ht')).trans hr'
  rw [Measure.real, Measure.restrict_apply Metric.isOpen_ball.measurableSet,
    inter_eq_self_of_subset_left hsub]
  exact ht

end DifferentialGeometry.PDE.RicciFlow
end
