import RicciFlow.CheegerNaber2015.ConeExclusion.Conclusion.AnnularFilling
import RicciFlow.CheegerNaber2015.ConeExclusion.Conclusion.Rebase
import RicciFlow.CheegerNaber2015.RegularConvergence.FiniteCover.SplitCone

/-! Projective-plane exclusion from the aligned inverse on the annulus of a finite chart family. -/
noncomputable section
open Manifold Metric Set Filter
open scoped ContDiff Manifold Topology
namespace DifferentialGeometry
open HarmonicRadius Metric.SplitCone
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
variable {n k : ℕ} {J : Type*} [Finite J] {M : ℕ → Type} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
  {Z : Type} [MetricSpace Z] [CompactSpace Z]
local notation "U" => positiveRegion k Z
local notation "L" => fillingAnnulus k Z

/-- A single eventually aligned inverse on the compact annulus suffices. The prescribed
comparison maps can use an arbitrary marked limit point, including one far from the axis. -/
theorem not_projectivePlane_of_regularChartCover_inverse (hn : n = k + 3)
    (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (p : ∀ i, M i) (b : SplitCone k Z) (S : SmoothSurfaceLink n k Z) :
    letI := S.regionAtlas
    letI := S.regionManifold
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    ∀ (C : ExpandingPointedComparisons p b) (R : RegularChartFamily J U M g),
      IsRegularChartCover S.regionMetric R p C.map (Subtype.val '' L) →
      (∀ᶠ i in atTop, ∃ e : OpenPartialHomeomorph U (M i), L ⊆ e.source ∧
        ContMDiffOn (𝓡 n) (𝓡 n) ∞ e.symm e.target ∧ ∀ y ∈ L, ∃ j z,
        z ∈ closedBall (0 : Euc n) (R.inner j) ∧ e y = R.chart j i z ∧
          dist (R.model j z) y < 1 / 100000) →
      ¬ Nonempty (Z ≃ₜ Projectivization ℝ (Euc 3)) := by
  let := S.regionAtlas
  let := S.regionManifold
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro C R H hv
  obtain ⟨t, F, hF₀, ht, hF, hd⟩ := C.exists_exact_rebased_maps SplitCone.vertex
  have hobs (j : J) : ∀ᶠ i in atTop, ∀ z ∈ closedBall (0 : Euc n) (R.middle j),
      R.chart j i z ∈ ball (p i) (C.radius i) := by
    obtain ⟨B, hB⟩ := H.bounded j
    filter_upwards [hB, C.radius_top.eventually_gt_atTop B] with i hi hR z hz
    exact (hi z hz).trans_lt hR
  let ε := (1 / 100000 : ℝ)
  have hε : 0 < ε := by norm_num [ε]
  obtain ⟨i, ⟨e, he, hsm, hnear⟩, htD, hcmp, hdis, hobs, hmod⟩ :=
    (hv.and ((ht 2).and ((hF ε hε).and ((hd ε hε).and ((eventually_all.mpr hobs).and
      (eventually_all.mpr (fun j => H.comparison j ε hε))))))).exists
  have hw (y : U) (hy : y ∈ L) : e y ∈ ball (p i) (C.radius i) ∧
      dist (F i (e y)) (y : SplitCone k Z) ≤ 1 / 10000 := by
    obtain ⟨j, z, hz, hez, hey⟩ := hnear y hy
    have hz' : z ∈ closedBall (0 : Euc n) (R.middle j) :=
      closedBall_subset_closedBall (R.inner_lt j).le hz
    refine ⟨hez ▸ hobs j z hz', ?_⟩
    rw [hez]
    have h₁ := hcmp (R.chart j i z)
    have h₂ := hmod j z hz'
    rw [dist_comm] at h₂
    change dist (R.model j z : SplitCone k Z) (y : SplitCone k Z) < _ at hey
    have h₃ := dist_triangle4 (F i (R.chart j i z)) (C.map i (R.chart j i z))
      (R.model j z : SplitCone k Z) y.val
    dsimp [ε] at h₁ h₂
    linarith
  apply not_projectivePlane_of_aligned_annular_neighborhood (g i) (hg i) hn (t i) (F i) S e he hsm
    (hF₀ i) (fun x hx y hy => (hdis x (htD hx) y (htD hy)).trans (by norm_num [ε])) _ (fun y hy =>
      (hw y hy).2)
  intro y hy
  have htp : t i ∈ ball (p i) (C.radius i) := htD (mem_closedBall_self (by norm_num))
  have hle := (abs_le.mp (hdis (e y) (hw y hy).1 (t i) htp)).1
  rw [hF₀] at hle
  change dist (e y) (t i) ≤ 2
  dsimp [ε] at hle
  linarith [dist_triangle (F i (e y)) y.val SplitCone.vertex, (hw y hy).2,
    dist_vertex_le_of_mem_fillingAnnulus hy]

end DifferentialGeometry
