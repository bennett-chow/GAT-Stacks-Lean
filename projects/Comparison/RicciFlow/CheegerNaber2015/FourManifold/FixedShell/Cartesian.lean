/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.FixedShell.Marked
import RicciFlow.CheegerNaber2015.FourManifold.ShellPullback.Uniform

/-! Cartesian C¹ control for the genuine original fixed-window shells. -/
noncomputable section
open Manifold Metric Set Filter TopologicalSpace MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.FourManifold
open HarmonicRadius Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Integral.Measure Metric.SplitCone DifferentialGeometry.Geometry
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
local notation "E" => Coordinates 4
variable {M : ℕ → Type} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold (𝓡 4) ∞ (M i)] [∀ i, T2Space (M i)]
  [∀ i, T2Space (TangentBundle (𝓡 4) (M i))] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, ConnectedSpace (M i)]
private local instance (i : ℕ) : MeasurableSpace (M i) := borel _
private local instance (i : ℕ) : BorelSpace (M i) := ⟨rfl⟩

/-- The round Cartesian cover of the original marked smooth embeddings has metric and
first derivative uniformly close to the flat coefficients on the full closed annulus. -/
theorem exists_cartesian_roundShell_subsequence_of_fixed_window
    (g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (p : ∀ i, M i) {δ : ℕ → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hδ₀ : Tendsto δ atTop (𝓝 0))
    (hRic : ∀ i z, Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ 3 * δ i)
    {v : ℝ} (hv : 0 < v) (hvol : ∀ i, ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 4) _ (g i)
      (riemannianBallOf (g i) (p i) 1))
    (hpin : Tendsto (fun i => logVolumeRatio (g i) (δ i) (p i) 4 -
      logVolumeRatio (g i) (δ i) (p i) (1 / 4)) atTop (𝓝 0))
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] (b : Y) (R : RoundRadialModel b)
    {a u : ℝ} (ha : 0 < a) (hau : a ≤ u) (hu : u < 4) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    ∀ _C : ExpandingPointedComparisons p b,
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ e : ∀ i, PartialDiffeomorph J (𝓡 4)
      (positiveRadius × R.quotient.Q) (M (σ i)) ∞,
      ∀ ε > 0, ∀ᶠ i in atTop,
        IsMarkedC1RoundShellApproximation R.quotient (g (σ i)) (p (σ i)) a u ε (e i) := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro C
  obtain ⟨σ,hσ,e,hC1,hF⟩ := exists_marked_C1_roundShell_subsequence_of_fixed_window g hg p hδ hδ₀
    hRic hv hvol hpin b R ha hau hu C
  let Q := R.quotient
  let K := {z : E | a ≤ ‖z‖} ∩ closedBall 0 u
  have hc : IsCompact K := (isCompact_closedBall _ _).inter_left
    (isClosed_le continuous_const continuous_norm)
  have hp : K ⊆ (puncturedFourSpace : Set E) := fun z hz =>
    norm_ne_zero_iff.mp (ha.trans_le hz.1).ne'
  have hmap : MapsTo (roundShellCover Q) K (roundShell Q a u) := by
    intro z hz
    change a ≤ (roundShellCover Q z).1.val ∧ (roundShellCover Q z).1.val ≤ u
    rw [roundShellCover_radius Q (x := z) (hp hz)]
    exact ⟨hz.1,by simpa using hz.2⟩
  obtain ⟨hG,hDG⟩ := hC1 (roundShellCover Q) _ _ puncturedFourSpace.isOpen
    (roundShellCover_smooth Q) hc hp hmap
  refine ⟨σ,hσ,e,fun ε hε => ?_⟩
  filter_upwards [hF ε hε,Metric.tendstoUniformlyOn_iff.mp hG ε hε,
    Metric.tendstoUniformlyOn_iff.mp hDG ε hε] with i hi hi₀ hi₁
  refine ⟨hi,fun x hx hx' => ?_⟩
  have hK : x ∈ K := ⟨hx,by simpa using hx'⟩
  have he := hi₀ x hK
  have hd := hi₁ x hK
  rw [pullbackMetricCoefficients_roundShellCover Q (hp hK)] at he
  rw [fderiv_pullbackMetricCoefficients_roundShellCover Q (hp hK)] at hd
  exact ⟨by simpa only [dist_eq_norm,norm_sub_rev] using he,
    by simpa only [dist_zero_right,dist_zero_left] using hd⟩

end DifferentialGeometry.FourManifold
