/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.GoodAnnuli.MovingPoints
import RicciFlow.CheegerNaber2015.FourManifold.RadialConnected.Original
import RicciFlow.CheegerNaber2015.FourManifold.RadialConnected.Comparisons

/-! A connected source collar reaches a complete sphere in any genuine pointed limit. -/
noncomputable section
open Set Manifold MeasureTheory Metric Filter
open scoped Topology ContDiff Manifold ENNReal
namespace DifferentialGeometry.FourManifold
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Curvature Integral.Measure
  Tensor0SBundle
local notation "V₄" => EuclideanSpace ℝ (Fin 4)
variable {M : ℕ → Type} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace V₄ (M i)]
  [∀ i, IsManifold (𝓡 4) ∞ (M i)] [∀ i, T2Space (M i)]
  [∀ i, T2Space (TangentBundle (𝓡 4) (M i))] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, ConnectedSpace (M i)]
private local instance (i : ℕ) : MeasurableSpace (M i) := borel _
private local instance (i : ℕ) : BorelSpace (M i) := ⟨rfl⟩

/-- On a compact metric set, continuous two-valued functions have a uniform positive
separation scale between their two fibers. -/
theorem exists_radius_of_continuousOn_bool {Y : Type*} [MetricSpace Y] {A : Set Y}
    (hA : IsCompact A) (f : Y → Bool) (hf : ContinuousOn f A) :
    ∃ ε > (0 : ℝ), ∀ x ∈ A, ∀ y ∈ A, dist x y < ε → f x = f y := by
  let k (v : Bool) : ℝ := if v then 1 else 0
  have hk : Continuous k := continuous_of_discreteTopology
  obtain ⟨ε,hε,h⟩ := Metric.uniformContinuousOn_iff.mp
    (hA.uniformContinuousOn_of_continuous (hk.comp_continuousOn hf)) 1 zero_lt_one
  refine ⟨ε,hε,?_⟩
  intro x hx y hy hxy
  have hh := h x hx y hy hxy
  change dist (k (f x)) (k (f y)) < 1 at hh
  cases h₁ : f x <;> cases h₂ : f y <;> simp_all [k,Real.dist_eq]

/-- For some uniformly positive radius in the marked limit, all points of its sphere
have the same value under any continuous two-valued function of the enclosing annulus. -/
theorem exists_sphere_with_constant_annular_colors
    (g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (p : ∀ i, M i) (hR : ∀ᶠ i in atTop, ∀ z,
      Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ 3)
    {v : ℝ} (hv : 0 < v) (hvol : ∀ i, ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 4) _ (g i)
      (riemannianBallOf (g i) (p i) 1)) {Y : Type*} [MetricSpace Y] [ProperSpace Y] (b : Y) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    TendstoPointedGromovHausdorff M p b →
    ∃ l > (0 : ℝ), ∃ r ∈ Icc l (1 / 4 : ℝ), (∃ y : Y, dist y b ∈ Icc (l / 4) (3 / 4)) ∧
      ∀ f : Y → Bool,
      ContinuousOn f {x | dist x b ∈ Icc (l / 8) 1} →
      ∀ x, dist x b = r → ∀ y, dist y b = r → f x = f y := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, ProperSpace (M i) := fun i => (hg i).properSpace_toPseudoMetricSpace
  intro hGH
  obtain ⟨l,hl,H⟩ := exists_uniform_connected_collar_scale hv (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨σ,hσ,⟨C⟩⟩ := hGH.exists_expandingPointedComparisons
  obtain ⟨τ,hτ,hτall⟩ := extraction_forall_of_eventually
    (fun _ : ℕ => hσ.tendsto_atTop.eventually hR)
  let a := σ ∘ τ
  have hV (i : ℕ) : v ≤ (riemannianVolumeMeasure (𝓡 4) _ (g i)).real
      (riemannianBallOf (g i) (p i) 1) := by
    let μ := riemannianVolumeMeasure (𝓡 4) _ (g i)
    let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
    have ht : μ (riemannianBallOf (g i) (p i) 1) ≠ ⊤ := by
      rw [riemannianBallOf_eq_toPseudoMetricSpace_ball]
      exact measure_ball_ne_top
    simpa only [Measure.real,μ,ENNReal.toReal_ofReal hv.le] using ENNReal.toReal_mono ht (hvol i)
  choose s hlo hhi K hK hin hout using fun i =>
    H _ (g (a i)) (hg _) (hτall i) (p _) (hV _)
  obtain ⟨r,hr,ζ,hζ,hlim⟩ := isCompact_Icc.tendsto_subseq (fun i => And.intro (hlo i) (hhi i))
  let D := (C.reindex τ hτ).reindex ζ hζ
  choose q hq using fun i => (hK i).nonempty
  have hn (i : ℕ) : l / 4 ≤ dist (q i) (p (a i)) ∧ dist (q i) (p (a i)) ≤ 3 / 4 := by
    have H := hout i (hq i)
    change s i / 4 ≤ dist (q i) (p (a i)) ∧ dist (q i) (p (a i)) ≤ 3 * s i at H
    exact ⟨by linarith [H.1,hlo i],by linarith [H.2,hhi i]⟩
  obtain ⟨_,y,_,hy,hy',_⟩ :=
    (hGH.comp (hσ.comp hτ).tendsto_atTop).exists_subseq_at_annular_points hn
  refine ⟨l,hl,r,hr,⟨y,hy,hy'⟩,?_⟩
  intro f hf
  let T := {x : Y | dist x b ∈ Icc (l / 8) 1}
  have hT : IsCompact T := (isCompact_closedBall b 1).of_isClosed_subset
    (isClosed_Icc.preimage (continuous_id.dist continuous_const)) (fun _ hx => hx.2)
  obtain ⟨ε,hε,hf'⟩ := exists_radius_of_continuousOn_bool hT f hf
  exact D.constant_on_sphere_of_connected_collars hl hr hlim (fun i => ⟨hlo _,hhi _⟩)
    (fun i => (hK (ζ i)).isPreconnected) (fun i x h₁ h₂ => hin (ζ i) ⟨h₁,h₂⟩)
    (fun i x hx => hout (ζ i) hx) f hε hf'

end DifferentialGeometry.FourManifold
