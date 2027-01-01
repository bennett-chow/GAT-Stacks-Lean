/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedTubeRadius
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedUniformMass

/-! # Small-ball probabilities for all compact model labels near the reference slice -/
noncomputable section
open Set Filter Metric MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Topology ENNReal NNReal Manifold
universe u v
namespace BryantBlueprint.PhysicalSourceSlabs
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {P : Type v} [MetricSpace P] {o : P} {u₀ η : ℝ} {z : ℕ → P → S.Space}
  {U : ℕ → Set S.Space}

/-- The initial majority, geometry of original bounded balls and one common
positive time buffer yield true uniform positive mass at every translated model
label in a compact test ball. The mass and time window may depend on the test. -/
theorem OriginalTubeTests.exists_original_ball_mass (T : B.OriginalTubeTests o u₀ η z U)
    (hu₀ : u₀ < 0) (hη : 0 < η) (c : ℕ → ℝ) (hc : Tendsto c atTop (𝓝 u₀))
    (hU : ∀ᶠ j in atTop, ∃ h : c j ∈ physicalWindow j,
      1 / 2 ≤ ((B.measures j).probability ⟨c j, h⟩).toMeasure.real (U j))
    (D r : ℝ) (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ m : ℝ≥0∞, 0 < m ∧ ∀ᶠ j in atTop,
      ∀ s : physicalWindow j, |(s : ℝ)-u₀| ≤ δ → ∀ x ∈ closedBall o D,
      m ≤ ((B.measures j).probability s).toMeasure
        (riemannianBallOf (M := S.Space) (R.physicalMetricFamily (B.index j) s) (z j x) r) := by
  classical
  obtain ⟨C,K,hcurv⟩ := T.curvature
  let q := min 1 ((|C|+1)⁻¹)
  have hq : 0 < q := lt_min one_pos (inv_pos.mpr (by positivity))
  have hq₁ : q ≤ 1 := min_le_left _ _
  have hqi : |C|+1 ≤ q⁻¹ := by
    simpa only [inv_inv] using inv_anti₀ hq (min_le_right 1 ((|C|+1)⁻¹))
  have hRm : C ≤ (q^2)⁻¹ := by
    rw [← inv_pow]
    nlinarith [le_abs_self C,abs_nonneg C,sq_nonneg (q⁻¹-1)]
  obtain ⟨I,hcover⟩ := T.cover (q/4) (by positivity)
  obtain ⟨b,hI⟩ := I.finite_toSet.isBounded.subset_closedBall o
  obtain ⟨A₁,hA₁⟩ := T.bounded D
  obtain ⟨A₂,hA₂⟩ := T.bounded b
  obtain ⟨ρ,hρ,hrad⟩ := T.exists_original_radius hη
  let e := min (η/2) (-u₀/2)
  have he : 0 < e := lt_min (half_pos hη) (half_pos (neg_pos.mpr hu₀))
  have heη : e ≤ η/2 := min_le_left _ _
  have hneg : u₀+e < 0 := by linarith [show e ≤ -u₀/2 from min_le_right _ _]
  let A := max 0 (A₁+A₂+q/2)
  obtain ⟨δ,hδ,m,hm,hstage⟩ := B.exists_uniform_original_sample_mass he hneg I hq hq₁
    hr (half_pos hρ) (abs_nonneg K) (le_max_left 0 (A₁+A₂+q/2))
  have hcl : Tendsto (fun j => |c j-u₀|) atTop (𝓝 0) := by
    simpa only [sub_self,abs_zero] using (hc.sub_const u₀).abs
  refine ⟨δ,hδ,m,hm,?_⟩
  filter_upwards [hU,hcl.eventually_lt_const hδ,hcover,hA₁,hA₂,hrad A₁,hcurv (A₂+2*q)]
    with j hUj hcj hCj h₁ h₂ hρj hKj
  obtain ⟨hj,hmajor⟩ := hUj
  intro s hs x hx
  apply hstage j ⟨c j,hj⟩ s (z j x) (z j) (U j) hcj.le hs hmajor
  · exact fun t ht => hCj t ((ht.trans heη).trans (by linarith))
  · intro t ht i hi
    have htη : |(t : ℝ)-u₀| ≤ η := (ht.trans heη).trans (by linarith)
    have htriangle := B.originalDist_triangle j t (z j x) (z j o) (z j i)
    rw [B.originalDist_comm j t (z j x) (z j o)] at htriangle
    exact (add_le_add (htriangle.trans (add_le_add (h₁ t htη x hx) (h₂ t htη i (hI hi)))) le_rfl
      ).trans (le_max_right _ _)
  · intro t ht
    have htη : |(t : ℝ)-u₀| ≤ η/2 := ht.trans heη
    apply lt_of_lt_of_le _ (hρj t htη (z j x) (h₁ t (htη.trans (by linarith)) x hx))
    exact (ENNReal.ofReal_lt_ofReal_iff hρ).mpr (half_lt_self hρ)
  · intro t ht i hi w hw y hy
    have htη : |(t : ℝ)-u₀| ≤ η := (ht.trans heη).trans (by linarith)
    have hbound := (B.originalDist_triangle j t (z j o) (z j i) y).trans
      (add_le_add (h₂ t htη i (hI hi)) (B.originalDist_lt_of_edist_lt j t (by positivity) hy).le)
    have h := hKj t htη y hbound w ((hw.trans heη).trans (by linarith))
    exact ⟨h.1.trans hRm,h.2.trans (le_abs_self K)⟩

end BryantBlueprint.PhysicalSourceSlabs
