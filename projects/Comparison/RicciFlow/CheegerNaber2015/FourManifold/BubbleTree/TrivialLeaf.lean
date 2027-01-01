/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.FixedWindow.OrbitAngle
import RicciFlow.CheegerNaber2015.FourManifold.Body.LabeledCenters
import RicciFlow.CheegerNaber2015.CodimensionTwo.LocalRegularity.ChartScale

/-! Uniform harmonic regularity throughout a body ball whose marked quotient has order one. -/
noncomputable section
open Set Metric Manifold
open scoped ContDiff Manifold NNReal ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Curvature Tensor0SBundle Integral.Measure VolumeScales HarmonicRadius
local notation "E" => EuclideanSpace ℝ (Fin 4)
private local instance : Fact (Module.finrank ℝ E = 3+1) := ⟨by simp⟩

/-- A trivial quotient two-ball is uniformly regular throughout the closed inner unit ball,
including points on its boundary. The chart radius is independent of the manifold. -/
theorem exists_uniform_charts_on_trivial_quotient :
    ∃ τ r : ℝ, 0 < τ ∧ 0 < r ∧ ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E M]
      [IsManifold (𝓡 4) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 4) M)]
      [SigmaCompactSpace M] [ConnectedSpace M] (g : SmoothRiemannianMetric (𝓡 4) M)
      (hg : RiemannianMetricComplete g) (p : M) (Q : RoundSphereQuotient.{0,0} E 3),
      Nat.card Q.Γ = 1 → ∀ δ : ℝ, 0 ≤ δ → δ ≤ τ →
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ 3*δ) →
      HasRoundQuotientApproximation g hg p Q 2 δ →
      ∀ x ∈ riemannianClosedBallOf g p 1, HasEllipticChart g (1/2) 2 x r := by
  obtain ⟨R,hR,ε,hε,H⟩ := exists_unit_euclidean_harmonic_chart_criterion.{0} (n := 4) (by decide)
  let c := max 1 (2*R)
  have hc₁ : 1 ≤ c := le_max_left _ _
  have hc := zero_lt_one.trans_le hc₁
  have hRc : R/c ≤ 1/2 := (div_le_iff₀ hc).mpr (by linarith only [le_max_right 1 (2*R)])
  let τ := min (1/12) (ε/(3*c))
  refine ⟨τ,c⁻¹,lt_min (by norm_num) (by positivity),inv_pos.mpr hc,?_⟩
  intro M _ _ _ _ _ _ _ g hg p Q hQ δ hδ hδτ hRic happrox x hx
  let := Manifold.metrizableSpace (𝓡 4) M
  let := g.toPseudoMetricSpace
  let := MetricSpace.ofT0PseudoMetricSpace M
  let := deckFintype Q
  let := properSpace_euclideanOrbitSpace Q.ρ.range
  have hcard : Nat.card Q.ρ.range = 1 := (round_action_card_range Q).symm.trans hQ
  let : Subsingleton Q.ρ.range := (Nat.card_eq_one_iff_unique.mp hcard).1
  obtain ⟨_,f,hf⟩ := happrox
  let C := (BallCorrespondence.ofBallMap (by norm_num : (0:ℝ) ≤ 2) hδ f hf.center
    hf.distortion hf.dense).mapRight (trivialOrbitIsometry Q.ρ.range).symm
  have hx' : dist x p ≤ 1 := by
    change riemannianEDistOf g p x ≤ ENNReal.ofReal 1 at hx
    rw [riemannianEDistOf_comm] at hx
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one hx
  obtain ⟨y,hxy⟩ := C.cover_left x (show dist x p ≤ 2 by linarith)
  have hdy := (abs_le.mp (C.distortion hxy C.center)).1
  have hδ12 := hδτ.trans (min_le_left ..)
  have hδc := (le_div_iff₀ (by positivity : 0 < 3*c)).mp (hδτ.trans (min_le_right ..))
  let A := C.recenter hxy (r := R/c) (by linarith) (by linarith)
  let A' := A.mapRight (IsometryEquiv.addRight (-y))
  have ho : (IsometryEquiv.addRight (-y)) y = 0 := by simp
  have A₀ : BallCorrespondence x (0:E) (R/c) (3*δ) := ho ▸ A'
  obtain ⟨F,hF,hdis,hden⟩ := A₀.exists_pointed_openBall_map (div_pos hR hc)
  have hA : HasOpenBallApproximation x (0:E) (R/c) (3*δ) := by
    refine ⟨F,?_,hdis,hden⟩
    intro z hz
    exact (congrArg F (Subtype.ext hz)).trans hF
  let G := scaleMetric (c^2) (sq_pos_of_pos hc) g
  have hscaled : letI := G.toPseudoMetricSpace
      HasOpenBallApproximation x (0:E) R ε := by
    have hm : G.toPseudoMetricSpace = g.toPseudoMetricSpace.rescale c hc := by
      rw [SmoothRiemannianMetric.toPseudoMetricSpace_scaleMetric]; congr 1; exact Real.sqrt_sq hc.le
    rw [hm]
    exact (hA.mono_error ((le_div_iff₀ hc).mpr (by linarith))).rescale_euclidean hc
  have hcur (z : M) : Real.sqrt (normSq0S G z 2 (metricRicciAt G z)) ≤ ε := by
    rw [metricRicci_norm_scale, ← div_eq_inv_mul, div_le_iff₀ (sq_pos_of_pos hc)]
    apply (hRic z).trans
    nlinarith [mul_le_mul_of_nonneg_left hc₁ hδ, mul_le_mul_of_nonneg_left
      (one_le_pow₀ hc₁ (n := 2)) hε.le]
  have h := (H M G (hg.scaleMetric _ _) x hcur hscaled).scaleMetric c⁻¹ (inv_pos.mpr hc)
  have he : scaleMetric (c⁻¹^2) (sq_pos_of_pos (inv_pos.mpr hc)) G = g := by
    apply SmoothRiemannianMetric.ext_inner
    intro z u v
    simp only [G,scaleMetric_inner]; field_simp
  simpa only [he,mul_one] using h
end DifferentialGeometry.FourManifold
