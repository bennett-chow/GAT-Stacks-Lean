import RicciFlow.CheegerNaber2015.CodimensionTwo.Apex.Reflection
import RicciFlow.CheegerNaber2015.CodimensionTwo.Apex.PointedObstruction
import RicciFlow.CheegerNaber2015.HarmonicRadius.IntrinsicScale

/-! Harmonic chart radii collapse at the original short-link apex and at nearby witnesses. -/

noncomputable section
open Bundle Manifold Set Filter Metric
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.HarmonicRadius

universe u v
variable {n k : ℕ} (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Coordinates n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
  (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) (p : ∀ i, M i)

/-- At the basepoints of manifolds approaching the short-link apex, the actual
uniformly elliptic harmonic radii converge to zero. This follows from (2.10)
and the intrinsic cone cosine law, with no harmonic-chart compactness assumption. -/
theorem tendsto_ellipticHarmonicRadius_zero_of_short_link
    {Z : Type v} [MetricSpace Z] (a : Z) {θ : ℝ} (hθ : θ < Real.pi) (hlink : ∀ b, dist a b ≤ θ) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ =>
      Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    TendstoPointedGromovHausdorff M p (SplitCone.vertex : SplitCone k Z) →
      Tendsto (fun i => ellipticHarmonicRadius (g i) (1 / 2) 2 (p i)) atTop (𝓝 0) := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ =>
    Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro hlim
  obtain ⟨η, hη, hη1, hbad⟩ :=
    SplitCone.exists_eventual_reflection_obstruction M p hlim a hθ hlink
  apply ENNReal.tendsto_nhds_zero.mpr
  intro c hc
  obtain ⟨r, _, hr, hrc⟩ := ENNReal.lt_iff_exists_real_btwn.mp hc
  have hr' : 0 < r := ENNReal.ofReal_pos.mp hr
  obtain ⟨R, hR, hgood⟩ := exists_uniform_reflection_radius.{u} n hr' hη hη1
  filter_upwards [hbad R hR] with i hi
  by_contra! hcontra
  exact hi (hgood (g i) (p i) (hasEllipticChart_of_lt_radius hr' (hrc.trans hcontra)))

omit [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)] in
/-- The collapse of chart radii also holds at every sequence whose original
distance from its basepoints tends to zero, by the proved intrinsic scale law. -/
theorem tendsto_ellipticHarmonicRadius_zero_on_near_points {τ : ℕ → ℝ}
    (hτ : Tendsto τ atTop (𝓝 0)) (w : ∀ i, M i) (hw : ∀ i, w i ∈ riemannianBallOf (g i) (p i) (τ i))
    (hp : Tendsto (fun i => ellipticHarmonicRadius (g i) (1 / 2) 2 (p i)) atTop (𝓝 0)) :
    Tendsto (fun i => ellipticHarmonicRadius (g i) (1 / 2) 2 (w i)) atTop (𝓝 0) := by
  have hτ' : Tendsto (fun i => ENNReal.ofReal (τ i)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hτ
  have hupper : Tendsto
      (fun i => ellipticHarmonicRadius (g i) (1 / 2) 2 (p i) +
        ENNReal.ofReal (1 / 2 : ℝ)⁻¹ * ENNReal.ofReal (τ i)) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using hp.add
      (ENNReal.Tendsto.const_mul hτ' (Or.inr ENNReal.ofReal_ne_top))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun _ => bot_le) (fun i => ?_)
  have hh := ellipticHarmonicRadius_le_add_edist (g i) (1 / 2) 2 (w i) (p i)
  rw [riemannianEDistOf_comm] at hh
  exact hh.trans (add_le_add_right (mul_le_mul' le_rfl (hw i).le) _)

end DifferentialGeometry.HarmonicRadius
