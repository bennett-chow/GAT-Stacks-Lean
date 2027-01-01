import RicciFlow.CheegerNaber2015.FourManifold.OrbifoldMetric.Realization
import RicciFlow.CheegerNaber2015.FourManifold.OrbifoldMetric.Integrability
import RicciFlow.CheegerNaber2015.FourManifold.OrbifoldCharts.Quotient

/-! Invariant locally Lipschitz metrics on punctured neighborhoods in the original limit. -/
noncomputable section
open Set Manifold Metric Filter Function MeasureTheory
open scoped Topology ContDiff Manifold ENNReal InnerProductSpace
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry HarmonicRadius Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)

/-- The data on a punctured orbifold cover, including the continuous quotient map at its vertex,
the metric recovered from path lengths, and the subcritical derivative integrals across the tip. -/
def HasLiftedQuotientMetricNeighborhood {Y : Type*} [MetricSpace Y]
    (Q : RoundSphereQuotient V 3) [Fintype Q.ρ.range] (o : Y) (ε : ℝ) : Prop :=
  ∃ b > (0:ℝ), ∃ F : V → Y, ∃ G : V → MetricCoefficients 4,
    F 0 = o ∧ ∃ W : Set (euclideanOrbitSpace Q.ρ.range), IsOpen W ∧
      orbitProjection Q.ρ.range 0 ∈ W ∧ ∃ e : W ≃ₜ ball o (b/4),
      (∀ z : W, ∀ x : V, orbitProjection Q.ρ.range x = z.val → (e z).val = F x) ∧
      RealizesPuncturedMetric b F G ∧
      (∀ x : V, x ≠ 0 → ‖x‖ < b → ‖G x - cartesianFlatMetric‖ ≤ ε) ∧
      (∀ x : V, x ≠ 0 → ‖x‖ < b → ∀ u v : V, G x u v = G x v u) ∧
      (∀ x : V, x ≠ 0 → ‖x‖ < b → ∀ v : V, (1-ε) * ‖v‖^2 ≤ G x v v) ∧
      (∀ γ : Q.Γ, ∀ x : V, x ≠ 0 → ‖x‖ < b → ∀ u v : V,
        G (Q.ρ γ x) (Q.ρ γ u) (Q.ρ γ v) = G x u v) ∧
      (∀ (x : V) (s : ℝ), s < ‖x‖ → ‖x‖ + s < b →
        LipschitzOnWith (ε/(‖x‖-s)).toNNReal G (closedBall x s)) ∧
      (∀ q : ℝ, 0 < q → q < 4 → IntegrableOn (fun x : V => ‖fderiv ℝ G x‖ ^ q) (ball 0 b))

variable {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace V (M i)]
    [∀ i, IsManifold (𝓡 4) ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] {Q : RoundSphereQuotient V 3} [Fintype Q.ρ.range]
    {g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i)} {p : ∀ i, M i} {a : ℕ → ℝ} {b ε : ℝ}
    {P : ∀ i, PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) (M i) ∞}
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] {o : Y}

theorem hasLiftedQuotientMetricNeighborhood_of_inward_charts
    (H : ∀ i, IsInwardQuotientChart (g i) (p i) Q (a i) b ε (P i))
    (ha : Tendsto a atTop (𝓝 0)) (hap : ∀ i, 0 ≤ a i) (hb : 0 < b)
    (hε₀ : 0 ≤ ε) (hε : ε ≤ 1 / 2) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    ExpandingPointedComparisons p o → HasLiftedQuotientMetricNeighborhood Q o ε := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro C
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have Hf := isInwardMetricCover_cartesianPoints H ha hap hε
  obtain ⟨F,LF⟩ := Hf.exists_limit_map ha C hU hb
  obtain ⟨W,hW,h₀,e,he⟩ := Hf.exists_quotient_homeomorph_of_limit ha LF hU hb hε
  obtain ⟨G,LG,hclose⟩ := exists_inward_coefficient_limit H ha U hU
  refine ⟨b,hb,F,G,LF.base,W,hW,h₀,e,he,LG.realizesPuncturedMetric H ha hap hε hU LF,
    hclose,fun _ hx hx' => LG.symm hx hx',?_,fun γ _ hx hx' => LG.deck_invariant H ha hU γ hx hx',
    fun _ _ hs hs' => LG.lipschitzOn_closedBall H ha hU hs hs',
    fun _ hq hq₄ => LG.integrableOn_norm_fderiv_rpow H ha hU hε₀ hq hq₄⟩
  intro x hx hx' v
  apply ge_of_tendsto (LG.eval hx hx' v v)
  apply hU
  filter_upwards [eventually_mem_inward_chart H ha hx hx'] with i hi
  have hh := (abs_le.mp ((H i).cartesian_bilinear hx hi v v)).1
  rw [real_inner_self_eq_norm_sq] at hh
  linarith

end DifferentialGeometry.FourManifold
