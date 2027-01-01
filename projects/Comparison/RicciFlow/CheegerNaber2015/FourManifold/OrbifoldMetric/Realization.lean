import RicciFlow.CheegerNaber2015.FourManifold.OrbifoldCharts.LimitMap
import RicciFlow.CheegerNaber2015.FourManifold.QuotientCone.OrbitRays
import RicciFlow.CheegerNaber2015.FourManifold.OrbifoldMetric.TranslatedDistances
import RicciFlow.CheegerNaber2015.FourManifold.OrbifoldMetric.Uniform
import RicciFlow.CheegerNaber2015.FourManifold.OrbifoldMetric.UniformDistance

/-! Identification of the original limit distance with its lifted punctured metric field. -/
noncomputable section
open Set Manifold Metric Filter Function
open scoped Topology ContDiff Manifold ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry HarmonicRadius Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)

/-- At each nonzero parameter the metric distance on a neighborhood is the intrinsic length
distance of the actual tensor on a translated disk. Translation has identity derivative. -/
def RealizesPuncturedMetric {Y : Type*} [PseudoMetricSpace Y]
    (b : ℝ) (F : V → Y) (G : V → MetricCoefficients 4) : Prop :=
  ∀ x : V, x ≠ 0 → ‖x‖ < b → ∃ s > (0:ℝ), s < ‖x‖ ∧ ‖x‖ + s < b ∧
    ∀ z w : coordinateBall 4 s, 2 * ‖z.val‖ < s/6 → 2 * ‖w.val‖ < s/6 →
      edist (F (z.val+x)) (F (w.val+x)) =
        quadraticLengthEDist (𝓡 4) (fun (u : coordinateBall 4 s) v => G (u.val+x) v v) z w

variable {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace V (M i)]
    [∀ i, IsManifold (𝓡 4) ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] {Q : RoundSphereQuotient V 3}
    {g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i)} {p : ∀ i, M i} {a : ℕ → ℝ} {b ε : ℝ}
    {P : ∀ i, PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) (M i) ∞}
    {U : Ultrafilter ℕ} {G : V → MetricCoefficients 4} {Y : Type*} [MetricSpace Y] {o : Y}

/-- The limiting Cartesian field from the actual smooth charts realizes the metric on the same
local lifts of the prescribed pointed limit. Both limits use the same ultrafilter. -/
theorem IsInwardCoefficientLimit.realizesPuncturedMetric
    (H : ∀ i, IsInwardQuotientChart (g i) (p i) Q (a i) b ε (P i))
    (ha : Tendsto a atTop (𝓝 0)) (hap : ∀ i, 0 ≤ a i) (hε : ε ≤ 1 / 2)
    (L : IsInwardCoefficientLimit g P U b G) (hU : (U : Filter ℕ) ≤ atTop) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    ∀ {C : ExpandingPointedComparisons p o} {F : V → Y},
      IsInwardMapLimit C (fun i => inwardCartesianPoint (p i) (P i)) U b F →
        RealizesPuncturedMetric b F G := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let := deckFintype Q
  intro C F LF x hx hb
  let f (i : ℕ) := inwardCartesianPoint (p i) (P i)
  let A i := pullbackMetricCoefficients (g i) (P i ∘ roundShellCover Q)
  have Hf := isInwardMetricCover_cartesianPoints H ha hap hε
  obtain ⟨s,hs,hsx,hsb,hD⟩ := exists_eventual_inward_coordinate_distances H ha hε hx hb
  refine ⟨s,hs,hsx,hsb,?_⟩
  intro z w hz hw
  have hinc (u : coordinateBall 4 s) : u.val+x ∈ closedBall x s := by
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_right]
    exact (mem_ball_zero_iff.mp u.property).le
  have hnorm (u : coordinateBall 4 s) : ‖u.val+x‖ < b :=
    (norm_add_le ..).trans_lt (by linarith [mem_ball_zero_iff.mp u.property])
  have hlim := Hf.tendsto_source_dist ha LF hU (hnorm z) (hnorm w)
  have hed : Tendsto (fun i => edist (f i (z.val+x)) (f i (w.val+x))) U
      (𝓝 (edist (F (z.val+x)) (F (w.val+x)))) := by
    simpa only [edist_dist,Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp hlim
  apply tendsto_nhds_unique hed
  have hu := Metric.tendstoUniformlyOn_iff.mp (L.uniformOn_closedBall H ha hU hsx hsb)
  have hpd := tendsto_quadraticLengthEDist_of_uniform_coefficients
    (P := fun i (u : coordinateBall 4 s) => A i (u.val+x)) (G := fun u => G (u.val+x))
    (m := 1/4) (by norm_num) (fun δ hδ => (hu δ hδ).mono fun i hi u => by
      rw [←dist_eq_norm,dist_comm]
      exact (hi _ (hinc u)).le) (hU (hD.mono fun _ hi => hi.1)) z w
  apply hpd.congr'
  exact hU (hD.mono fun i hi => hi.2 z w hz hw)

end DifferentialGeometry.FourManifold
