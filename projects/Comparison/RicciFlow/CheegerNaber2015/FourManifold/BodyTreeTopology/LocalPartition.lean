import RicciFlow.CheegerNaber2015.FourManifold.BodyTreeTopology.Frame

/-! An original compact body and its actual adjoining closed neck cylinders. -/
noncomputable section
open Set Metric Manifold MeasureTheory
open scoped ContDiff Manifold NNReal ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison Geometry.Curvature Tensor0SBundle Integral.Measure
  VolumeScales HarmonicRadius Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
variable {M : Type} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric (𝓡 4) M} {hg : RiemannianMetricComplete g} {δ : ℝ} {K : Set M}

/-- Outer hole of a marked outgoing cylinder, on the original manifold. -/
def MarkedBodyChild.hole (C : MarkedBodyChild g hg δ K) : Set M :=
  {x | C.edge.second.radius x ≤ 3 / 2}

/-- Region passed to the next body, with incoming boundary the inner slice of its parent neck. -/
def MarkedBodyChild.inner (C : MarkedBodyChild g hg δ K) : Set M :=
  {x | C.edge.first.radius x ≤ 3 / 2}

/-- The actual compact neck between the two marked slices. -/
def MarkedBodyChild.cylinder (C : MarkedBodyChild g hg δ K) : Set M :=
  C.edge.map '' {z : positiveRadius × C.model.Q |
    3 / 2 * (5 * dyadicRadius C.centerData.last / 4) ≤ z.1.val ∧
      z.1.val ≤ 3 / 2 * (dyadicRadius C.centerData.index / 8)}

theorem MarkedBodyChild.hole_subset_endRegion (C : MarkedBodyChild g hg δ K) :
    C.hole ⊆ (C.edge.second.central .keepOutside).endRegion := by
  intro x hx
  rw [FixedModelBodyEnd.keepOutside_endRegion]
  by_contra H
  change ¬ C.edge.second.scale*(riemannianEDistOf g x C.edge.second.center).toReal ≤ 15/8 at H
  have hd := (C.edge.second.end_distance x).symm ▸ (not_le.mp H).le
  have hu := C.edge.second.clipped.outside x hd
  change C.edge.second.radius x ≤ 3/2 at hx
  linarith

theorem MarkedBodyChild.inner_strictly_inside_hole (C : MarkedBodyChild g hg δ K) {x : M}
    (hx : x ∈ C.inner) : C.edge.second.radius x = 5 / 4 := by
  let A := C.centerData
  let s := dyadicRadius A.index
  let t := dyadicRadius A.last
  have hs : 0 < s := dyadicRadius_pos _
  have ht : 0 < t := dyadicRadius_pos _
  let d := (riemannianEDistOf g x A.center).toReal
  have hfirst : C.edge.first.scale*(riemannianEDistOf g x C.edge.first.center).toReal < 15/8 := by
    by_contra! h
    rw [← C.edge.first.end_distance x] at h
    have hh := C.edge.first.clipped.outside x h
    change C.edge.first.radius x ≤ 3/2 at hx
    linarith
  rw [C.edge.first_center,C.edge.first_scale,← div_eq_inv_mul] at hfirst
  have hd : d < (15/8)*(5*t/4) := (div_lt_iff₀ (by positivity)).mp hfirst
  apply C.edge.second.clipped.inside
  rw [C.edge.second.end_distance,C.edge.second_center,C.edge.second_scale,← div_eq_inv_mul]
  change d/(s/8) ≤ 9/8
  rw [div_le_iff₀ (by positivity : 0 < s/8)]
  have hsmall : t ≤ s/1024 := A.depth A.last A.greatest
  linarith

/-- The hole of an outgoing edge is partitioned exactly along its inner marked face. -/
theorem MarkedBodyChild.hole_eq (C : MarkedBodyChild g hg δ K) :
    C.hole = C.cylinder ∪ C.inner := by
  have hc := C.edge.cylinder (3/2) (by constructor <;> norm_num)
  change {x | C.edge.second.radius x ≤ 3/2} = _ ∪ _
  rw [show C.cylinder = _ from hc.symm]
  ext x
  change C.edge.second.radius x ≤ 3/2 ↔
    (3/2 ≤ C.edge.first.radius x ∧ C.edge.second.radius x ≤ 3/2) ∨ C.edge.first.radius x ≤ 3/2
  constructor
  · intro h
    exact (le_total _ _).elim (fun h' => Or.inl ⟨h',h⟩) Or.inr
  · rintro (⟨_,h⟩ | h)
    · exact h
    · rw [C.inner_strictly_inside_hole h]; norm_num

/-- The selected original quarter ball lies in the radius-one neighborhood of its own
pre-relocation seed. This is used to separate the incoming collar at every generation. -/
theorem MarkedBodyChild.near_seed (C : MarkedBodyChild g hg δ K) (hδ₁ : δ ≤ 1) {x : M}
    (hx : x ∈ riemannianClosedBallOf g C.centerData.center (dyadicRadius C.centerData.index / 4)) :
    (riemannianEDistOf g x C.seed.val).toReal ≤ 1 := by
  let := Manifold.metrizableSpace (𝓡 4) M
  let := g.toPseudoMetricSpace
  let A := C.centerData
  let s := dyadicRadius A.index
  have hs : 0 < s := dyadicRadius_pos _
  have hs₁ : s ≤ 1 := dyadicRadius_antitone (Nat.zero_le _)
  have hnear : dist A.center x ≤ s/4 :=
    (ENNReal.le_ofReal_iff_toReal_le (riemannianEDistOf_ne_top _ _ _) (by positivity)).mp hx
  rw [dist_comm A.center x] at hnear
  have hd : dist A.center C.seed.val ≤ δ/256*s := A.displacement
  change dist x C.seed.val ≤ 1
  nlinarith [dist_triangle x A.center C.seed.val,mul_le_mul_of_nonneg_right hδ₁ hs.le]

end DifferentialGeometry.FourManifold
