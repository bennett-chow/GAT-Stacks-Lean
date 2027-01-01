import Mathlib.Analysis.Real.Pi.Bounds
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall
import DifferentialGeometry.Geometry.Metric.Distance.Finiteness

/-!
# From a smooth metric to a distance

Foundations of Riemannian Geometry. Lean 4.35.0-rc3.
DifferentialGeometry 10ddf1ae376ca4679fbeca5631e37de9f1a32342.
Mathlib c55e6e786f49471c72fbddbec5415808896aec1e.

We install the metric's own norms in the length comparisons, and use the
extended distance until the hypothesis of preconnectedness is available.
-/

noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology ENNReal

namespace LengthDistance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : SmoothRiemannianMetric I M)

section Curves
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- Length on the interval [a,b] using the norm determined by g. -/
def curveLength (γ : ℝ → M) (a b : ℝ) : ℝ≥0∞ :=
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  pathELength I γ a b

variable {a b c : ℝ} {γ : ℝ → M}

theorem split_length (γ : ℝ → M) (hab : a ≤ b) (hbc : b ≤ c) :
    curveLength g γ a c = curveLength g γ a b + curveLength g γ b c := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  exact (pathELength_add (I := I) (γ := γ) hab hbc).symm

theorem increasing_clock {φ : ℝ → ℝ} (hab : a ≤ b) (hp : MonotoneOn φ (Icc a b))
    (hd : DifferentiableOn ℝ φ (Icc a b))
    (hγ : MDifferentiableOn 𝓘(ℝ) I γ (Icc (φ a) (φ b))) :
    curveLength g (γ ∘ φ) a b = curveLength g γ (φ a) (φ b) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  exact pathELength_comp_of_monotoneOn hab hp hd hγ

theorem decreasing_clock {φ : ℝ → ℝ} (hab : a ≤ b) (hp : AntitoneOn φ (Icc a b))
    (hd : DifferentiableOn ℝ φ (Icc a b))
    (hγ : MDifferentiableOn 𝓘(ℝ) I γ (Icc (φ b) (φ a))) :
    curveLength g (γ ∘ φ) a b = curveLength g γ (φ b) (φ a) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  exact pathELength_comp_of_antitoneOn hab hp hd hγ

theorem distance_le_length (hab : a ≤ b)
    (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc a b)) :
    riemannianEDistOf g (γ a) (γ b) ≤ curveLength g γ a b := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  exact riemannianEDist_le_pathELength hγ rfl rfl hab

theorem distance_le_two_lengths (hab : a ≤ b) (hbc : b ≤ c)
    (h₁ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc a b))
    (h₂ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc b c)) :
    riemannianEDistOf g (γ a) (γ c) ≤ curveLength g γ a b + curveLength g γ b c :=
  (riemannianEDistOf_triangle g (γ a) (γ b) (γ c)).trans
    (add_le_add (distance_le_length g hab h₁) (distance_le_length g hbc h₂))

theorem shorter_than_iff {p q : M} {r : ℝ≥0∞} :
    riemannianEDistOf g p q < r ↔
    ∃ η : ℝ → M, η 0 = p ∧ η 1 = q ∧ ContMDiffOn 𝓘(ℝ) I 1 η (Icc 0 1) ∧
      curveLength g η 0 1 < r := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  constructor
  · exact exists_lt_of_riemannianEDist_lt
  · rintro ⟨η, rfl, rfl, hη, hr⟩
    exact (distance_le_length g zero_le_one hη).trans_lt hr

theorem lower_bound_iff {p q : M} {r : ℝ≥0∞} :
    r ≤ riemannianEDistOf g p q ↔
    ∀ η : ℝ → M, η 0 = p → η 1 = q → ContMDiffOn 𝓘(ℝ) I 1 η (Icc 0 1) →
      r ≤ curveLength g η 0 1 := by
  constructor
  · rintro hr η rfl rfl hη
    exact hr.trans (distance_le_length g zero_le_one hη)
  · intro h
    by_contra! hlt
    obtain ⟨η, a, b, hd, hs⟩ := (shorter_than_iff g).mp hlt
    exact hs.not_ge (h η a b hd)

theorem prefix_bound {p q : M} {r : ℝ≥0∞}
    (h : ∀ η : ℝ → M, η 0 = p → η 1 = q → ContMDiffOn 𝓘(ℝ) I 1 η (Icc 0 1) →
      ∃ t ∈ Icc (0 : ℝ) 1, r ≤ curveLength g η 0 t) :
    r ≤ riemannianEDistOf g p q := by
  apply (lower_bound_iff g).mpr
  intro η ha hb hd
  obtain ⟨t, ht, hp⟩ := h η ha hb hd
  rw [split_length g η ht.1 ht.2]
  exact hp.trans le_self_add


end Curves

section Topology

variable [FiniteDimensional ℝ E] [T2Space M]

theorem open_ball (p : M) (r : ℝ) :
    IsOpen {q : M | riemannianEDistOf g p q < ENNReal.ofReal r} :=
  isOpen_lt (Geometry.Riemannian.continuous_riemannianEDist g p) continuous_const

theorem neighborhood_iff (p : M) (U : Set M) :
    U ∈ 𝓝 p ↔ ∃ r : ℝ, 0 < r ∧ {q : M | riemannianEDistOf g p q < ENNReal.ofReal r} ⊆ U := by
  constructor
  · intro h
    obtain ⟨r, hr, hs⟩ := exists_pos_riemannianClosedBallOf_subset_of_mem_nhds g p h
    exact ⟨r, hr, fun q (hq : riemannianEDistOf g p q < ENNReal.ofReal r) => hs hq.le⟩
  · rintro ⟨r, hr, hs⟩
    apply mem_of_superset ((open_ball g p r).mem_nhds _) hs
    change riemannianEDistOf g p p < ENNReal.ofReal r
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hr

theorem separates (p q : M) : riemannianEDistOf g p q = 0 ↔ p = q := by
  constructor
  · intro h
    by_contra hne
    have hU : {q}ᶜ ∈ 𝓝 p := isClosed_singleton.isOpen_compl.mem_nhds hne
    obtain ⟨r, hr, hs⟩ := (neighborhood_iff g p _).mp hU
    have hin : riemannianEDistOf g p q < ENNReal.ofReal r :=
      h.trans_lt (ENNReal.ofReal_pos.mpr hr)
    exact (hs hin) (mem_singleton q)
  · rintro rfl
    exact riemannianEDistOf_self g p

end Topology

section FiniteDistance

/-- Real projection. It represents the length distance when the latter is finite. -/
def distance (p q : M) : ℝ := (riemannianEDistOf g p q).toReal

theorem distance_self (p : M) : distance g p p = 0 := by
  rw [distance, riemannianEDistOf_self, ENNReal.toReal_zero]

theorem distance_symmetry (p q : M) : distance g p q = distance g q p := by
  rw [distance, distance, riemannianEDistOf_comm]

variable [PreconnectedSpace M]

theorem recover_edistance (p q : M) :
    ENNReal.ofReal (distance g p q) = riemannianEDistOf g p q :=
  ENNReal.ofReal_toReal (riemannianEDistOf_ne_top g p q)

theorem distance_triangle (p q z : M) : distance g p z ≤ distance g p q + distance g q z :=
  riemannianEDistOf_toReal_triangle g p q z (riemannianEDistOf_ne_top g p q)
    (riemannianEDistOf_ne_top g q z)

variable [FiniteDimensional ℝ E] [T2Space M]

theorem distance_zero_iff (p q : M) : distance g p q = 0 ↔ p = q := by
  refine ⟨fun h => (separates g p q).mp ?_, fun h => h ▸ distance_self g q⟩
  rw [← recover_edistance, h, ENNReal.ofReal_zero]

theorem topology_from_distance (U : Set M) :
    IsOpen U ↔ ∀ p ∈ U, ∃ r : ℝ, 0 < r ∧ ∀ q, distance g p q < r → q ∈ U := by
  rw [isOpen_iff_mem_nhds]
  refine forall_congr' fun p => forall_congr' fun _ => ?_
  rw [neighborhood_iff g p]
  refine exists_congr fun r => and_congr_right fun hr => ?_
  change (∀ ⦃q : M⦄, riemannianEDistOf g p q < ENNReal.ofReal r → q ∈ U) ↔ _
  simp only [← recover_edistance g p, ENNReal.ofReal_lt_ofReal_iff hr]

/-- A metric space structure with the original manifold topology. -/
@[instance_reducible]
def inducedDistance : MetricSpace M :=
  MetricSpace.ofDistTopology (distance g) (distance_self g) (distance_symmetry g)
    (distance_triangle g) (topology_from_distance g) (fun p q => (distance_zero_iff g p q).mp)

theorem induced_topology :
    (inducedDistance g).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace M) := rfl

end FiniteDistance
section Detour

/-- A radius making the excess over the chord strictly positive and below ε. -/
theorem detour_radius {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      2 < 2 * (1 - r) + Real.pi * r ∧ 2 * (1 - r) + Real.pi * r < 2 + ε := by
  have hp : 0 < Real.pi - 2 := by linarith [Real.pi_gt_three]
  let r := min (1 / 2 : ℝ) (ε / (2 * (Real.pi - 2)))
  have hr : 0 < r := lt_min (by norm_num) (by positivity)
  have hu : r ≤ ε / (2 * (Real.pi - 2)) := min_le_right _ _
  have h := (le_div_iff₀ (by positivity : 0 < 2 * (Real.pi - 2))).mp hu
  refine ⟨r, hr, (min_le_left _ _).trans_lt (by norm_num), ?_, ?_⟩
  · linarith only [mul_pos hp hr]
  · linarith only [h, hε]

end Detour


end LengthDistance
