import RicciFlow.CheegerNaber2015.CodimensionTwo.SharpVolumeTransfer.BallAveraging
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.Pointed

/-! Measurable sampling of arbitrary bounded-ball pointed approximations. -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace
open scoped Topology ENNReal
namespace Metric

/-- On separable metric source spaces the approximations can be sampled measurably.
Small balls in the target then have preimages covered by balls with only additive
error, uniformly for every center in the enlarged observation ball. -/
theorem TendstoPointedGromovHausdorff.eventually_measurable_ball_correspondence
    {X : ℕ → Type*} [∀ i, PseudoMetricSpace (X i)] [∀ i, SeparableSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)] {p : ∀ i, X i}
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] {b : Y}
    (hGH : TendstoPointedGromovHausdorff X p b) {R s δ : ℝ}
    (hR : 0 < R) (hs : 0 < s) (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ∃ f : X i → Y, Measurable f ∧
      (∀ x ∈ ball (p i) R, dist (f x) b < R + 2 * δ) ∧
      ∀ y ∈ ball b (R + s + 2 * δ), ∃ z : X i,
        f ⁻¹' ball y s ∩ ball (p i) R ⊆ ball z (s + 3 * δ) := by
  classical
  let T := R + s + 4 * δ
  have hT : 0 < T := by dsimp [T]; positivity
  filter_upwards [hGH T hT δ hδ] with i hi
  obtain ⟨F, hbase, hd, hden⟩ := hi
  let : Nonempty (X i) := ⟨p i⟩
  let D := denseSeq (X i)
  have hnear (x : X i) : ∃ j, dist x (D j) < δ :=
    Metric.denseRange_iff.mp (denseRange_denseSeq _) x δ hδ
  let j (x : X i) := Nat.find (hnear x)
  have hj : Measurable j := measurable_find hnear fun k =>
    (isOpen_lt (continuous_id.dist continuous_const) continuous_const).measurableSet
  have hsample (x : X i) : dist x (D (j x)) < δ := Nat.find_spec (hnear x)
  let G (k : ℕ) : Y := if h : D k ∈ ball (p i) T then F ⟨D k, h⟩ else b
  let f := G ∘ j
  have hDmem (x : X i) (hx : x ∈ ball (p i) R) : D (j x) ∈ ball (p i) T := by
    have hx' : dist x (p i) < R := hx
    have hh := dist_triangle (D (j x)) x (p i)
    rw [dist_comm (D (j x)) x] at hh
    change dist (D (j x)) (p i) < R + s + 4 * δ
    linarith [hsample x]
  have hfx (x : X i) (hx : x ∈ ball (p i) R) : f x = F ⟨D (j x), hDmem x hx⟩ := by
    change (if h : D (j x) ∈ ball (p i) T then F ⟨D (j x), h⟩ else b) = _
    rw [dite_eq_left (hDmem x hx)]
  refine ⟨f, (measurable_of_countable G).comp hj, ?_, ?_⟩
  · intro x hx
    let w : ball (p i) T := ⟨D (j x), hDmem x hx⟩
    let p' : ball (p i) T := ⟨p i, mem_ball_self hT⟩
    have h := (abs_le.mp (hd w p')).2
    rw [show F p' = b from hbase] at h
    change dist (F w) b - dist (D (j x)) (p i) ≤ δ at h
    rw [hfx x hx]
    have hx' : dist x (p i) < R := hx
    have ht := dist_triangle (D (j x)) x (p i)
    rw [dist_comm (D (j x)) x] at ht
    change dist (F w) b < R + 2 * δ
    linarith [hsample x]
  · intro y hy
    have hy' : dist y b < R + s + 2 * δ := hy
    obtain ⟨z, hz⟩ := hden y (show dist y b < T - δ by dsimp [T]; linarith)
    refine ⟨z, ?_⟩
    intro x hx
    let w : ball (p i) T := ⟨D (j x), hDmem x hx.2⟩
    have h := (abs_le.mp (hd w z)).1
    change -δ ≤ dist (F w) (F z) - dist (D (j x)) (z : X i) at h
    have hfy : dist (f x) y < s := hx.1
    rw [hfx x hx.2] at hfy
    change dist (F w) y < s at hfy
    have ht := dist_triangle (F w) y (F z)
    rw [dist_comm y (F z)] at ht
    change dist x (z : X i) < s + 3 * δ
    linarith [dist_triangle x (D (j x)) (z : X i), hsample x]

/-- Sharp finite-scale two-space ball comparison with sampling scale δ.
The maps realizing pointed convergence can be arbitrary set functions. -/
theorem TendstoPointedGromovHausdorff.compare_ball_masses
    {X : ℕ → Type*} [∀ i, PseudoMetricSpace (X i)] [∀ i, SeparableSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)] {p : ∀ i, X i}
    {Y : Type*} [PseudoMetricSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] {b : Y} (hGH : TendstoPointedGromovHausdorff X p b)
    (μ : ∀ i, Measure (X i)) (ν : Measure Y) [∀ i, SFinite (μ i)] [SFinite ν]
    {R s δ : ℝ} (hR : 0 < R) (hs : 0 < s) (hδ : 0 < δ) {a c : ℝ≥0∞}
    (hsmall : ∀ y ∈ ball b (R + 2 * δ), a ≤ ν (ball y s))
    (hcap : ∀ᶠ i in atTop, ∀ z, μ i (ball z (s + 3 * δ)) ≤ c) :
    ∀ᶠ i in atTop, a * μ i (ball (p i) R) ≤ c * ν (ball b (R + s + 2 * δ)) := by
  filter_upwards [hGH.eventually_measurable_ball_correspondence hR hs hδ, hcap] with i hi hi'
  obtain ⟨f, hf, hdist, hpre⟩ := hi
  apply ball_mass_comparison_of_measurable_map (μ i) ν measurableSet_ball measurableSet_ball hf s
  · exact fun x hx => hsmall _ (hdist x hx)
  · intro x hx y hy
    change dist y b < _
    have hxy : dist y (f x) < s := hy
    linarith [dist_triangle y (f x) b, hdist x hx]
  · intro y hy
    obtain ⟨z, hz⟩ := hpre y hy
    exact (measure_mono hz).trans (hi' z)

end Metric
