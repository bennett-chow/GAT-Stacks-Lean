import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Topology.MetricSpace.PointedDiagonal

/-! Simultaneous selection of volume controls and the prescribed pointed tangent. -/
noncomputable section
open Set Filter
open scoped Topology
namespace Metric

/-- The original approximants realizing a prescribed rescaled limit can be selected
from any eventually admissible tail assigned separately to each observation scale. -/
theorem TendstoPointedGromovHausdorff.exists_rescaled_subsequence_with
    {X : ℕ → Type*} [mX : ∀ n, PseudoMetricSpace (X n)] {o : ∀ n, X n}
    {Y : Type*} [mY : PseudoMetricSpace Y] {p : Y}
    {Z : Type*} [PseudoMetricSpace Z] {q : Z}
    (h : TendstoPointedGromovHausdorff X o p)
    (c : ℕ → ℝ) (hc : ∀ n, 0 < c n)
    (hg : @TendstoPointedGromovHausdorff (fun _ => Y)
      (fun n => mY.rescale (c n) (hc n)) (fun _ => p) Z _ q) :
    ∀ P : ℕ → ℕ → Prop, (∀ k, ∀ᶠ j in atTop, P k j) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ k, P k (φ k)) ∧
      @TendstoPointedGromovHausdorff (fun n => X (φ n))
        (fun n => (mX (φ n)).rescale (c n) (hc n)) (fun n => o (φ n)) Z _ q := by
  intro P hP
  let R : ℕ → ℝ := fun n => (n : ℝ) + 1
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hR : ∀ n, 0 < R n := fun n => by dsimp [R]; positivity
  have hδ : ∀ n, 0 < δ n := fun n => by dsimp [δ]; positivity
  have he (k : ℕ) := (h.rescale (c k) (hc k)) (R k) (hR k) (δ k) (hδ k)
  obtain ⟨φ, hφ, hφf⟩ := extraction_forall_of_eventually (fun k => (hP k).and (he k))
  choose f hbase hdist hdense using fun k => (hφf k).2
  have hRtop : Tendsto R atTop atTop := by
    apply tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ))
    · intro n; dsimp [R]; linarith
    · exact tendsto_natCast_atTop_atTop
  refine ⟨φ, hφ, fun k => (hφf k).1, ?_⟩
  exact @tendstoPointedGromovHausdorff_of_approximation_chain
    (fun n => X (φ n)) (fun _ => Y)
    (fun n => (mX (φ n)).rescale (c n) (hc n))
    (fun n => mY.rescale (c n) (hc n)) (fun n => o (φ n)) (fun _ => p) Z _ q
    hg R δ hR hRtop tendsto_one_div_add_atTop_nhds_zero_nat f hbase hdist hdense

end Metric
