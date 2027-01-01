import RicciFlow.CheegerNaber2015.FourManifold.TangentUniqueness.ScaleComparison
import RicciFlow.CheegerNaber2015.Stratification.BasedConeBalls

/-! The finite tangent list is observed at every sufficiently small radius. -/
noncomputable section
open Set Filter Metric
open scoped Topology
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry
local notation "V" => EuclideanSpace ℝ (Fin 4)
private local instance : Fact (Module.finrank ℝ V = 3+1) := ⟨by simp⟩
variable {X : Type*} [MetricSpace X] (x : X)
  (models : Finset (RoundSphereQuotient.{0, 0} V 3))

/-- Subsequence compactness in the given finite collection of actual marked orbit models,
for arbitrary prescribed units tending to zero. -/
def HasQuotientRescalingSubsequences : Prop :=
  ∀ (r : ℕ → ℝ) (hr : ∀ i, 0 < r i), (∀ i, r i ≤ 1) → Tendsto r atTop (𝓝 0) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Q ∈ models, letI := deckFintype Q
      TendstoPointedGromovHausdorff
        (fun i => RescaledSpace ⟨(r (φ i))⁻¹,inv_pos.mpr (hr (φ i))⟩ X)
        (fun _ => x) (orbitProjection Q.ρ.range 0)

theorem HasQuotientRescalingSubsequences.small_observations
    (H : HasQuotientRescalingSubsequences x models) {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ d > (0 : ℝ), ∀ s : Ioi (0 : ℝ), s.val < d →
      ∃ Q ∈ models, HasQuotientScaleObservation x s Q R ε := by
  by_contra! h
  let a (i : ℕ) := 1/((i:ℝ)+1)
  have ha i : 0 < a i := by dsimp [a]; positivity
  have ha₁ i : a i ≤ 1 := by
    dsimp [a]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) i]
  choose s hs hbad using fun i => h (a i) (ha i)
  have hzero : Tendsto (fun i => (s i).val) atTop (𝓝 0) :=
    squeeze_zero (fun i => (show 0 < (s i).val from (s i).property).le)
    (fun i => (hs i).le) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨φ,_,Q,hQ,hlim⟩ := H (fun i => (s i).val) (fun i => (s i).property)
    (fun i => (hs i).le.trans (ha₁ i)) hzero
  let := deckFintype Q
  obtain ⟨i,hi⟩ := (hlim.eventually_ballCorrespondence hR hε).exists
  exact hbad (φ i) Q hQ hi

end DifferentialGeometry.FourManifold
