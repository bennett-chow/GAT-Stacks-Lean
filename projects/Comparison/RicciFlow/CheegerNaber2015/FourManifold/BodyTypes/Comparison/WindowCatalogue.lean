import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.Comparison.FixedPair
import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.Comparison.FiniteSelection

/-! Finite smooth body types for open neighborhoods covered by uniformly many harmonic charts. -/
noncomputable section
open Set Metric Filter Function Manifold TopologicalSpace
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.HarmonicRadius
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u

/-- A fixed window of the reference atlas is smoothly diffeomorphic to an open neighborhood
sandwiched between the two requested windows of the source atlas. -/
def RepresentsBodyWindow {n : ℕ} {M N J : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [TopologicalSpace N] [ChartedSpace (Euc n) N]
    (ψ : J → OpenPartialHomeomorph (Euc n) N) (φ : J → OpenPartialHomeomorph (Euc n) M)
    (α m u : ℝ) : Prop :=
  ∃ (W : Opens M) (V : Opens N), bodyWindow φ α ⊆ W ∧ (W : Set M) ⊆ bodyWindow φ u ∧
    (V : Set N) = bodyWindow ψ m ∧ Nonempty (W ≃ₘ⟮𝓡 n, 𝓡 n⟯ V)

theorem IsConvergentBodyAtlas.eventually_represented_window {n : ℕ} {M : ℕ → Type u}
    [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, Nonempty (M i)]
    {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)} {J : Type*} [Fintype J]
    {x : J → ∀ i, M i} {φ : J → ∀ i, OpenPartialHomeomorph (Euc n) (M i)}
    {r s : ℝ} {b β : ContDiffBump (0 : Euc n)}
    (h : IsConvergentBodyAtlas g x φ r s b β) {α m u v ε : ℝ}
    (hm : 0 < m) (hmu : m < u) (hε : 0 < ε) (hα : α + ε ≤ m) (hmε : m + 2 * ε ≤ u)
    (hu : u + ε < b.rIn) (huv : u < v) (hv : v < min s b.rIn) (hβ : u < β.rIn)
    {κ τ : ℕ → ℕ} (hκ : Tendsto κ atTop atTop) (hτ : Tendsto τ atTop atTop) :
    ∀ᶠ i in atTop, RepresentsBodyWindow (fun j => φ j (τ i)) (fun j => φ j (κ i)) α m u := by
  classical
  let l : List J := Finset.univ.toList
  have hl (j : J) : j ∈ l := Finset.mem_toList.mpr (Finset.mem_univ _)
  let F (i : ℕ) := bodyChartMap (fun j => φ j i) r b
  let P (i : ℕ) := bodyProjectionComposite (fun j => φ j i) r b β l
  let q (i : ℕ) (a : J) := bodyReadout a ∘ P (τ i) ∘ F (κ i) ∘ φ a (κ i)
  have hcc := Filter.eventually_all.mpr (fun j => h.eventually_window_coordinate_control
    j l hv hε hκ hτ)
  have hsh := Filter.eventually_all.mpr (fun j => h.eventually_cross_projection_on_sheet j l (hl j)
    (huv.trans (hv.trans_le (min_le_left ..))) (huv.trans (hv.trans_le (min_le_right ..))).le
    hβ hκ hτ)
  filter_upwards [hcc,hsh,h.eventually_injective_window_projection l huv hv hκ hτ] with i hi hs hinj
  have hsub : ball (0 : Euc n) u ⊆ closedBall 0 v :=
    (ball_subset_ball huv.le).trans ball_subset_closedBall
  have hsm (j : J) : ContDiffOn ℝ ∞ (q i j) (ball 0 u) := by
    have h' := ((h.projection l).smooth (τ i)).comp ((h.sheet j).smooth (κ i)) (mapsTo_univ ..)
    exact ((bodyReadout_smooth j).contDiffOn.comp h' (mapsTo_univ ..)).mono
      (ball_subset_ball (huv.trans (hv.trans_le (min_le_left ..))).le)
  obtain ⟨W,hW,hW',hd⟩ := exists_diffeomorph_to_reference_window
    (fun j => φ j (κ i)) (fun j => φ j (τ i)) (fun j => h.chart j (κ i))
    (fun j => h.chart j (τ i)) b h.bump_inside hm hmu hε hα hmε hu
    (P (τ i) ∘ F (κ i)) hinj (q i) hsm (fun j z hz => (hi j).1 z (hsub hz))
    (fun j z hz => (hi j).2.2 z (hsub hz)) (fun j z hz => hs j z (ball_subset_closedBall hz))
  exact ⟨W,_,hW,hW',rfl,hd⟩

/-- Uniformly many genuine elliptic harmonic charts on varying smooth manifolds have a
finite catalogue of actual diffeomorphism types for buffered neighborhoods. Every model is
a specified reference window from one of the original manifolds. -/
theorem exists_finite_harmonic_body_window_catalogue {n : ℕ} {A J : Type*} [Finite J]
    (M : A → Type u) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, Nonempty (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
    (x : J → ∀ i, M i) (φ : J → ∀ i, OpenPartialHomeomorph (Euc n) (M i))
    {m₀ L r s α m u v ε : ℝ} (hchart : ∀ j i, IsEllipticChart (g i) m₀ L (x j i) r (φ j i))
    (b β : ContDiffBump (0 : Euc n)) (hb : b.rOut < r) (hβr : β.rOut < s) (hsr : s < r)
    (hm : 0 < m) (hmu : m < u) (hε : 0 < ε) (hα : α + ε ≤ m) (hmε : m + 2 * ε ≤ u)
    (hu : u + ε < b.rIn) (huv : u < v) (hv : v < min s b.rIn) (hβ : u < β.rIn) :
    ∃ T : Finset A, ∀ i, ∃ j ∈ T,
      RepresentsBodyWindow (fun k => φ k j) (fun k => φ k i) α m u := by
  let := Fintype.ofFinite J
  apply exists_finite_representatives_of_sequence
  intro a
  obtain ⟨σ,hσ,H⟩ := exists_convergentBodyAtlas (M := fun i => M (a i))
    (g := fun i => g (a i)) (x := fun j i => x j (a i)) (φ := fun j i => φ j (a i)) hsr
    (fun j i => hchart j (a i)) hb hβr
  obtain ⟨i,hi⟩ := (H.eventually_represented_window hm hmu hε hα hmε hu huv hv hβ
    (κ := fun i => i+1) (tendsto_add_atTop_nat 1) (τ := id) tendsto_id).exists
  exact ⟨σ i,σ (i+1),hσ (Nat.lt_succ_self _),hi⟩

end DifferentialGeometry.FourManifold
