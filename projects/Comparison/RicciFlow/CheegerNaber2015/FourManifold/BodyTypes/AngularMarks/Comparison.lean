import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.AngularMarks.Encoding
import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.MarkedComparison.CapturedObservables

/-! The retained cross-body diffeomorphisms compare finitely many genuine angular observations. -/
noncomputable section
open Set Metric Function Manifold Filter
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry HarmonicRadius Metric.SplitCone Geometry.Operator
  Geometry.Connection Geometry.Curvature Tensor0SBundle
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J₀" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)

/-- The same original atlas subsequence and the same smooth body transfers work for
all the labelled angular observations, even when they belong to different quotient models. -/
theorem exists_subsequence_preserving_shell_observations
    {T J : Type} [Finite T] [Fintype J] (M : ℕ → Type*)
    [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace V (M i)] [∀ i, IsManifold (𝓡 4) ∞ (M i)]
    [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i)) (o : J → ∀ i, M i)
    (φ : J → ∀ i, OpenPartialHomeomorph V (M i)) {m L r s : ℝ} (hr : 0 < r) (hsr : s < r)
    (hφ : ∀ j i, IsEllipticChart (g i) m L (o j i) r (φ j i))
    (b β : ContDiffBump (0 : V)) (hb : b.rOut < r) (hβ : β.rOut < s)
    (Q : T → RoundSphereQuotient.{0, 0} V 3) (v : (k : T) → positiveRadius × (Q k).Q → ℝ)
    (hv : ∀ k, ContMDiff J₀ 𝓘(ℝ) ∞ (v k)) (hvs : ∀ k, support (v k) ⊆ roundShell (Q k) 1 (15 / 8))
    (p : T → ∀ i, M i) (a : T → ℕ → ℝ) (ha : ∀ k i, 0 < a k i)
    {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (hlo : ∀ k i, a₀ ≤ a k i) (hhi : ∀ k i, a k i ≤ a₁)
    (e : (k : T) → (i : ℕ) → PartialDiffeomorph J₀ (𝓡 4) (positiveRadius × (Q k).Q) (M i) ∞)
    {δ : T → ℕ → ℝ} (H : ∀ k i, IsMarkedC1RoundShellApproximation (Q k)
      (scaleMetric (a k i ^ 2) (sq_pos_of_pos (ha k i)) (g i)) (p k i) (1 / 2) 2 (δ k i) (e k i))
    (hδ : ∀ k i, δ k i ≤ 1 / 64) :
    let f (k : T) (i : ℕ) := shellObservation (e k i) (v k)
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      IsConvergentBodyAtlas (fun i => g (σ i)) (fun j i => o j (σ i))
        (fun j i => φ j (σ i)) r s b β ∧
      ∀ k j, HasSmoothJetLimit (fun i => f k (σ i) ∘ φ j (σ i)) (ball 0 s) := by
  classical
  let := Fintype.ofFinite T
  intro f
  choose A B C hA hB hC hbound using fun k =>
    exists_scaled_shell_observation_bounds (Q k) (hv k) (hvs k) hr ha₀ a₁ m
  let U := ∑ k : T, A k
  let D := ∑ k : T, B k
  let P := ∑ k : T, C k
  have h₀ k : A k ≤ U := Finset.single_le_sum (fun i _ => hA i) (Finset.mem_univ k)
  have h₁ k : B k ≤ D := Finset.single_le_sum (fun i _ => hB i) (Finset.mem_univ k)
  have h₂ k : C k ≤ P := Finset.single_le_sum (fun i _ => hC i) (Finset.mem_univ k)
  have hrec (k : T) (i : ℕ) (j : J) (z : V) (hz : z ∈ ball 0 r) :=
    hbound k (M i) (g i) (p k i) (o j i) (e k i) _ (ha k i) (hlo k i) (hhi k i)
      (H k i) (hδ k i) (hφ j i) z hz
  apply exists_marked_body_atlas_subsequence (A := U) (B := D) (C := P) hsr M g o φ hφ b β hb hβ f
  · intro k i
    apply (shellObservation_smooth (e k i) (hv k) (isCompact_roundShell (Q k) zero_lt_one)
      (hvs k) (fun y hy => (H k i).source ⟨(by norm_num : (1/2:ℝ) ≤ 1).trans hy.1,
      hy.2.trans (by norm_num)⟩)).1
  · exact Finset.sum_nonneg (s := Finset.univ) (fun k _ => hC k)
  · exact fun k i j z hz => (hrec k i j z hz).1.trans (h₀ k)
  · exact fun k i j z hz => (hrec k i j z hz).2.1.trans (h₁ k)
  · exact fun k i j z hz => (hrec k i j z hz).2.2.trans (h₂ k)

end DifferentialGeometry.FourManifold
