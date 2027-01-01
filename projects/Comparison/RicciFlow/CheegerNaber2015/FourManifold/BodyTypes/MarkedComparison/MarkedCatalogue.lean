import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.MarkedComparison.WindowCut

/-! Finite diffeomorphism types of actual compact regular sublevels in harmonic body covers. -/
noncomputable section
open Set Filter Metric Manifold
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.HarmonicRadius DifferentialGeometry.Geometry Geometry.Operator
  Geometry.Connection Geometry.Curvature Tensor0SBundle PoissonHessian
open DifferentialGeometry.Topology.Morse
local notation "E" => EuclideanSpace ℝ (Fin 4)

/-- A finite family of original regular sublevels models every compact cut, with its
canonical smooth boundary. The hypotheses are bounds on original harmonic charts and on
the actual defining functions and their first two covariant derivatives. -/
theorem exists_finite_compact_four_body_cuts {A : Type*} {J : Type} [Finite J]
    (M : A → Type) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
    [∀ i, IsManifold (𝓡 4) ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, Nonempty (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i))
    (x : J → ∀ i, M i) (φ : J → ∀ i, OpenPartialHomeomorph E (M i))
    {m L r s : ℝ} (hφ : ∀ j i, IsEllipticChart (g i) m L (x j i) r (φ j i))
    (b β : ContDiffBump (0 : E)) (hb : b.rOut < r) (hβr : β.rOut < s) (hsr : s < r)
    {α u v ε : ℝ} (hα : 0 < α) (hε : 0 < ε) (hag : α + 2 * ε < u)
    (hu : u + ε < b.rIn) (huv : u < v) (hv : v < min s b.rIn) (hβ : u < β.rIn)
    (f : ∀ i, M i → ℝ) (hf : ∀ i, ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (f i))
    {V B C : ℝ} (hC : 0 ≤ C)
    (hval : ∀ i j z, z ∈ ball (0 : E) r → ‖f i (φ j i z)‖ ≤ V)
    (hgrad : ∀ i j z, z ∈ ball (0 : E) r →
      Real.sqrt (normGradSqFun (g i) (f i) (φ j i z)) ≤ B)
    (hhess : ∀ i j z, z ∈ ball (0 : E) r →
      Real.sqrt (normSq0S (g i) (φ j i z) 2 (hessTensorAt (g i) (f i) (φ j i z))) ≤ C)
    {η d : ℝ} (hη : 0 < η) (hd : 0 < d)
    (hc : ∀ i, {z | f i z ≤ 3 * η} ⊆ bodyWindow (fun a => φ a i) α)
    (ht : ∀ i a z, z ∈ ball 0 u → |f i (φ a i z)| ≤ 3 * η →
      ∃ w : E, ‖w‖ ≤ 1 ∧ d ≤ fderiv ℝ (f i ∘ φ a i) z w) :
    ∃ (hr : ∀ i x, f i x = 0 → ¬ IsCriticalPointAt (bodyMorseCoordinates 4) (f i) x),
      (∀ i, IsCompact {x | f i x ≤ 0}) ∧ ∃ T : Finset A, ∀ i, ∃ j ∈ T,
        EquivalentFourBodyCuts (f i) (f j) (contMDiff_bodyMorse_scalar (hf _))
          (contMDiff_bodyMorse_scalar (hf _)) (hr _) (hr _) := by
  let := Fintype.ofFinite J
  have hur : u < r := by linarith [b.rIn_lt_rOut]
  have hau : α < u := by linarith
  have hr (i : A) : ∀ x, f i x = 0 → ¬ IsCriticalPointAt (bodyMorseCoordinates 4) (f i) x := by
    apply regular_body_cut_of_window_slopes (hf i) _ hd (fun a => (hφ a i).chart.smooth.mono
      (ball_subset_ball hur.le))
    · exact fun z hz => (iUnion_mono fun a => image_mono (ball_subset_ball hau.le))
        (hc i (show f i z ≤ 3 * η by change f i z = 0 at hz; linarith))
    · intro a z hz he
      obtain ⟨w,_,hw⟩ := ht i a z hz (by rw [he,abs_zero]; positivity)
      exact ⟨w,hw⟩
  refine ⟨hr,fun i => ?_,?_⟩
  · apply isCompact_of_closed_subset_bodyWindow _ (hau.trans hur)
      (fun j => (hφ j i).chart.source_subset) (isClosed_le (hf _).continuous continuous_const)
    exact fun z hz => hc i (show f i z ≤ 3 * η by change f i z ≤ 0 at hz; linarith)
  · apply exists_finite_representatives_of_sequence
    intro a
    obtain ⟨σ,hσ,H,hj⟩ := exists_marked_body_atlas_subsequence hsr (fun i => M (a i))
      (fun i => g (a i)) (fun j i => x j (a i)) (fun j i => φ j (a i)) (fun j i => hφ j (a i))
      b β hb hβr (fun (_ : Unit) i => f (a i)) (fun _ i => hf (a i)) hC
      (fun _ i => hval (a i)) (fun _ i => hgrad (a i)) (fun _ i => hhess (a i))
    obtain ⟨i,hi⟩ := (H.eventually_equivalent_cuts hα hε hag hu huv hv hβ
      (fun i => f (a (σ i))) (fun i => hf (a (σ i))) (fun i => hr (a (σ i))) (hj ())
      hη hd (fun i => hc (a (σ i))) (fun i => ht (a (σ i)))
      (κ := fun i => i+1) (tendsto_add_atTop_nat 1) (τ := id) tendsto_id).exists
    exact ⟨σ i,σ (i+1),hσ (Nat.lt_succ_self _),hi⟩

end DifferentialGeometry.FourManifold
