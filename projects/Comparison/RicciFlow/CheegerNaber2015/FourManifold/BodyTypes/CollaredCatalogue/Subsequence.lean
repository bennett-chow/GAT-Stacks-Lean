import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.CollaredCatalogue.Sequence

/-! Simultaneous compactness of the harmonic atlas, joint cut, and angular markings. -/
noncomputable section
open Set Filter Metric Manifold Function
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry HarmonicRadius Metric.SplitCone Geometry.Operator
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

theorem exists_centrally_marked_atlas_subsequence {J B : Type} [Fintype J] [Fintype B]
    (M : ℕ → Type) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace V (M i)]
    [∀ i, IsManifold (𝓡 4) ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i))
    (o : B → ∀ i, M i) (φ : B → ∀ i, OpenPartialHomeomorph V (M i))
    {m L R s : ℝ} (hR : 0 < R) (hsr : s < R)
    (hφ : ∀ a i, IsEllipticChart (g i) m L (o a i) R (φ a i))
    (b β : ContDiffBump (0 : V)) (hb : b.rOut < R) (hβ : β.rOut < s)
    (Q : J → RoundSphereQuotient.{0, 0} V 3) (side : J → BodyCutSide)
    (h : (i : ℕ) → (j : J) → FixedModelBodyEnd (g i) (Q j))
    {A₀ A₁ : ℝ} (hA₀ : 0 < A₀) (hlo : ∀ i j, A₀ ≤ (h i j).scale)
    (hhi : ∀ i j, (h i j).scale ≤ A₁) {n : J → ℕ} (W : (j : J) → (Q j).Q → Euc(n j))
    (hsW : ∀ j, ContMDiff (𝓡 3) (𝓡 (n j)) ∞ (W j)) :
    let ends i j := (h i j).central (side j)
    let f i := jointBodyCut fun j => (ends i j).face
    (∀ i, Pairwise fun j k => Disjoint (ends i j).endRegion (ends i k).endRegion) →
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ IsConvergentBodyAtlas (fun i => g (σ i))
      (fun j i => o j (σ i)) (fun j i => φ j (σ i)) R s b β ∧
      (∀ a, HasSmoothJetLimit (fun i => f (σ i) ∘ φ a (σ i)) (ball 0 s)) ∧
      ∀ j k a, HasSmoothJetLimit (fun i => shellObservation (h (σ i) j).embedding
        (angularBodyTest (W j) k) ∘ φ a (σ i)) (ball 0 s) := by
  classical
  intro ends f hsep
  let T := (j : J) × Option (Option (Fin (n j)))
  obtain ⟨ξ,hξ,_,hjet⟩ := exists_subsequence_preserving_shell_observations (T := T) M g o φ
    hR hsr hφ b β hb hβ (fun v => Q v.1) (fun v => angularBodyTest (W v.1) v.2)
    (fun v => angularBodyTest_smooth (hsW v.1) v.2) (fun v => angularBodyTest_support _ v.2)
    (fun v i => (h i v.1).center) (fun v i => (h i v.1).scale) (fun v i => (h i v.1).scale_pos)
    hA₀ (fun v i => hlo i v.1) (fun v i => hhi i v.1) (fun v i => (h i v.1).embedding)
    (fun v i => (h i v.1).shell) (fun v i => (h i v.1).error_le)
  obtain ⟨A,B',C,_,_,_,H⟩ := exists_joint_original_chart_jet_bounds hR hA₀ A₁
  have bounds (i : ℕ) a (z : V) (hz : z ∈ ball 0 R) :=
    H (M i) (g i) J (ends i) (hlo i) (hhi i) (hsep i) (o a i) (φ a i) (hφ a i).chart z hz
  have smooth i : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (f i) :=
    contMDiff_jointBodyCut fun j => (ends i j).smooth_face
  have inv i a z hz := intrinsic_body_mark_jet_bounds (hφ a i) (smooth i) hz
    (bounds i a z hz).2.1 (bounds i a z hz).2.2.1
  let C₀ := (4:ℝ)^2 * coordinateInverseBound 4 m *
    ((4:ℝ)^2 * (C * modelBasisBound 4^2) + PoissonHessian.chartHessianDrift 4 m R * B')
  obtain ⟨σ,hσ,H₀,hf⟩ := exists_marked_body_atlas_subsequence (A := A) (B := B'/m)
    (C := max 0 C₀) hsr (fun i => M (ξ i)) (fun i => g (ξ i)) (fun a i => o a (ξ i))
    (fun a i => φ a (ξ i)) (fun a i => hφ a (ξ i)) b β hb hβ
    (fun (_ : Unit) i => f (ξ i)) (fun _ i => smooth (ξ i)) (le_max_left ..)
    (fun _ i a z hz => (bounds (ξ i) a z hz).1) (fun _ i a z hz => (inv (ξ i) a z hz).1)
    (fun _ i a z hz => (inv (ξ i) a z hz).2.trans (le_max_right ..))
  exact ⟨ξ ∘ σ,hξ.comp hσ,H₀,hf (),fun j k a => (hjet ⟨j,k⟩ a).reindex hσ.tendsto_atTop⟩

end DifferentialGeometry.FourManifold
