import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.MarkedCollars.JointJets
import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.MarkedComparison.MarkedCatalogue
import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.Original.IndexedCover

/-! Finite smooth types of compact bodies cut along the prescribed original quotient spheres. -/
noncomputable section
open Set Metric Manifold Function Filter
open scoped Topology ContDiff Manifold ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.HarmonicRadius DifferentialGeometry.Geometry Geometry.Operator
  Geometry.Connection Geometry.Curvature Tensor0SBundle PoissonHessian
open DifferentialGeometry.Topology.Morse
local notation "E" => EuclideanSpace ℝ (Fin 4)

/-- The individual manifolds, chart centers, quotient groups, necks, levels, and number of
children may vary. Lower Ricci bounds, a bounded regular body core, separated original neck
regions and comparable neck scales give a finite catalogue of the actual compact cuts. -/
theorem exists_finite_original_neck_cut_bodies {A : Type*} (M : A → Type)
    [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)] [∀ i, IsManifold (𝓡 4) ∞ (M i)]
    [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle (𝓡 4) (M i))]
    [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (p : ∀ i, M i) (J : A → Type) [∀ i, Fintype (J i)] (h : ∀ i, J i → MarkedBodyEnd (g i))
    {κ R r a₀ a₁ : ℝ} (hκ : 0 ≤ κ) (hR : 0 ≤ R) (hr : 0 < r) (ha₀ : 0 < a₀)
    (hRic : ∀ i, Riemannian.BonnetMyers.RicciBoundedBelow (g i) (3 * (-(κ ^ 2))))
    (hlo : ∀ i j, a₀ ≤ (h i j).scale) (hup : ∀ i j, (h i j).scale ≤ a₁)
    (hsep : ∀ i, Pairwise fun j k => Disjoint (h i j).endRegion (h i k).endRegion) :
    let f (i : A) := jointBodyCut (fun j => (h i j).face)
    let K (i : A) := {x | f i x ≤ 3 / 32}
    (∀ i, (K i).Nonempty) → (∀ i x, x ∈ K i → ENNReal.ofReal r < harmonicRadius (g i) x) →
    (∀ i, K i ⊆ riemannianClosedBallOf (g i) (p i) R) →
    ∃ (hf : ∀ i, ContMDiff (bodyMorseCoordinates 4) 𝓘(ℝ) ∞ (f i))
      (hreg : ∀ i x, f i x = 0 → ¬ IsCriticalPointAt (bodyMorseCoordinates 4) (f i) x),
      (∀ i, IsCompact {x | f i x ≤ 0}) ∧ ∃ S : Finset A, ∀ i, ∃ j ∈ S,
        EquivalentFourBodyCuts (f i) (f j) (hf i) (hf j) (hreg i) (hreg j) := by
  intro f K hK hrh hbound
  have smooth (i : A) : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (f i) :=
    contMDiff_jointBodyCut fun j => (h i j).smooth_face
  choose X φ hφ hsmall _ using fun i => exists_indexed_four_body_atlas (g i) (hg i) (p i) (K i)
    (hK i) hκ hR hr (hRic i) (hrh i) (hbound i)
  let α := 3*r/4
  let v := 112*r/128
  let u := 108*r/128
  let ε := 2*r/128
  let s := 124*r/128
  let b : ContDiffBump (0 : E) := ⟨116*r/128,120*r/128,by positivity,by linarith⟩
  let β : ContDiffBump (0 : E) := ⟨112*r/128,116*r/128,by positivity,by linarith⟩
  let m := Real.sqrt (1-4/1000)
  let C₀ (A B : ℝ) := (4:ℝ)^2 * coordinateInverseBound 4 m *
    ((4:ℝ)^2 * (B * modelBasisBound 4^2) + chartHessianDrift 4 m r * A)
  obtain ⟨A₀,B,C,hA,hB,hC,H⟩ := exists_joint_original_chart_jet_bounds hr ha₀ a₁
  have bounds (i : A) (j) (z : E) (hz : z ∈ ball 0 r) :=
    H (M i) (g i) (J i) (h i) (hlo i) (hup i) (hsep i) (X i j) (φ i j) (hφ i j).chart z hz
  have inv (i : A) (j) (z : E) (hz : z ∈ ball 0 r) := intrinsic_body_mark_jet_bounds
    (hφ i j) (smooth i) hz (bounds i j z hz).2.1 (bounds i j z hz).2.2.1
  have hreg := exists_finite_compact_four_body_cuts M g (fun j i => X i j) (fun j i => φ i j)
    (s := s) (fun j i => hφ i j) b β (by dsimp [b]; linarith) (by dsimp [β,s]; linarith)
    (by dsimp [s]; linarith) (α := α) (u := u) (v := v) (ε := ε) (by dsimp [α]; positivity)
    (by dsimp [ε]; positivity) (by dsimp [α,ε,u]; linarith) (by dsimp [u,ε,b]; linarith)
    (by dsimp [u,v]; linarith) (lt_min (by dsimp [v,s]; linarith) (by dsimp [v,b]; linarith))
    (by dsimp [u,β]; linarith) f smooth (V := A₀) (B := B/m) (C := max 0 (C₀ B C))
    (le_max_left ..) (fun i j z hz => (bounds i j z hz).1)
    (fun i j z hz => (inv i j z hz).1) (fun i j z hz => (inv i j z hz).2.trans (le_max_right ..))
    (η := 1/32) (by norm_num) (half_pos ha₀) (fun i z hz => hsmall i (by
      apply mem_iUnion₂.mpr
      refine ⟨z,?_,?_⟩
      · change f i z ≤ 3/32
        exact (show f i z ≤ 3*(1/32) from hz).trans (by norm_num)
      · change riemannianEDistOf (g i) z z < ENNReal.ofReal (r/2)
        rw [riemannianEDistOf_self]; exact ENNReal.ofReal_pos.mpr (half_pos hr)))
    (fun i j z hz ht => (bounds i j z (ball_subset_ball (by dsimp [u]; linarith : u ≤ r) hz)).2.2.2
      (by convert ht using 1; norm_num))
  exact ⟨fun i => contMDiff_bodyMorse_scalar (smooth i),hreg⟩

end DifferentialGeometry.FourManifold
