import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.CollaredCatalogue.Subsequence

/-! Finite smooth compact-body types with exact original angular markings at the central cuts. -/
noncomputable section
open Set Filter Metric Manifold Function
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry HarmonicRadius Metric.SplitCone
open DifferentialGeometry.Topology.Morse
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "I" => bodyMorseCoordinates 4

/-- At a fixed finite pattern of marked round neck models and retained sides, the original
Ricci bound, body radius bound and comparable neck scales give finitely many compact smooth
body types relative to the prescribed angular collar coordinates. -/
theorem exists_finite_angularly_marked_four_body_types {A : Type*} {J : Type} [Fintype J]
    (Q : J → RoundSphereQuotient.{0, 0} V 3) (side : J → BodyCutSide) (M : A → Type)
    [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace V (M i)] [∀ i, IsManifold (𝓡 4) ∞ (M i)]
    [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle (𝓡 4) (M i))]
    [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (p : ∀ i, M i) (h : (i : A) → (j : J) → FixedModelBodyEnd (g i) (Q j))
    {κ R r a₀ a₁ : ℝ} (hκ : 0 ≤ κ) (hR : 0 ≤ R) (hr : 0 < r) (ha₀ : 0 < a₀)
    (hRic : ∀ i, Riemannian.BonnetMyers.RicciBoundedBelow (g i) (3 * (-(κ ^ 2))))
    (hlo : ∀ i j, a₀ ≤ (h i j).scale) (hup : ∀ i j, (h i j).scale ≤ a₁) :
    let ends i j := (h i j).central (side j)
    let f i := jointBodyCut fun j => (ends i j).face
    let K i := {z | f i z ≤ 3 / 32}
    (∀ i, Pairwise fun j k => Disjoint (ends i j).endRegion (ends i k).endRegion) →
    (∀ i, (K i).Nonempty) → (∀ i z, z ∈ K i → ENNReal.ofReal r < harmonicRadius (g i) z) →
    (∀ i, K i ⊆ riemannianClosedBallOf (g i) (p i) R) →
    ∃ (hf : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (f i))
      (hreg : ∀ i z, f i z = 0 → ¬ IsCriticalPointAt I (f i) z),
      (∀ i, IsCompact {z | f i z ≤ 0}) ∧ ∃ S : Finset A, ∀ i, ∃ j ∈ S,
        EquivalentCollaredFourBodyCuts (ends i) (ends j) (fun _ => Equiv.refl _)
          (hf i) (hf j) (hreg i) (hreg j) := by
  classical
  intro ends f K hsep hK hrad hbound
  obtain ⟨hf,hreg,hcomp,_⟩ := exists_finite_original_neck_cut_bodies M g hg p (fun _ => J)
    ends hκ hR hr ha₀ hRic hlo hup hsep hK hrad hbound
  refine ⟨hf,hreg,hcomp,?_⟩
  choose x φ hφ hw _ using fun i => exists_indexed_four_body_atlas (g i) (hg i) (p i) (K i)
    (hK i) hκ hR hr (hRic i) (hrad i) (hbound i)
  let α := 3*r/4
  let u := 108*r/128
  let v := 112*r/128
  let ε := 2*r/128
  let s := 124*r/128
  let b : ContDiffBump (0 : V) := ⟨116*r/128,120*r/128,by positivity,by linarith⟩
  let β : ContDiffBump (0 : V) := ⟨112*r/128,116*r/128,by positivity,by linarith⟩
  have hwin i : {z | f i z ≤ 1/16} ⊆ bodyWindow (φ i) α := by
    intro z hz
    apply hw i
    apply mem_iUnion₂.mpr
    refine ⟨z,?_,?_⟩
    · exact (show f i z ≤ 1/16 from hz).trans (by norm_num)
    · change riemannianEDistOf (g i) z z < ENNReal.ofReal (r/2)
      rw [riemannianEDistOf_self]; exact ENNReal.ofReal_pos.mpr (half_pos hr)
  choose n W hsW hiW hdW using fun j => exists_angular_embedding (Q j)
  apply exists_finite_representatives_of_sequence
  intro a
  obtain ⟨σ,hσ,H,hfj,hj⟩ := exists_centrally_marked_atlas_subsequence (fun i => M (a i))
    (fun i => g (a i)) (fun j i => x (a i) j) (fun j i => φ (a i) j) hr
    (by dsimp [s]; linarith : s < r) (fun j i => hφ (a i) j) b β
    (by dsimp [b]; linarith) (by dsimp [β,s]; linarith) Q side (fun i => h (a i))
    ha₀ (fun i => hlo (a i)) (fun i => hup (a i)) W hsW (fun i => hsep (a i))
  obtain ⟨i,hi⟩ := (H.eventually_equivalent_collared_cuts hr
    (α := α) (u := u) (v := v) (ε := ε) (by dsimp [α]; positivity) (by dsimp [ε]; positivity)
    (by dsimp [α,ε,u]; linarith) (by dsimp [u,ε,b]; linarith) (by dsimp [u,v]; linarith)
    (lt_min (by dsimp [v,s]; linarith) (by dsimp [v,b]; linarith)) (by dsimp [u,β]; linarith)
    side (fun i => h (a (σ i))) ha₀ (fun i => hlo (a (σ i))) W hsW
    (fun j => (hiW j).injective) hdW hj (κ := fun i => i+1) (tendsto_add_atTop_nat 1)
    (τ := id) tendsto_id (fun i => hf (a (σ i))) (fun i => hreg (a (σ i)))
    (fun i => hsep (a (σ i))) hfj (fun i => hwin (a (σ i)))).exists
  exact ⟨σ i,σ (i+1),hσ (Nat.lt_succ_self _),hi⟩

end DifferentialGeometry.FourManifold
