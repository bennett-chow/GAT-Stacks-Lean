import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.CollaredCatalogue.OriginalEnd
import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.CollaredCuts.Diffeomorph

/-! Pairwise compact marked-body equivalences along the common original harmonic-atlas sequence. -/
noncomputable section
open Set Filter Metric Manifold Function
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry HarmonicRadius Metric.SplitCone
open DifferentialGeometry.Topology.Morse
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "I" => bodyMorseCoordinates 4
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

theorem IsConvergentBodyAtlas.eventually_equivalent_collared_cuts {M : ℕ → Type}
    [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace V (M i)] [∀ i, IsManifold (𝓡 4) ∞ (M i)]
    [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
    {g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i)}
    {B : Type} [Fintype B] {x : B → ∀ i, M i} {φ : B → ∀ i, OpenPartialHomeomorph V (M i)}
    {R s : ℝ} (hR : 0 < R) {b β : ContDiffBump (0 : V)} (H : IsConvergentBodyAtlas g x φ R s b β)
    {α u v ε : ℝ} (hα : 0 < α) (hε : 0 < ε) (hag : α + 2 * ε < u) (hu : u + ε < b.rIn)
    (huv : u < v) (hv : v < min s b.rIn) (hβ : u < β.rIn)
    {J : Type} [Fintype J] {Q : J → RoundSphereQuotient.{0, 0} V 3} (side : J → BodyCutSide)
    (h : (i : ℕ) → (j : J) → FixedModelBodyEnd (g i) (Q j))
    {A₀ : ℝ} (hA₀ : 0 < A₀) (hlo : ∀ i j, A₀ ≤ (h i j).scale)
    {n : J → ℕ} (W : (j : J) → (Q j).Q → Euc(n j))
    (hsW : ∀ j, ContMDiff (𝓡 3) (𝓡 (n j)) ∞ (W j)) (hiW : ∀ j, Injective (W j))
    (hdW : ∀ j q, Injective (mfderiv (𝓡 3) (𝓡 (n j)) (W j) q))
    (hobs : ∀ j k a, HasSmoothJetLimit (fun i => shellObservation (h i j).embedding
      (angularBodyTest (W j) k) ∘ φ a i) (ball 0 s))
    {κ τ : ℕ → ℕ} (hκ : Tendsto κ atTop atTop) (hτ : Tendsto τ atTop atTop) :
    let ends i j := (h i j).central (side j)
    let f i := jointBodyCut (fun j => (ends i j).face)
    ∀ (hf : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (f i))
      (hreg : ∀ i x, f i x = 0 → ¬ IsCriticalPointAt I (f i) x),
      (∀ i, Pairwise fun j k => Disjoint (ends i j).endRegion (ends i k).endRegion) →
      (∀ a, HasSmoothJetLimit (fun i => f i ∘ φ a i) (ball 0 s)) →
      (∀ i, {z | f i z ≤ 1 / 16} ⊆ bodyWindow (fun j => φ j i) α) →
      ∀ᶠ i in atTop, EquivalentCollaredFourBodyCuts (ends (κ i)) (ends (τ i))
        (fun _ => Equiv.refl _) (hf _) (hf _) (hreg _) (hreg _) := by
  classical
  intro ends f hf hreg hsep hfobs hcapture
  let list := (Finset.univ : Finset B).toList
  have hall (a : B) : a ∈ list := Finset.mem_toList.mpr (Finset.mem_univ _)
  have hαu : α ≤ u := by linarith
  have hur := (huv.trans (hv.trans_le (min_le_left ..))).trans H.window_inside
  have hmid i (j : J) : (h i j).embedding '' roundShell (Q j) (95/64) (97/64) ⊆
      bodyWindow (fun a => φ a i) u := by
    apply (central_shell_inside_buffer (ends i) (fun _ => rfl) (hsep i) j).trans
    exact (hcapture i).trans (iUnion_mono (fun _ => image_mono (ball_subset_ball hαu)))
  have allEnds := Filter.eventually_all.mpr (fun j => H.eventually_align_original_shell hR
    list hall hα hε hag hu huv hv hβ (hsW j) (hiW j) (hdW j)
    (l := 95/64) (a := 191/128) (b' := 383/256) (c := 385/256) (d := 193/128) (r := 97/64)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hA₀ (fun i => (h i j).scale) (fun i => (h i j).scale_pos)
    (fun i => hlo i j) (fun i => (h i j).center) (fun i => (h i j).embedding)
    (fun i => (h i j).shell) (fun i => (h i j).error_le) (fun i => hmid i j) (hobs j) hκ hτ)
  have htrans := H.eventually_transfer_observables list hall hα hε hag hu huv hv hβ
    (by norm_num : 0 < (1/128:ℝ)) f hfobs hκ hτ
  filter_upwards [allEnds,htrans] with i hD ht
  let T := bodyTransfer (fun j => φ j (κ i)) (fun j => φ j (τ i)) R b β list
  let U : TopologicalSpace.Opens (M (κ i)) := ⟨bodyWindow (fun j => φ j (κ i)) u,
    isOpen_bodyWindow _ fun j => (ball_subset_ball hur.le).trans (H.chart j (κ i)).source_subset⟩
  let S (j : J) := (h (τ i) j).embedding '' roundShell (Q j) (191/128) (193/128)
  have hsdis : Pairwise fun j k => Disjoint (S j) (S k) := fun j k hjk =>
    (hsep (τ i) hjk).mono (central_shell_subset_endRegion (ends _ j) rfl
      (by norm_num) (by norm_num))
      (central_shell_subset_endRegion (ends _ k) rfl (by norm_num) (by norm_num))
  choose D hm hout using hD
  obtain ⟨F,hF,hout'⟩ := exists_joint_disjoint_diffeomorph S hsdis D hout
  have hmatch (j : J) (q : positiveRadius × (Q j).Q)
      (hq : q ∈ roundShell (Q j) (383/256) (385/256)) :
      F (T ((h (κ i) j).embedding q)) = (h (τ i) j).embedding q := by
    have htarget : (h (τ i) j).embedding q ∈ S j := mem_image_of_mem _
      ⟨by linarith [hq.1],by linarith [hq.2]⟩
    have hT := hm j q hq
    have hsrc : T ((h (κ i) j).embedding q) ∈ S j := by
      by_contra hn
      have he := hout j _ hn
      exact hn ((he.symm.trans hT) ▸ htarget)
    exact (hF j _ hsrc).trans hT
  apply equivalent_collared_cuts_of_original_transfer (ends (κ i)) (ends (τ i)) (fun _ => rfl)
    (fun _ => rfl) (hsep _) (hsep _) (fun _ => rfl) (fun _ => Equiv.refl _) T F U ht.1 ht.2.1
    hout' hmatch (hf _) (hf _) (hreg _) (hreg _)
  · exact fun z hz => (iUnion_mono (fun _ => image_mono (ball_subset_ball hαu))) (hcapture _ hz)
  · exact fun z hz => ht.2.2.1 (hcapture _ hz)
  · intro z hz
    obtain ⟨a,y,hy,rfl⟩ := mem_iUnion.mp hz
    exact (ht.2.2.2 a y hy).1

end DifferentialGeometry.FourManifold
