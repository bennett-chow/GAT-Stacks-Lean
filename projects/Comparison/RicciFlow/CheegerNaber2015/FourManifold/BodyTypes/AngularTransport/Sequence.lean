import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.AngularTransport.BodyChart
import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.AngularTransport.Joint

/-! The retained body maps preserve each marking after a supported collar correction. -/
noncomputable section
open Set Filter Metric Manifold Function
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry HarmonicRadius Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J₀" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

theorem IsConvergentBodyAtlas.eventually_align_original_shell {M : ℕ → Type*}
    [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace V (M i)] [∀ i, IsManifold (𝓡 4) ∞ (M i)]
    [∀ i, T2Space (M i)] [∀ i, Nonempty (M i)] {g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i)}
    {J : Type*} [Fintype J] {x : J → ∀ i, M i} {φ : J → ∀ i, OpenPartialHomeomorph V (M i)}
    {R s : ℝ} (hR : 0 < R) {b β : ContDiffBump (0 : V)} (h : IsConvergentBodyAtlas g x φ R s b β)
    (list : List J) (hall : ∀ j, j ∈ list) {α u v ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (hag : α + 2 * ε < u) (hu : u + ε < b.rIn) (huv : u < v) (hv : v < min s b.rIn)
    (hβ : u < β.rIn) {n : ℕ} {Q : RoundSphereQuotient V 3} {W : Q.Q → Euc n}
    (hW : ContMDiff (𝓡 3) (𝓡 n) ∞ W) (hi : Injective W)
    (hd : ∀ q, Injective (mfderiv (𝓡 3) (𝓡 n) W q)) {l a b' c d r A₀ : ℝ}
    (hl : 11 / 8 ≤ l) (hla : l < a) (hab : a < b') (hbc : b' ≤ c) (hcd : c < d)
    (hdr : d < r) (hr : r ≤ 13 / 8) (hA₀ : 0 < A₀)
    (A : ℕ → ℝ) (hA : ∀ i, 0 < A i) (hlo : ∀ i, A₀ ≤ A i) (p : ∀ i, M i)
    (e : (i : ℕ) → PartialDiffeomorph J₀ (𝓡 4) (positiveRadius × Q.Q) (M i) ∞)
    {η : ℕ → ℝ} (H : ∀ i, IsMarkedC1RoundShellApproximation Q
      (scaleMetric (A i ^ 2) (sq_pos_of_pos (hA i)) (g i)) (p i) (1 / 2) 2 (η i) (e i))
    (hη : ∀ i, η i ≤ 1 / 64)
    (hwin : ∀ i, e i '' roundShell Q l r ⊆ bodyWindow (fun j => φ j i) u)
    (hobs : ∀ k j, HasSmoothJetLimit (fun i => shellObservation (e i) (angularBodyTest W k) ∘
      φ j i) (ball 0 s))
    {κ τ : ℕ → ℕ} (hκ : Tendsto κ atTop atTop) (hτ : Tendsto τ atTop atTop) :
    let T (i : ℕ) := bodyTransfer (fun j => φ j (κ i)) (fun j => φ j (τ i)) R b β list
    ∀ᶠ i in atTop, ∃ D : M (τ i) ≃ₘ⟮𝓡 4,𝓡 4⟯ M (τ i),
      (∀ q ∈ roundShell Q b' c, D (T i (e (κ i) q)) = e (τ i) q) ∧
      ∀ y ∉ e (τ i) '' roundShell Q a d, D y = y := by
  intro T
  obtain ⟨θ,hθ,halign⟩ := exists_body_chart_angular_alignment hW hi hd hl hla hab hbc hcd hdr hr hA₀
  let f (j : Option (Option (Fin n))) (i : ℕ) := shellObservation (e i) (angularBodyTest W j)
  have hsub (i : ℕ) : roundShell Q 1 (15/8) ⊆ (e i).source := fun _ hq => (H i).source
    ⟨(by norm_num : (1/2:ℝ) ≤ 1).trans hq.1,hq.2.trans (by norm_num)⟩
  have hsm (j i) : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (f j i) :=
    (shellObservation_smooth (e i) (angularBodyTest_smooth hW j)
      (isCompact_roundShell Q zero_lt_one) (angularBodyTest_support W j) (hsub i)).1
  have hh := Filter.eventually_all.mpr (fun j => h.eventually_transfer_observables list hall hα hε
    hag hu huv hv hβ hθ (f j) (hobs j) hκ hτ)
  filter_upwards [hh] with i hB
  let U := openCartesianAnnulus l r
  let X := e (κ i) ∘ roundShellCover Q
  have hp {z : V} (hz : z ∈ U) : roundShellCover Q z ∈ roundShell Q l r := by
    change (roundShellCover Q z).1.val ∈ Icc l r
    rw [roundShellCover_radius Q z (norm_pos_iff.mp (by linarith [hz.1]))]
    exact ⟨hz.1.le,hz.2.le⟩
  have hw {z : V} (hz : z ∈ U) : X z ∈ bodyWindow (fun j => φ j (κ i)) u :=
    hwin _ (mem_image_of_mem _ (hp hz))
  have hloc := (hB none).2.1
  have hX : ContMDiffOn (𝓡 4) (𝓡 4) ∞ X U :=
    ((H (κ i)).collar_data (by norm_num)).1.mono
      (fun z hz => ⟨by linarith [hz.1],by linarith [hz.2]⟩)
  have hur := (huv.trans (hv.trans_le (min_le_left ..))).trans h.window_inside
  apply halign _ _ (g (κ i)) (p (κ i)) (A (κ i)) (hA _) (e (κ i)) (e (τ i)) (T i)
    (η _) (hlo _) (H _) (hη _) (hsub _)
  · exact fun z hz => ((hloc ⟨_,hw hz⟩).contMDiffAt.comp z
      (hX.contMDiffAt (U.isOpen.mem_nhds hz))).contMDiffWithinAt
  · intro z hz
    obtain ⟨j,y,hy,he⟩ := mem_iUnion.mp (hw hz)
    refine ⟨x j (κ i),R,φ j (κ i),y,hR,h.chart j _,ball_subset_ball hur.le hy,he,fun k => ?_⟩
    have hvd := (hB k).2.2.2 j y hy
    refine ⟨hvd.1,?_⟩
    have hφ := (h.chart j (κ i)).smooth.contMDiffAt
      (isOpen_ball.mem_nhds (ball_subset_ball hur.le hy))
    have ht := (hloc ⟨_,he.symm ▸ hw hz⟩).contMDiffAt
    have h₁ := ((hsm k (τ i)).contMDiffAt.comp y (ht.comp y hφ)).contDiffAt.differentiableAt
      (by simp)
    have h₂ := ((hsm k (κ i)).contMDiffAt.comp y hφ).contDiffAt.differentiableAt (by simp)
    exact (show fderiv ℝ (fun v => f k (τ i) (T i (φ j (κ i) v)) - f k (κ i) (φ j (κ i) v)) y =
      fderiv ℝ (f k (τ i) ∘ T i ∘ φ j (κ i)) y - fderiv ℝ (f k (κ i) ∘ φ j (κ i)) y from
      fderiv_fun_sub h₁ h₂) ▸ hvd.2

end DifferentialGeometry.FourManifold
