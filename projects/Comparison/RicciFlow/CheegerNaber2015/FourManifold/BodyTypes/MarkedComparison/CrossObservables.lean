import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.MarkedComparison.Observables

/-! A common smooth cross-body map transports scalar markings with small true first-jet error. -/
noncomputable section
open Set Filter Metric Function Manifold
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.HarmonicRadius
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u

theorem TendstoFirstJetsOn.eventually_close_of_same_limit {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f h : ℕ → E → V} {U : Set E} {G : E → V × (E →L[ℝ] V)}
    (hf : TendstoFirstJetsOn f U G) (hh : TendstoFirstJetsOn h U G) {K : Set E}
    (hK : IsCompact K) (hKU : K ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ z ∈ K, dist (f i z) (h i z) < ε ∧
      ‖fderiv ℝ (f i) z - fderiv ℝ (h i) z‖ < ε := by
  apply Metric.eventually_forall_of_compact_moving hK
  intro σ hσ z _ x hx hz
  have hf' := hf x (hKU hx) z hz σ hσ.tendsto_atTop
  have hh' := hh x (hKU hx) z hz σ hσ.tendsto_atTop
  have h₀ := (hf'.fst_nhds.dist hh'.fst_nhds).eventually_lt_const
    (show dist (G x).1 (G x).1 < ε by simpa using hε)
  have h₁ := (hf'.snd_nhds.dist hh'.snd_nhds).eventually_lt_const
    (show dist (G x).2 (G x).2 < ε by simpa using hε)
  exact h₀.and (by simpa only [dist_eq_norm] using h₁)

/-- In the actual original body chart, a target observation evaluated at the cross projection
and its source observation differ uniformly in value and first differential on smaller disks. -/
theorem IsConvergentBodyAtlas.eventually_cross_observable {n : ℕ} {M : ℕ → Type u}
    [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
    {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)} {J : Type*} [Fintype J]
    {x : J → ∀ i, M i} {φ : J → ∀ i, OpenPartialHomeomorph (Euc n) (M i)}
    {r s : ℝ} {b β : ContDiffBump (0 : Euc n)} (h : IsConvergentBodyAtlas g x φ r s b β)
    (a : J) (l : List J) {f : ∀ i, M i → ℝ}
    (hf : HasSmoothJetLimit (fun i => f i ∘ φ a i) (ball 0 s))
    {κ τ : ℕ → ℕ} (hκ : Tendsto κ atTop atTop) (hτ : Tendsto τ atTop atTop)
    {t ε : ℝ} (ht : t < min s b.rIn) (hε : 0 < ε) :
    let F (i : ℕ) := bodyChartMap (fun j => φ j i) r b
    let P (i : ℕ) := bodyProjectionComposite (fun j => φ j i) r b β l
    let q (i : ℕ) := bodyReadout a ∘ P (τ i) ∘ F (κ i) ∘ φ a (κ i)
    let h₁ (i : ℕ) := f (τ i) ∘ φ a (τ i) ∘ q i
    let h₀ (i : ℕ) := f (κ i) ∘ φ a (κ i)
    ∀ᶠ i in atTop, ∀ z ∈ closedBall (0 : Euc n) t, |h₁ i z - h₀ i z| < ε ∧
      ‖fderiv ℝ (h₁ i) z - fderiv ℝ (h₀ i) z‖ < ε := by
  let F (i : ℕ) := bodyChartMap (fun j => φ j i) r b
  let P (i : ℕ) := bodyProjectionComposite (fun j => φ j i) r b β l
  let q (i : ℕ) := bodyReadout a ∘ P (τ i) ∘ F (κ i) ∘ φ a (κ i)
  let U := ball (0 : Euc n) (min s b.rIn)
  have hU : U ⊆ ball 0 s := ball_subset_ball (min_le_left ..)
  obtain ⟨G,hG⟩ := hf.jets
  have hq := h.cross_readout_chart a l (min_le_left ..) (min_le_right ..) hκ hτ
  have hdq (i : ℕ) : DifferentiableOn ℝ (q i) U := by
    have hs := ((h.projection l).smooth (τ i)).comp ((h.sheet a).smooth (κ i)) (mapsTo_univ ..)
    exact (((bodyReadout_smooth a).contDiffOn.comp hs (mapsTo_univ ..)).mono hU).differentiableOn
      (by simp)
  have hgo := (hG.reindex hτ).comp hq isOpen_ball isOpen_ball hU hdq
    (fun i => (hf.smooth (τ i)).differentiableOn (by simp))
  have hsame : TendstoFirstJetsOn (fun i => (f (τ i) ∘ φ a (τ i)) ∘ q i) U G :=
    hgo.congr_limit (fun z _ => by simp)
  have h₀ : TendstoFirstJetsOn (fun i => f (κ i) ∘ φ a (κ i)) U G :=
    fun z hz => (hG.reindex hκ) z (hU hz)
  simpa only [Real.dist_eq,q,P,F,comp_def] using hsame.eventually_close_of_same_limit h₀
    (isCompact_closedBall _ _) (closedBall_subset_ball ht) hε

end DifferentialGeometry.FourManifold
