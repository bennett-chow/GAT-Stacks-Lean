import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.Comparison.ProjectionLimits

/-! Comparing the retraction of one geometric body with the embedding of another body. -/
noncomputable section
open Set Filter Function Metric
open scoped Topology ContDiff
namespace DifferentialGeometry.FourManifold
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem TendstoFirstJetsOn.reindex {f : ℕ → E → V} {U : Set E} {G : E → V × (E →L[ℝ] V)}
    (h : TendstoFirstJetsOn f U G) {κ : ℕ → ℕ} (hκ : Tendsto κ atTop atTop) :
    TendstoFirstJetsOn (fun i => f (κ i)) U G :=
  fun x hx z hz σ hσ => h x hx z hz (κ ∘ σ) (hκ.comp hσ)

theorem TendstoFirstJetsOn.unique {f : ℕ → E → V} {U : Set E} {G H : E → V × (E →L[ℝ] V)}
    (hG : TendstoFirstJetsOn f U G) (hH : TendstoFirstJetsOn f U H) : EqOn G H U :=
  fun x hx => tendsto_nhds_unique (hG x hx (fun _ => x) tendsto_const_nhds id tendsto_id)
    (hH x hx (fun _ => x) tendsto_const_nhds id tendsto_id)

theorem TendstoFirstJetsOn.congr_limit {f : ℕ → E → V} {U : Set E}
    {G H : E → V × (E →L[ℝ] V)} (h : TendstoFirstJetsOn f U G) (he : EqOn G H U) :
    TendstoFirstJetsOn f U H := fun x hx z hz σ hσ => (he hx) ▸ h x hx z hz σ hσ

theorem TendstoFirstJetsOn.congr_maps {f h : ℕ → E → V} {U : Set E} {G : E → V × (E →L[ℝ] V)}
    (hf : TendstoFirstJetsOn f U G) (hU : IsOpen U) (he : ∀ i, EqOn (f i) (h i) U) :
    TendstoFirstJetsOn h U G := by
  intro x hx z hz σ hσ
  apply (hf x hx z hz σ hσ).congr'
  filter_upwards [hz.eventually (hU.mem_nhds hx)] with i hi
  have he' : f (σ i) =ᶠ[𝓝 (z i)] h (σ i) := by
    filter_upwards [hU.mem_nhds hi] with y hy using he _ hy
  exact Prod.ext he'.self_of_nhds he'.fderiv_eq

/-- Even when the source body and target body indices move independently, projecting
the source sheet into the target preserves the common limiting first jet. -/
theorem TendstoFirstJetsOn.cross_projection {P : ℕ → V → V} {f : ℕ → E → V}
    {U : Set E} {G : E → V × (E →L[ℝ] V)} (hf : TendstoFirstJetsOn f U G)
    (hP : HasSmoothJetLimit P univ) (hU : IsOpen U) (hd : ∀ i, DifferentiableOn ℝ (f i) U)
    (hfix : ∀ i x, P i (f i x) = f i x) {κ τ : ℕ → ℕ}
    (hκ : Tendsto κ atTop atTop) (hτ : Tendsto τ atTop atTop) :
    TendstoFirstJetsOn (fun i => P (τ i) ∘ f (κ i)) U G := by
  obtain ⟨H,hH⟩ := hP.jets
  have hdP (i : ℕ) := (hP.smooth i).differentiableOn (by simp)
  have hdiag := hH.comp hf hU isOpen_univ (mapsTo_univ ..) hd hdP
  have hcomp := (hH.reindex hτ).comp (hf.reindex hκ) hU isOpen_univ
    (mapsTo_univ ..) (fun i => hd (κ i)) (fun i => hdP (τ i))
  exact hcomp.congr_limit ((hdiag.congr_maps hU (fun i x _ => hfix i x)).unique hf)

/-- Fixed readout coordinates turn the moving cross projection into the identity up to
a genuine first-jet error tending to zero on interior chart windows. -/
theorem TendstoFirstJetsOn.cross_readout {P : ℕ → V → V} {f : ℕ → E → V}
    {U : Set E} {G : E → V × (E →L[ℝ] V)} (hf : TendstoFirstJetsOn f U G)
    (hP : HasSmoothJetLimit P univ) (hU : IsOpen U) (hd : ∀ i, DifferentiableOn ℝ (f i) U)
    (hfix : ∀ i x, P i (f i x) = f i x) {q : V → E} (hq : ContDiff ℝ ∞ q)
    (hread : ∀ i, EqOn (q ∘ f i) id U) {κ τ : ℕ → ℕ}
    (hκ : Tendsto κ atTop atTop) (hτ : Tendsto τ atTop atTop) :
    TendstoFirstJetsOn (fun i => q ∘ P (τ i) ∘ f (κ i)) U
      (fun x => (x,ContinuousLinearMap.id ℝ E)) := by
  have hq' := tendstoFirstJetsOn_const (U := (univ : Set V))
    (fun x _ => hq.contDiffAt.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞))
  have hqd (i : ℕ) := (hq.differentiable (by simp)).differentiableOn (s := univ)
  have hcross := hf.cross_projection hP hU hd hfix hκ hτ
  have hdP (i : ℕ) := (hP.smooth i).differentiableOn (by simp)
  have h' := hq'.comp hcross hU isOpen_univ (mapsTo_univ ..)
    (fun i => (hdP (τ i)).comp (hd (κ i)) (mapsTo_univ ..)) hqd
  have hd0 := (hq'.comp hf hU isOpen_univ (mapsTo_univ ..) hd hqd).congr_maps hU hread
  have hid := tendstoFirstJetsOn_const (U := U) (f := id) (fun _ _ => contDiffAt_id)
  have he := hd0.unique hid
  exact h'.congr_limit fun x hx => by simpa only [id_eq,fderiv_id] using he hx

end DifferentialGeometry.FourManifold
