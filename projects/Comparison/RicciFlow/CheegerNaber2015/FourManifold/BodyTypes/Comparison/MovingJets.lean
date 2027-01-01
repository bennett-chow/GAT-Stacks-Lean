import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.Comparison.AtlasJets
import RicciFlow.CheegerNaber2015.RegularConvergence.CompactCriteria

/-! First jets along moving chart parameters and moving body indices. -/
noncomputable section
open Set Metric Filter Function
open scoped Topology ContDiff
namespace DifferentialGeometry.FourManifold
variable {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Convergence of values and true spatial differentials along all sequences of parameters
converging to a point in the indicated window. -/
def TendstoFirstJetsOn (f : ℕ → E → V) (U : Set E) (G : E → V × (E →L[ℝ] V)) : Prop :=
  ∀ x ∈ U, ∀ (z : ℕ → E), Tendsto z atTop (𝓝 x) → ∀ (σ : ℕ → ℕ), Tendsto σ atTop atTop →
    Tendsto (fun i => (f (σ i) (z i),fderiv ℝ (f (σ i)) (z i))) atTop (𝓝 (G x))

/-- A fixed continuously differentiable map has its own usual first-jet limit. -/
theorem tendstoFirstJetsOn_const {U : Set E} {f : E → V}
    (h : ∀ x ∈ U, ContDiffAt ℝ 1 f x) :
    TendstoFirstJetsOn (fun _ => f) U (fun x => (f x,fderiv ℝ f x)) := by
  intro x hx z hz σ hσ
  exact ((h x hx).continuousAt.tendsto.comp hz).prodMk_nhds
    (((h x hx).fderiv_right (m := 0) (by simp)).continuousAt.tendsto.comp hz)

/-- Restriction to any interior subwindow of uniform convergence on a closed parameter ball. -/
theorem tendstoFirstJetsOn_of_uniform_closedBall {r : ℝ} {f : ℕ → E → V}
    {G : closedBall (0 : E) r → V × (E →L[ℝ] V)} (hc : Continuous G)
    (ht : TendstoUniformly (fun i (z : closedBall (0 : E) r) =>
      (f i z, fderiv ℝ (f i) z.val)) G atTop) :
    ∃ G' : E → V × (E →L[ℝ] V), TendstoFirstJetsOn f (ball 0 r) G' := by
  classical
  let G' (x : E) := if hx : x ∈ closedBall (0 : E) r then G ⟨x,hx⟩ else 0
  refine ⟨G',fun x hx z hz σ hσ => ?_⟩
  let a : closedBall (0 : E) r := ⟨x,ball_subset_closedBall hx⟩
  let w (i : ℕ) : closedBall (0 : E) r := if hi : z i ∈ closedBall (0 : E) r then ⟨z i,hi⟩ else a
  have he : ∀ᶠ i in atTop, (w i).val = z i := by
    filter_upwards [hz.eventually (isOpen_ball.mem_nhds hx)] with i hi
    have hi' : z i ∈ closedBall (0 : E) r := ball_subset_closedBall hi
    simp only [w,dite_eq_left hi']
  have hw : Tendsto w atTop (𝓝 a) := tendsto_subtype_rng.mpr (hz.congr' (he.mono fun _ h => h.symm))
  have hsub : TendstoUniformly (fun i (q : closedBall (0 : E) r) =>
      (f (σ i) q,fderiv ℝ (f (σ i)) q.val)) G atTop := Metric.tendstoUniformly_iff.mpr
    (fun ε hε => hσ.eventually (Metric.tendstoUniformly_iff.mp ht ε hε))
  have h := hsub.tendsto_comp (hc.continuousAt (x := a)) hw
  have hG : G' x = G a := by
    dsimp only [G']
    split_ifs with hx'
    · rfl
    · exact (hx' (ball_subset_closedBall hx)).elim
  rw [hG]
  exact h.congr' (he.mono fun i hi => by simp only [hi])

/-- Each factor in a product of moving jets can be studied independently. -/
theorem TendstoFirstJetsOn.prodMk {U : Set E} {f : ℕ → E → V} {h : ℕ → E → W}
    {G : E → V × (E →L[ℝ] V)} {H : E → W × (E →L[ℝ] W)}
    (hf : TendstoFirstJetsOn f U G) (hh : TendstoFirstJetsOn h U H) (hU : IsOpen U)
    (hdf : ∀ i, DifferentiableOn ℝ (f i) U) (hdh : ∀ i, DifferentiableOn ℝ (h i) U) :
    TendstoFirstJetsOn (fun i x => (f i x,h i x)) U
      (fun x => (((G x).1,(H x).1),((G x).2).prod (H x).2)) := by
  intro x hx z hz σ hσ
  have hf' := hf x hx z hz σ hσ
  have hh' := hh x hx z hz σ hσ
  have hD : Tendsto (fun i => (fderiv ℝ (f (σ i)) (z i)).prod (fderiv ℝ (h (σ i)) (z i)))
      atTop (𝓝 ((G x).2.prod (H x).2)) :=
    (((ContinuousLinearMap.prodL (𝕜 := ℝ) (E := E) (F := V) (G := W) ℝ).continuous.tendsto _).comp
      (hf'.snd_nhds.prodMk_nhds hh'.snd_nhds))
  apply ((hf'.fst_nhds.prodMk_nhds hh'.fst_nhds).prodMk_nhds hD).congr'
  filter_upwards [hz.eventually (hU.mem_nhds hx)] with i hi
  exact Prod.ext rfl (((hdf _ _ hi).differentiableAt (hU.mem_nhds hi)).fderiv_prodMk
    ((hdh _ _ hi).differentiableAt (hU.mem_nhds hi))).symm

/-- Composition of moving jets at interior points. -/
theorem TendstoFirstJetsOn.comp {U : Set E} {S : Set V} {f : ℕ → E → V} {h : ℕ → V → W}
    {G : E → V × (E →L[ℝ] V)} {H : V → W × (V →L[ℝ] W)}
    (hh : TendstoFirstJetsOn h S H) (hf : TendstoFirstJetsOn f U G)
    (hU : IsOpen U) (hS : IsOpen S) (hG : MapsTo (fun x => (G x).1) U S)
    (hdf : ∀ i, DifferentiableOn ℝ (f i) U) (hdh : ∀ i, DifferentiableOn ℝ (h i) S) :
    TendstoFirstJetsOn (fun i => h i ∘ f i) U
      (fun x => ((H (G x).1).1,((H (G x).1).2).comp (G x).2)) := by
  intro x hx z hz σ hσ
  have hf' := hf x hx z hz σ hσ
  have hh' := hh _ (hG hx) _ hf'.fst_nhds σ hσ
  apply (hh'.fst_nhds.prodMk_nhds (((ContinuousLinearMap.compL ℝ E V W).continuous₂.tendsto _).comp
    (hh'.snd_nhds.prodMk_nhds hf'.snd_nhds))).congr'
  filter_upwards [hz.eventually (hU.mem_nhds hx),hf'.fst_nhds.eventually (hS.mem_nhds (hG hx))]
    with i hi hi'
  exact Prod.ext rfl (fderiv_comp _ ((hdh _ _ hi').differentiableAt (hS.mem_nhds hi'))
    ((hdf _ _ hi).differentiableAt (hU.mem_nhds hi))).symm

end DifferentialGeometry.FourManifold
