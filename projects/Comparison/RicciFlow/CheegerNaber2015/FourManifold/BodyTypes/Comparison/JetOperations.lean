import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.Comparison.MovingJets

/-! A calculus for smooth moving maps with convergent first jets on open windows. -/
noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace DifferentialGeometry.FourManifold
variable {E V W Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Each member is a genuinely smooth map on the window, with one common moving first-jet limit. -/
structure HasSmoothJetLimit (f : ℕ → E → V) (U : Set E) : Prop where
  smooth : ∀ i, ContDiffOn ℝ ∞ (f i) U
  jets : ∃ G : E → V × (E →L[ℝ] V), TendstoFirstJetsOn f U G

theorem HasSmoothJetLimit.of_smooth {f : E → V} (hf : ContDiff ℝ ∞ f) (U : Set E) :
    HasSmoothJetLimit (fun _ => f) U :=
  ⟨fun _ => hf.contDiffOn,_,tendstoFirstJetsOn_const fun x _ => hf.contDiffAt.of_le (by simp)⟩

theorem HasSmoothJetLimit.comp {f : ℕ → E → V} {h : ℕ → V → W} {U : Set E}
    (hh : HasSmoothJetLimit h univ) (hf : HasSmoothJetLimit f U) (hU : IsOpen U) :
    HasSmoothJetLimit (fun i => h i ∘ f i) U := by
  obtain ⟨G,hG⟩ := hf.jets
  obtain ⟨H,hH⟩ := hh.jets
  exact ⟨fun i => (hh.smooth i).comp (hf.smooth i) (mapsTo_univ ..),_,
    hH.comp hG hU isOpen_univ (mapsTo_univ ..)
      (fun i => (hf.smooth i).differentiableOn (by simp))
      (fun i => (hh.smooth i).differentiableOn (by simp))⟩

theorem HasSmoothJetLimit.prodMk {f : ℕ → E → V} {h : ℕ → E → W} {U : Set E}
    (hf : HasSmoothJetLimit f U) (hh : HasSmoothJetLimit h U) (hU : IsOpen U) :
    HasSmoothJetLimit (fun i x => (f i x,h i x)) U := by
  obtain ⟨G,hG⟩ := hf.jets
  obtain ⟨H,hH⟩ := hh.jets
  exact ⟨fun i => (hf.smooth i).prodMk (hh.smooth i),_,hG.prodMk hH hU
    (fun i => (hf.smooth i).differentiableOn (by simp))
    (fun i => (hh.smooth i).differentiableOn (by simp))⟩

theorem HasSmoothJetLimit.combine {f : ℕ → E → V} {h : ℕ → E → W} {U : Set E}
    (hf : HasSmoothJetLimit f U) (hh : HasSmoothJetLimit h U) (hU : IsOpen U)
    {A : V × W → Z} (hA : ContDiff ℝ ∞ A) :
    HasSmoothJetLimit (fun i x => A (f i x,h i x)) U :=
  (HasSmoothJetLimit.of_smooth hA univ).comp (hf.prodMk hh hU) hU

/-- Multiplying by a fixed bump supported strictly inside the common chart window produces
globally smooth maps with convergent moving first jets on the whole parameter space. -/
theorem HasSmoothJetLimit.cutoff [HasContDiffBump E] {f : ℕ → E → V} {s : ℝ}
    (hf : HasSmoothJetLimit f (ball 0 s))
    (β : ContDiffBump (0 : E)) (hβ : β.rOut < s) :
    HasSmoothJetLimit (fun i z => β z • f i z) univ := by
  classical
  have hloc : HasSmoothJetLimit (fun i z => β z • f i z) (ball 0 s) :=
    (HasSmoothJetLimit.of_smooth β.contDiff _).combine hf isOpen_ball
      (contDiff_fst.smul contDiff_snd)
  let D := (closedBall (0 : E) β.rOut)ᶜ
  have hzero (i : ℕ) {w : E} (hw : w ∈ D) :
      (fun z => β z • f i z) =ᶠ[𝓝 w] (fun _ => 0) := by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hw] with z hz
    rw [β.zero_of_le_dist (lt_of_not_ge (mt mem_closedBall.mpr hz)).le,zero_smul]
  obtain ⟨G,hG⟩ := hloc.jets
  refine ⟨fun i => contDiffOn_univ.mpr (contDiff_iff_contDiffAt.mpr (fun z => ?_)),
    fun z => if z ∈ ball 0 s then G z else 0,?_⟩
  · by_cases hz : z ∈ ball (0:E) s
    · exact (hloc.smooth i).contDiffAt (isOpen_ball.mem_nhds hz)
    · exact contDiffAt_const.congr_of_eventuallyEq
        (hzero i (fun hc => hz (closedBall_subset_ball hβ hc)))
  · intro x _ z hz σ hσ
    dsimp only
    by_cases hx : x ∈ ball (0:E) s
    · rw [ite_eq_left hx]
      exact hG x hx z hz σ hσ
    · rw [ite_eq_right hx]
      have hx' : x ∈ D := fun hc => hx (closedBall_subset_ball hβ hc)
      apply tendsto_const_nhds.congr'
      filter_upwards [hz.eventually (isClosed_closedBall.isOpen_compl.mem_nhds hx')] with i hi
      have he := hzero (σ i) hi
      exact Prod.ext he.self_of_nhds.symm (by simpa using he.fderiv_eq (𝕜 := ℝ) |>.symm)

end DifferentialGeometry.FourManifold
