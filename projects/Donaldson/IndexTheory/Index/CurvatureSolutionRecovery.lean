import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.CurvatureSolutionRecovery
open Filter Topology
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The genuine signed curvature equation forces the reconstruction identity.
Only the left inverse is needed for this direction. -/
theorem reconstruction
    (L : P →L[ℝ] Z) (T3 : Z →L[ℝ] P)
    (hl : T3.comp L=ContinuousLinearMap.id ℝ P)
    (B : E →L[ℝ] E →L[ℝ] Z) (c η : Z) (u : E)
    (f1 : P × E → Z)
    (hf1 : f1=fun x => B (u+x.2) (u+x.2)-(c+L x.1))
    (x : P × E) (hx : f1 x=η) :
    x.1=T3 (-η-c)+T3 (B (u+x.2) (u+x.2)) := by
  have hb : B (u+x.2) (u+x.2)=η+(c+L x.1) := by
    exact sub_eq_iff_eq_add.mp (by simpa only [hf1] using hx)
  have hv : L x.1=B (u+x.2) (u+x.2)-η-c := by rw [hb]; abel
  have hi := congrArg (fun A : P →L[ℝ] P => A x.1) hl
  change T3 (L x.1)=x.1 at hi
  rw [← hi,hv]
  simp only [map_sub,map_neg]
  abel

/-- Strong spinor convergence on the supplied subsequence forces strong
connection and full-pair convergence on that SAME subsequence. The limit solves
both genuine equations. No reconstruction equation or coefficient convergence
is assumed; no second subsequence is chosen. -/
theorem same_subsequence_solution_limit
    (L : P →L[ℝ] Z) (T3 : Z →L[ℝ] P)
    (hl : T3.comp L=ContinuousLinearMap.id ℝ P)
    (B : E →L[ℝ] E →L[ℝ] Z) (c η : Z) (u : E)
    (f1 : P × E → Z) (G : P × E → F)
    (hf1 : f1=fun x => B (u+x.2) (u+x.2)-(c+L x.1))
    (hG : Continuous G) (x : ℕ → P × E)
    (hx : ∀ n, G (x n)=0 ∧ f1 (x n)=η)
    (φ : ℕ → ℕ) (w : E)
    (hw : Tendsto (fun n => u+(x (φ n)).2) atTop (𝓝 w)) :
    let y : P × E := (T3 (-η-c)+T3 (B w w),w-u)
    Tendsto (fun n => x (φ n)) atTop (𝓝 y) ∧ G y=0 ∧ f1 y=η := by
  dsimp only
  have hB : Continuous (fun v => B v v) :=
    B.continuous₂.comp (continuous_id.prodMk continuous_id)
  have hp : Tendsto (fun n => (x (φ n)).1) atTop
      (𝓝 (T3 (-η-c)+T3 (B w w))) := by
    have hc0 : Continuous (fun v => T3 (-η-c)+T3 (B v v)) :=
      continuous_const.add (T3.continuous.comp hB)
    have hc := (hc0.tendsto w).comp hw
    exact hc.congr (fun n => (reconstruction L T3 hl B c η u f1 hf1
      (x (φ n)) (hx (φ n)).2).symm)
  have hs : Tendsto (fun n => (x (φ n)).2) atTop (𝓝 (w-u)) := by
    have ht := hw.sub_const u
    simpa only [add_sub_cancel_left] using ht
  have hxy : Tendsto (fun n => x (φ n)) atTop
      (𝓝 (T3 (-η-c)+T3 (B w w),w-u)) := hp.prodMk_nhds hs
  refine ⟨hxy,?_,?_⟩
  · exact tendsto_nhds_unique ((hG.tendsto _).comp hxy)
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : F)) atTop (𝓝 0)).congr
        (fun n => (hx (φ n)).1.symm))
  · have hc : Continuous f1 := by
      rw [hf1]
      exact (hB.comp (continuous_const.add continuous_snd)).sub
        (continuous_const.add (L.continuous.comp continuous_fst))
    exact tendsto_nhds_unique ((hc.tendsto _).comp hxy)
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => η) atTop (𝓝 η)).congr
        (fun n => (hx (φ n)).2.symm))
end IndexTheory.Index.CurvatureSolutionRecovery
#lint- only unusedArguments simpNF synTaut
