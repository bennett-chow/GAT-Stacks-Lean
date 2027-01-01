/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.EllipticBootstrap.FirstJetCutoff
import RicciFlow.CheegerNaber2015.HarmonicRadius.EllipticBootstrap.WeakRegularity

/-! # Local weak divergence Schauder regularity on an arbitrary open parameter set -/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff NNReal
namespace DifferentialGeometry.HarmonicRadius
open Analysis Analysis.Schauder

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "b" => EuclideanSpace.basisFun (Fin n) ℝ
local notation "BC" => BoundedContinuousFunction E ℝ

theorem HasFrameDivergence.congr_mono {ι : Type*} [Fintype ι] {v : ι → E} {U V : Set E}
    {Y Z : ι → E → ℝ} {f g : E → ℝ} (h : HasFrameDivergence v U Y f) (hVU : V ⊆ U)
    (hY : ∀ i, EqOn (Z i) (Y i) V) (hf : EqOn g f V) : HasFrameDivergence v V Z g := by
  intro ψ hψ hc hs
  apply Eq.trans _ (h ψ hψ hc (hs.trans hVU))
  apply integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ V
  · simp only [hf hx, fun i => hY i hx]
  · have h0 : x ∉ tsupport ψ := fun h => hx (hs h)
    simp only [image_eq_zero_of_notMem_tsupport h0, fderiv_of_notMem_tsupport ℝ h0,
      zero_apply, zero_mul, Finset.sum_const_zero]

theorem eqOn_fderiv_of_open {E' F : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E'} (hU : IsOpen U) {f g : E' → F}
    (h : EqOn f g U) : EqOn (fderiv ℝ f) (fderiv ℝ g) U := by
  intro x hx
  have he : f =ᶠ[𝓝 x] g := Filter.mem_of_superset (hU.mem_nhds hx) (fun _ hy => h hy)
  exact he.fderiv_eq

variable [NeZero n]

theorem contDiffOn_two_of_local_weak_divergence {U : Set E} (hU : IsOpen U)
    {A : Fin n → Fin n → E → ℝ} (hpos : ∀ x ∈ U, Matrix.PosDef (fun i j => A i j x))
    (hA : ∀ i j, ContDiffOn ℝ 1 (A i j) U) {α : ℝ≥0} (hα : 0 < α) (hα' : α < 1)
    (hAD : ∀ i j, LocallyHolderOn α (fderiv ℝ (A i j)) U) {u f : E → ℝ}
    (hu : ContDiffOn ℝ 1 u U) (huD : LocallyHolderOn α (fderiv ℝ u) U)
    (hf : LocallyHolderOn α f U) (hw : HasFrameDivergence b U
      (fun i x => ∑ j, A i j x * fderiv ℝ u x (b j)) f) :
    ContDiffOn ℝ 2 u U ∧ LocallyHolderOn α (fderiv ℝ (fderiv ℝ u)) U := by
  have hloc (c : E) (hc : c ∈ U) : ∃ ρ : ℝ, 0 < ρ ∧ ContDiffOn ℝ 2 u (ball c ρ) ∧
      ∃ C, HolderOnWith C α (fderiv ℝ (fderiv ℝ u)) (ball c ρ) := by
    obtain ⟨V, hV, Cu, hCu⟩ := huD c hc
    obtain ⟨W, hW, Cf, hCf⟩ := hf c hc
    obtain ⟨R, hR, hsub, hmat⟩ := exists_closedBall_of_finite_holder_germs hc
      (inter_mem (hU.mem_nhds hc) (inter_mem hV hW)) (fun p : Fin n × Fin n => hAD p.1 p.2)
    let r := R / 4
    let s := R / 2
    have hr : 0 < r := by dsimp [r]; positivity
    have hrs : r < s := by dsimp [r, s]; linarith
    have hs : s < R := by dsimp [s]; linarith
    have hRU : closedBall c R ⊆ U := fun _ hx => (hsub hx).1
    let χ := ballCutoff c r s
    have hχ : ContDiff ℝ ∞ χ := ballCutoff_contDiff ..
    have hS : tsupport χ ⊆ closedBall c s := ballCutoff_tsupport_subset_closedBall hr.le hrs
    have hSU := hS.trans ((closedBall_subset_closedBall hs.le).trans hRU)
    let ext (v : E → ℝ) := fun y => χ y * v y
    have hext (v : E → ℝ) : EqOn (ext v) v (ball c r) := fun y hy => by
      dsimp only [ext, χ]
      rw [ballCutoff_eq_one_of_mem_closedBall hr.le hrs (ball_subset_closedBall hy), one_mul]
    have hextS (v : E → ℝ) : HasCompactSupport (ext v) :=
      (isCompact_closedBall c s).of_isClosed_subset (isClosed_tsupport _)
        (tsupport_mul_subset_left.trans hS)
    have hextD {v : E → ℝ} (hv : ContDiffOn ℝ 1 v U) : ContDiff ℝ 1 (ext v) :=
      cutoff_contDiff_of_local hU (hχ.of_le (by simp)) hSU hv
    have hA' i j := hextD (hA i j)
    choose M hM using fun i j => (hextS (A i j)).exists_bound_of_continuous (hA' i j).continuous
    let a (i j : Fin n) : BC := BoundedContinuousFunction.ofNormedAddCommGroup (ext (A i j))
      (hA' i j).continuous (M i j) (hM i j)
    have haeq i j : EqOn (a i j) (A i j) (ball c r) := hext _
    have hpos' : Matrix.PosDef (fun i j => a i j c) := by
      simpa only [fun i j => haeq i j (mem_ball_self hr)] using hpos c hc
    have hL i j := ContDiff.lipschitzWith_of_hasCompactSupport (hextS (A i j)) (hA' i j) one_ne_zero
    have hAD' i j : ∃ K, HolderWith K α (fderiv ℝ (a i j)) := by
      obtain ⟨K, hk⟩ := hmat (i, j)
      exact cutoff_exists_holderWith_fderiv hU hχ hS hs hRU (hA i j) hα'.le hk
    obtain ⟨K, hK⟩ := cutoff_exists_holderWith_fderiv hU hχ hS hs hRU hu hα'.le
      (hCu.mono fun _ hy => (hsub hy).2.1)
    have hfc := hf.continuousOn hα
    have hefc := (cutoff_contDiff_of_local hU (hχ.of_le (by simp) : ContDiff ℝ 0 χ) hSU
      (contDiffOn_zero.mpr hfc)).continuous
    obtain ⟨L, hF⟩ := cutoff_exists_holderWith_of_local hχ hS hs (hfc.mono hRU) hα'.le
      (hCf.mono fun _ hy => (hsub (ball_subset_closedBall hy)).2.2)
    obtain ⟨B, hB⟩ := (hextS f).exists_bound_of_continuous hefc
    have hUE := eqOn_fderiv_of_open isOpen_ball (hext u)
    have hweak : HasFrameDivergence b (ball c r)
        (fun i x => ∑ j, a i j x * fderiv ℝ (ext u) x (b j)) (ext f) := by
      apply hw.congr_mono ((ball_subset_closedBall.trans (closedBall_subset_closedBall
        (hrs.trans hs).le)).trans hRU) _ (hext f)
      intro i y hy
      simp only [hUE hy, fun j => haeq i j hy]
    obtain ⟨ρ, hρ, hρr, hreg, C, hHC⟩ := exists_contDiffOn_two_of_weak_divergence c hr a hpos'
      (fun i j => (hA' i j).differentiable one_ne_zero) hL hα hα' hAD' (hextD hu) (hextS u) hK
      hefc hF (fun x => (hB x).trans (Real.le_coe_toNNReal B)) hweak
    have hUE₂ := eqOn_fderiv_of_open isOpen_ball hUE
    have hρsub := ball_subset_ball (x := c) hρr.le
    refine ⟨ρ, hρ, hreg.congr (fun x hx => (hext u (hρsub hx)).symm), C, fun x hx y hy => ?_⟩
    rw [← hUE₂ (hρsub hx), ← hUE₂ (hρsub hy)]
    exact hHC x hx y hy
  constructor
  · intro x hx
    obtain ⟨ρ, hρ, hreg, _⟩ := hloc x hx
    exact (hreg.contDiffAt (ball_mem_nhds x hρ)).contDiffWithinAt
  · intro x hx
    obtain ⟨ρ, hρ, _, C, hC⟩ := hloc x hx
    exact ⟨ball x ρ, ball_mem_nhds x hρ, C, hC⟩

end DifferentialGeometry.HarmonicRadius
