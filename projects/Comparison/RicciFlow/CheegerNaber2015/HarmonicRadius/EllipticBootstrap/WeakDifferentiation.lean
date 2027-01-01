/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.EllipticBootstrap.HolderJets
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Differentiation of a local weak divergence equation -/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff NNReal
namespace DifferentialGeometry.HarmonicRadius

variable {n : ℕ} {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ (Fin n)
variable {U : Set (EuclideanSpace ℝ (Fin n))} {b : ι → EuclideanSpace ℝ (Fin n)}

theorem tsupport_jetDir_subset (v : E) (u : E → ℝ) : tsupport (jetDir v u) ⊆ tsupport u :=
  tsupport_fderiv_apply_subset ℝ v

theorem contDiff_jetDir {u : E → ℝ} (h : ContDiff ℝ ∞ u) (v : E) : ContDiff ℝ ∞ (jetDir v u) :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem jetDir_jetDir_eq_hessian {u : E → ℝ} {x v w : E} (hu : ContDiffAt ℝ 2 u x) :
    jetDir v (jetDir w u) x = fderiv ℝ (fderiv ℝ u) x v w := by
  let l := ContinuousLinearMap.apply ℝ ℝ w
  have hd := l.hasFDerivAt.comp x ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt
    one_ne_zero).hasFDerivAt
  exact congrArg (fun a : E →L[ℝ] ℝ => a v) hd.fderiv

theorem jetDir_comm {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x) (v w : E) :
    jetDir v (jetDir w u) x = jetDir w (jetDir v u) x := by
  rw [jetDir_jetDir_eq_hessian hu, jetDir_jetDir_eq_hessian hu]
  exact (hu.isSymmSndFDerivAt (by norm_num)) v w

theorem integrable_test_mul_of_local {u ψ : E → ℝ} (hU : IsOpen U) (hu : ContinuousOn u U)
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ U) :
    Integrable (fun x => ψ x * u x) :=
  (cutoff_contDiff_of_local hU (contDiff_zero.mpr hψ) hs (contDiffOn_zero.mpr hu)).continuous
    |>.integrable_of_hasCompactSupport hc.mul_right

theorem integral_jetDir_test_mul {u ψ : E → ℝ} (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ U) (v : E) :
    (∫ x, jetDir v ψ x * u x) = -∫ x, ψ x * jetDir v u x := by
  have hv : ContinuousOn (jetDir v u) U :=
    ((hu.fderiv_of_isOpen (m := 0) hU (by simp)).continuousOn).clm_apply continuousOn_const
  have hc' := hc.fderiv_apply ℝ v
  have hDψ := contDiff_jetDir hψ v
  have h1 := integrable_test_mul_of_local hU hv hψ.continuous hc hs
  have h2 := integrable_test_mul_of_local hU hu.continuousOn hDψ.continuous hc'
    ((tsupport_jetDir_subset v ψ).trans hs)
  have h3 := integrable_test_mul_of_local hU hu.continuousOn hψ.continuous hc hs
  have hi := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure E))
    (f := u) (g := ψ) (v := v) (by simpa only [jetDir, mul_comm] using h1)
    (by simpa only [jetDir, mul_comm] using h2) (by simpa only [mul_comm] using h3)
    (fun x hx => (hu.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hs hx)))
    (fun x _ => hψ.differentiable (by simp) x)
  simpa only [jetDir, mul_comm] using hi

theorem hasFrameDivergence_iff_integrals {Y : ι → E → ℝ} {f : E → ℝ} (hU : IsOpen U)
    (hY : ∀ i, ContinuousOn (Y i) U) (hf : ContinuousOn f U) :
    HasFrameDivergence b U Y f ↔ ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ U → (∫ x, ψ x * f x) + ∑ i, ∫ x, jetDir (b i) ψ x * Y i x = 0 := by
  unfold HasFrameDivergence
  apply forall_congr' fun ψ => forall_congr' fun hψ => forall_congr' fun hc =>
    forall_congr' fun hs => ?_
  have hi i : Integrable (fun x => jetDir (b i) ψ x * Y i x) :=
    integrable_test_mul_of_local hU (hY i) (contDiff_jetDir hψ _).continuous (hc.fderiv_apply ℝ _)
      ((tsupport_jetDir_subset _ _).trans hs)
  rw [← integral_finsetSum _ fun i _ => hi i, ← integral_add
    (integrable_test_mul_of_local hU hf hψ.continuous hc hs)
    (integrable_finsetSum _ fun i _ => hi i)]
  rfl

theorem HasFrameDivergence.partial {Y : ι → E → ℝ} {f : E → ℝ} (hU : IsOpen U)
    (h : HasFrameDivergence b U Y f) (hY : ∀ i, ContDiffOn ℝ 1 (Y i) U)
    (hf : ContDiffOn ℝ 1 f U) (v : E) :
    HasFrameDivergence b U (fun i => jetDir v (Y i)) (jetDir v f) := by
  have hcont {g : E → ℝ} (hg : ContDiffOn ℝ 1 g U) : ContinuousOn (jetDir v g) U :=
    ((hg.fderiv_of_isOpen (m := 0) hU (by simp)).continuousOn).clm_apply continuousOn_const
  rw [hasFrameDivergence_iff_integrals hU (fun i => hcont (hY i)) (hcont hf)]
  intro ψ hψ hc hs
  have hdiv := (hasFrameDivergence_iff_integrals hU (fun i => (hY i).continuousOn)
    hf.continuousOn).mp h
  have hh := hdiv _ (contDiff_jetDir hψ v) (hc.fderiv_apply ℝ v)
    ((tsupport_jetDir_subset v ψ).trans hs)
  have hinner i : (∫ x, jetDir (b i) (jetDir v ψ) x * Y i x) =
      -∫ x, jetDir (b i) ψ x * jetDir v (Y i) x := by
    have he : jetDir (b i) (jetDir v ψ) = jetDir v (jetDir (b i) ψ) :=
      funext fun x => jetDir_comm ((hψ.of_le (by simp)).contDiffAt) (b i) v
    rw [he]
    exact integral_jetDir_test_mul hU (hY i) (contDiff_jetDir hψ _) (hc.fderiv_apply ℝ _)
      ((tsupport_jetDir_subset _ _).trans hs) v
  simp only [integral_jetDir_test_mul hU hf hψ hc hs v, hinner, Finset.sum_neg_distrib] at hh
  linarith

theorem hasFrameDivergence_classical {Y : ι → E → ℝ} (hU : IsOpen U)
    (hY : ∀ i, ContDiffOn ℝ 1 (Y i) U) :
    HasFrameDivergence b U Y (fun x => ∑ i, jetDir (b i) (Y i) x) := by
  have hcont i : ContinuousOn (jetDir (b i) (Y i)) U :=
    (((hY i).fderiv_of_isOpen (m := 0) hU (by simp)).continuousOn).clm_apply continuousOn_const
  rw [hasFrameDivergence_iff_integrals hU (fun i => (hY i).continuousOn)
    (continuousOn_finsetSum _ fun i _ => hcont i)]
  intro ψ hψ hc hs
  simp only [Finset.mul_sum, integral_finsetSum _ (fun i _ => integrable_test_mul_of_local hU
    (hcont i) hψ.continuous hc hs), fun i => integral_jetDir_test_mul hU (hY i) hψ hc hs (b i),
    Finset.sum_neg_distrib, add_neg_cancel]

end DifferentialGeometry.HarmonicRadius
