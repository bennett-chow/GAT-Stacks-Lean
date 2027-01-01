/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.EllipticBootstrap.WeakDifferentiation

/-! # The weak equation of each first derivative of a classical second-order solution -/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff NNReal
namespace DifferentialGeometry.HarmonicRadius

variable {n : ℕ} {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ (Fin n)
variable {U : Set (EuclideanSpace ℝ (Fin n))} {b : ι → EuclideanSpace ℝ (Fin n)}

theorem HasFrameDivergence.sub {Y Z : ι → E → ℝ} {f g : E → ℝ} (hU : IsOpen U)
    (h : HasFrameDivergence b U Y f) (k : HasFrameDivergence b U Z g)
    (hY : ∀ i, ContinuousOn (Y i) U) (hZ : ∀ i, ContinuousOn (Z i) U)
    (hf : ContinuousOn f U) (hg : ContinuousOn g U) :
    HasFrameDivergence b U (fun i x => Y i x - Z i x) (fun x => f x - g x) := by
  apply (hasFrameDivergence_iff_integrals (b := b) (Y := fun i x => Y i x - Z i x)
    (f := fun x => f x - g x) hU (fun i => (hY i).sub (hZ i)) (hf.sub hg)).mpr
  intro ψ hψ hc hs
  have h1 := (hasFrameDivergence_iff_integrals hU hY hf).mp h ψ hψ hc hs
  have h2 := (hasFrameDivergence_iff_integrals hU hZ hg).mp k ψ hψ hc hs
  have hi (i : ι) {v : E → ℝ} (hv : ContinuousOn v U) :
      Integrable (fun x => jetDir (b i) ψ x * v x) :=
    integrable_test_mul_of_local hU hv (contDiff_jetDir hψ _).continuous (hc.fderiv_apply ℝ _)
      ((tsupport_jetDir_subset _ _).trans hs)
  simp only [mul_sub, integral_sub (integrable_test_mul_of_local hU hf hψ.continuous hc hs)
    (integrable_test_mul_of_local hU hg hψ.continuous hc hs),
    fun i => integral_sub (hi i (hY i)) (hi i (hZ i)), Finset.sum_sub_distrib]
  linarith

def frameFlux (b : ι → E) (A : ι → ι → E → ℝ) (u : E → ℝ) (i : ι) (x : E) : ℝ :=
  ∑ j, A i j x * jetDir (b j) u x

def coefficientDerivativeFlux (b : ι → E) (A : ι → ι → E → ℝ) (u : E → ℝ) (v : E)
    (i : ι) (x : E) : ℝ :=
  ∑ j, jetDir v (A i j) x * jetDir (b j) u x

theorem contDiffOn_jetDir_of_two (hU : IsOpen U) {u : E → ℝ} (hu : ContDiffOn ℝ 2 u U) (v : E) :
    ContDiffOn ℝ 1 (jetDir v u) U := (hu.fderiv_of_isOpen (m := 1) hU (by norm_num)).clm_apply
      contDiffOn_const

theorem derivative_frameFlux (hU : IsOpen U) {A : ι → ι → E → ℝ} {u : E → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 2 (A i j) U) (hu : ContDiffOn ℝ 2 u U) (v : E) (i : ι) {x : E}
    (hx : x ∈ U) : jetDir v (frameFlux b A u i) x =
      coefficientDerivativeFlux b A u v i x + frameFlux b A (jetDir v u) i x := by
  have hDa j := ((hA i j).contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  have hDu j := ((contDiffOn_jetDir_of_two hU hu (b j)).contDiffAt
    (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have sumD := fderiv_fun_sum (A := fun j y => A i j y * jetDir (b j) u y) (u := Finset.univ)
    (fun j _ => (hDa j).mul (hDu j))
  unfold frameFlux coefficientDerivativeFlux
  change (fderiv ℝ (fun y => ∑ j, A i j y * jetDir (b j) u y) x) v = _
  rw [sumD, sum_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [fderiv_fun_mul (hDa j) (hDu j)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  have hh := jetDir_comm (hu.contDiffAt (hU.mem_nhds hx)) v (b j)
  change A i j x * jetDir v (jetDir (b j) u) x + jetDir (b j) u x * jetDir v (A i j) x = _
  rw [hh]
  ring

theorem HasFrameDivergence.derivative_solution {A : ι → ι → E → ℝ} {u f : E → ℝ}
    (hU : IsOpen U) (h : HasFrameDivergence b U (frameFlux b A u) f)
    (hA : ∀ i j, ContDiffOn ℝ 2 (A i j) U) (hu : ContDiffOn ℝ 2 u U)
    (hf : ContDiffOn ℝ 1 f U) (v : E) :
    HasFrameDivergence b U (frameFlux b A (jetDir v u)) (fun x => jetDir v f x -
      ∑ i, jetDir (b i) (coefficientDerivativeFlux b A u v i) x) := by
  let B := coefficientDerivativeFlux b A u v
  have hB i : ContDiffOn ℝ 1 (B i) U := ContDiffOn.sum fun j _ =>
    (contDiffOn_jetDir_of_two hU (hA i j) v).mul (contDiffOn_jetDir_of_two hU hu (b j))
  have hY i : ContDiffOn ℝ 1 (frameFlux b A u i) U := ContDiffOn.sum fun j _ =>
    ((hA i j).of_le (by norm_num)).mul (contDiffOn_jetDir_of_two hU hu (b j))
  have hcont {w : E → ℝ} (hw : ContDiffOn ℝ 1 w U) (v : E) : ContinuousOn (jetDir v w) U :=
    ((hw.fderiv_of_isOpen (m := 0) hU (by simp)).continuousOn).clm_apply continuousOn_const
  have hh := (h.partial hU hY hf v).sub hU (hasFrameDivergence_classical (b := b) hU hB)
    (fun i => hcont (hY i) v) (fun i => (hB i).continuousOn) (hcont hf v)
    (continuousOn_finsetSum _ fun i _ => hcont (hB i) (b i))
  refine hh.congr_mono Subset.rfl (fun i x hx => ?_) (fun _ _ => rfl)
  change frameFlux b A (jetDir v u) i x = jetDir v (frameFlux b A u i) x - B i x
  rw [derivative_frameFlux (b := b) hU hA hu v i hx]
  dsimp only [B]
  abel

end DifferentialGeometry.HarmonicRadius
