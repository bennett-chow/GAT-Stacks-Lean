/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ShellJets.Composition

/-! Moving first derivatives and inverse parameter germs under a comparison tending to identity. -/
noncomputable section
open Set Metric Filter Function
open scoped Topology ContDiff
namespace DifferentialGeometry.HarmonicRadius
variable {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Evaluate the chain rule at a varying sequence of parameters on which both factors are
eventually differentiable. This form only needs convergence of their evaluated derivatives. -/
theorem tendsto_fderiv_comp_at_moving_points {f : ℕ → E → V} {g : ℕ → V → W} {x : ℕ → E}
    {A : E →L[ℝ] V} {B : V →L[ℝ] W} (hf : ∀ᶠ i in atTop, DifferentiableAt ℝ (f i) (x i))
    (hg : ∀ᶠ i in atTop, DifferentiableAt ℝ (g i) (f i (x i)))
    (hA : Tendsto (fun i => fderiv ℝ (f i) (x i)) atTop (𝓝 A))
    (hB : Tendsto (fun i => fderiv ℝ (g i) (f i (x i))) atTop (𝓝 B)) :
    Tendsto (fun i => fderiv ℝ (g i ∘ f i) (x i)) atTop (𝓝 (B.comp A)) := by
  apply (((ContinuousLinearMap.compL ℝ E V W).continuous₂.tendsto _).comp
    (hB.prodMk_nhds hA)).congr'
  filter_upwards [hf,hg] with i hi hj using (fderiv_comp _ hj hi).symm

private theorem inverse_fderiv_germ [CompleteSpace E] {T : E → E} {f b : V → E} {x : V}
    (hT : ContDiffAt ℝ ∞ T (f x)) (hf : ContDiffAt ℝ ∞ f x) (he : T ∘ f =ᶠ[𝓝 x] b)
    (hI : (fderiv ℝ T (f x)).IsInvertible) :
    fderiv ℝ f =ᶠ[𝓝 x] fun y => (fderiv ℝ T (f y)).inverse.comp (fderiv ℝ b y) := by
  have hTf := (hT.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)
  have hff := (hf.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)
  have hcont := ((hT.fderiv_right (m := 1) (by simp)).continuousAt.comp hf.continuousAt)
  filter_upwards [hff,hf.continuousAt.tendsto.eventually hTf,he.eventuallyEq_nhds,
    hcont.tendsto.eventually hI.eventually_nhds] with y hfy hTy hey hIy
  have hh := (fderiv_comp y (hTy.differentiableAt one_ne_zero)
    (hfy.differentiableAt one_ne_zero)).symm.trans hey.fderiv_eq
  change (fderiv ℝ T (f y)).IsInvertible at hIy
  rw [← hh,← ContinuousLinearMap.comp_assoc,hIy.inverse_comp_self]
  rfl

/-- The coordinate inverse of a map tending to the identity through two derivatives has the
two jets of the prescribed right side of its local composition identity. -/
theorem tendsto_two_jets_of_inverse_germs [CompleteSpace E]
    {T : ℕ → E → E} {f : ℕ → V → E} {b : V → E} {x : ℕ → V} {z : V}
    (hx : Tendsto x atTop (𝓝 z)) (hb : ContDiffAt ℝ ∞ b z)
    (hT : ∀ᶠ i in atTop, ContDiffAt ℝ ∞ (T i) (f i (x i)))
    (hf : ∀ᶠ i in atTop, ContDiffAt ℝ ∞ (f i) (x i))
    (he : ∀ᶠ i in atTop, T i ∘ f i =ᶠ[𝓝 (x i)] b)
    (hD : Tendsto (fun i => fderiv ℝ (T i) (f i (x i))) atTop (𝓝 (ContinuousLinearMap.id ℝ E)))
    (hDD : Tendsto (fun i => fderiv ℝ (fderiv ℝ (T i)) (f i (x i))) atTop (𝓝 0)) :
    Tendsto (fun i => fderiv ℝ (f i) (x i)) atTop (𝓝 (fderiv ℝ b z)) ∧
    Tendsto (fun i => fderiv ℝ (fderiv ℝ (f i)) (x i)) atTop (𝓝 (fderiv ℝ (fderiv ℝ b) z)) := by
  let I := ContinuousLinearMap.id ℝ E
  have hI : I.IsInvertible := ⟨.refl ℝ E,rfl⟩
  have hInv : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse I := hI.contDiffAt_map_inverse
  let P (d : (E →L[ℝ] E) × (V →L[ℝ] E)) := d.1.inverse.comp d.2
  let J i (y : V) := (fderiv ℝ (T i) (f i y),fderiv ℝ b y)
  let J₀ (y : V) := (I,fderiv ℝ b y)
  have hP : ContDiffAt ℝ ∞ P (J₀ z) := by
    have hi : ContDiffAt ℝ ∞ (fun d : (E →L[ℝ] E) × (V →L[ℝ] E) => d.1.inverse) (J₀ z) :=
      hInv.comp (J₀ z) contDiffAt_fst
    exact hi.clm_comp contDiffAt_snd
  have hbase : P ∘ J₀ = fderiv ℝ b := by
    funext y
    change I.inverse.comp (fderiv ℝ b y) = _
    rw [show I.inverse = I from ContinuousLinearMap.inverse_equiv (ContinuousLinearEquiv.refl ℝ E)]
    rfl
  have hNear : ∀ᶠ i in atTop, fderiv ℝ (f i) =ᶠ[𝓝 (x i)] P ∘ J i := by
    filter_upwards [hT,hf,he,hD.eventually hI.eventually_nhds] with i ht hi heq hI'
    exact inverse_fderiv_germ ht hi heq hI'
  have hJ := hD.prodMk_nhds (((hb.fderiv_right (m := ∞) (by simp)).continuousAt.tendsto).comp hx)
  have hd : Tendsto (fun i => fderiv ℝ (f i) (x i)) atTop (𝓝 (fderiv ℝ b z)) := by
    rw [← show P (J₀ z) = fderiv ℝ b z from congrFun hbase z]
    exact (hP.continuousAt.tendsto.comp hJ).congr'
      (hNear.mono fun i hi => hi.eq_of_nhds.symm)
  refine ⟨hd,?_⟩
  have hfirst := tendsto_fderiv_comp_at_moving_points
    (hf.mono fun i hi => hi.differentiableAt (by simp))
    (hT.mono fun i ht => (ht.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero) hd hDD
  have hbD := hb.fderiv_right (m := ∞) (by simp)
  have hbD' := ((hbD.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp))
  have hbDD := ((hbD.fderiv_right (m := 1) (by simp)).continuousAt.tendsto).comp hx
  let Y := ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := V) (F := E →L[ℝ] E) (G := V →L[ℝ] E) ℝ
  have hds : DifferentiableAt ℝ J₀ z := differentiableAt_const _ |>.prodMk
    (hbD.differentiableAt (by simp))
  have hJder : Tendsto (fun i => fderiv ℝ (J i) (x i)) atTop (𝓝 (fderiv ℝ J₀ z)) := by
    have hz : fderiv ℝ J₀ z = (0 : V →L[ℝ] (E →L[ℝ] E)).prod (fderiv ℝ (fderiv ℝ b) z) := by
      rw [show fderiv ℝ J₀ z = (fderiv ℝ (fun _ : V => I) z).prod (fderiv ℝ (fderiv ℝ b) z)
        from (differentiableAt_const _).fderiv_prodMk (hbD.differentiableAt (by simp)),
        fderiv_const_apply]
    rw [hz]
    have hh := Y.continuousAt.tendsto.comp (hfirst.prodMk_nhds hbDD)
    change Tendsto (fun i => (fderiv ℝ (fderiv ℝ (T i) ∘ f i) (x i)).prod
      (fderiv ℝ (fderiv ℝ b) (x i))) atTop
        (𝓝 (((0 : E →L[ℝ] (E →L[ℝ] E)).comp (fderiv ℝ b z)).prod
          (fderiv ℝ (fderiv ℝ b) z))) at hh
    have hh' : Tendsto (fun i => (fderiv ℝ (fderiv ℝ (T i) ∘ f i) (x i)).prod
        (fderiv ℝ (fderiv ℝ b) (x i))) atTop (𝓝 ((0 : V →L[ℝ] (E →L[ℝ] E)).prod
          (fderiv ℝ (fderiv ℝ b) z))) := by simpa using hh
    apply hh'.congr'
    filter_upwards [hT,hf,hx.eventually hbD'] with i ht hi hb'
    exact (((ht.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).comp _
      (hi.differentiableAt (by simp)) |>.fderiv_prodMk (hb'.differentiableAt one_ne_zero)).symm
  have hP' := (hP.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)
  have hdJ : ∀ᶠ i in atTop, DifferentiableAt ℝ (J i) (x i) := by
    filter_upwards [hT,hf,hx.eventually hbD'] with i ht hi hb'
    exact (((ht.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).comp _
      (hi.differentiableAt (by simp))).prodMk (hb'.differentiableAt one_ne_zero)
  have houter := tendsto_fderiv_comp_at_moving_points hdJ
    ((hJ.eventually hP').mono fun i hi => hi.differentiableAt one_ne_zero) hJder
    (((hP.fderiv_right (m := 1) (by simp)).continuousAt.tendsto).comp hJ)
  have hl := fderiv_comp z (hP.differentiableAt (by simp)) hds
  rw [hbase] at hl
  rw [hl]
  exact houter.congr' (hNear.mono fun i hi => hi.fderiv_eq.symm)

end DifferentialGeometry.HarmonicRadius
