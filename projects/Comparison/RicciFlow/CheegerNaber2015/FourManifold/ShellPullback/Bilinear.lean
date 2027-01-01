/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ShellPullback.MovingGerms

/-! Differentiated bilinear pullback in varying Euclidean parameters. -/
noncomputable section
open Set Metric Filter Function
open scoped ContDiff Topology
namespace DifferentialGeometry.HarmonicRadius
variable {V E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "Forms" => E →L[ℝ] E →L[ℝ] ℝ
local notation "Param" => V →L[ℝ] E

set_option backward.isDefEq.respectTransparency false in
/-- The coefficient and its ordinary first derivative converge after a varying change of
parameter whenever its first two jets converge at the points under consideration. -/
private theorem tendsto_smooth_jet_evaluation
    {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (P : X × Param → Z) (hP : ContDiff ℝ ∞ P) {A : ℕ → E → X} {B : E → X}
    {f : ℕ → V → E} {b : V → E} {x : ℕ → V} {z : V}
    (hf : ∀ᶠ i in atTop, ContDiffAt ℝ ∞ (f i) (x i)) (hb : ContDiffAt ℝ ∞ b z)
    (hs : ∀ᶠ i in atTop, DifferentiableAt ℝ (A i) (f i (x i))) (hB : DifferentiableAt ℝ B (b z))
    (hA : Tendsto (fun i => A i (f i (x i))) atTop (𝓝 (B (b z))))
    (hDA : Tendsto (fun i => fderiv ℝ (A i) (f i (x i))) atTop (𝓝 (fderiv ℝ B (b z))))
    (hD : Tendsto (fun i => fderiv ℝ (f i) (x i)) atTop (𝓝 (fderiv ℝ b z)))
    (hDD : Tendsto (fun i => fderiv ℝ (fderiv ℝ (f i)) (x i)) atTop (𝓝 (fderiv ℝ (fderiv ℝ b) z))) :
    let pb (Q : E → X) (w : V → E) (y : V) :=
      P (Q (w y), fderiv ℝ w y)
    Tendsto (fun i => pb (A i) (f i) (x i)) atTop (𝓝 (pb B b z)) ∧
    Tendsto (fun i => fderiv ℝ (pb (A i) (f i)) (x i)) atTop (𝓝 (fderiv ℝ (pb B b) z)) := by
  intro pb
  let J (Q : E → X) (w : V → E) (y : V) := (Q (w y),fderiv ℝ w y)
  have hv : Tendsto (fun i => J (A i) (f i) (x i)) atTop (𝓝 (J B b z)) := hA.prodMk_nhds hD
  change Tendsto (fun i => P (J (A i) (f i) (x i))) atTop (𝓝 (P (J B b z))) ∧ _
  refine ⟨(hP.continuous.tendsto (J B b z)).comp hv,?_⟩
  have hb' := hb.differentiableAt (by simp)
  have hbD := (hb.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hJ : DifferentiableAt ℝ (J B b) z := (hB.comp z hb').prodMk hbD
  have hJ' : ∀ᶠ i in atTop, DifferentiableAt ℝ (J (A i) (f i)) (x i) := by
    filter_upwards [hf,hs] with i hi ha
    exact (ha.comp _ (hi.differentiableAt (by simp))).prodMk
      ((hi.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero)
  have hL := tendsto_fderiv_comp_at_moving_points (f := f) (g := A) (x := x) (hf.mono fun i hi =>
    hi.differentiableAt (by simp)) hs hD hDA
  have hE : fderiv ℝ (J B b) z =
      ((fderiv ℝ B (b z)).comp (fderiv ℝ b z)).prod (fderiv ℝ (fderiv ℝ b) z) := by
    rw [show fderiv ℝ (J B b) z = (fderiv ℝ (B ∘ b) z).prod (fderiv ℝ (fderiv ℝ b) z)
      from (hB.comp z hb').fderiv_prodMk hbD,fderiv_comp z hB hb']
  have hder : Tendsto (fun i => fderiv ℝ (J (A i) (f i)) (x i)) atTop (𝓝 (fderiv ℝ (J B b) z)) := by
    rw [hE]
    let T := ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := V) (F := X) (G := Param) ℝ
    apply (T.continuousAt.tendsto.comp (hL.prodMk_nhds hDD)).congr'
    filter_upwards [hf,hs] with i hi ha
    change (fderiv ℝ (A i ∘ f i) (x i)).prod _ = fderiv ℝ (J (A i) (f i)) (x i)
    exact ((ha.comp _ (hi.differentiableAt (by simp))).fderiv_prodMk
      ((hi.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero)).symm
  have hPV := hP.fderiv_right (m := 1) (by simp)
  have hJ₀ : fderiv ℝ (pb B b) z = (fderiv ℝ P (J B b z)).comp (fderiv ℝ (J B b) z) :=
    fderiv_comp z (hP.contDiffAt.differentiableAt (by simp)) hJ
  rw [hJ₀]
  change Tendsto (fun i => fderiv ℝ (P ∘ J (A i) (f i)) (x i)) atTop _
  exact tendsto_fderiv_comp_at_moving_points (f := fun i => J (A i) (f i)) (g := fun _ => P) hJ'
    (.of_forall fun _ => hP.contDiffAt.differentiableAt (by simp))
    hder ((hPV.continuous.tendsto (J B b z)).comp hv)

set_option backward.isDefEq.respectTransparency false in
/-- The coefficient and its ordinary first derivative converge after a varying change of
parameter whenever its first two jets converge at the points under consideration. -/
theorem tendsto_bilinear_pullback_jet {A : ℕ → E → Forms} {B : E → Forms}
    {f : ℕ → V → E} {b : V → E} {x : ℕ → V} {z : V}
    (hf : ∀ᶠ i in atTop, ContDiffAt ℝ ∞ (f i) (x i)) (hb : ContDiffAt ℝ ∞ b z)
    (hs : ∀ᶠ i in atTop, DifferentiableAt ℝ (A i) (f i (x i))) (hB : DifferentiableAt ℝ B (b z))
    (hA : Tendsto (fun i => A i (f i (x i))) atTop (𝓝 (B (b z))))
    (hDA : Tendsto (fun i => fderiv ℝ (A i) (f i (x i))) atTop (𝓝 (fderiv ℝ B (b z))))
    (hD : Tendsto (fun i => fderiv ℝ (f i) (x i)) atTop (𝓝 (fderiv ℝ b z)))
    (hDD : Tendsto (fun i => fderiv ℝ (fderiv ℝ (f i)) (x i)) atTop (𝓝 (fderiv ℝ (fderiv ℝ b) z))) :
    let pb (Q : E → Forms) (w : V → E) (y : V) :=
      (Q (w y)).bilinearComp (fderiv ℝ w y) (fderiv ℝ w y)
    Tendsto (fun i => pb (A i) (f i) (x i)) atTop (𝓝 (pb B b z)) ∧
    Tendsto (fun i => fderiv ℝ (pb (A i) (f i)) (x i)) atTop (𝓝 (fderiv ℝ (pb B b) z)) := by
  let P (u : Forms × Param) := u.1.bilinearComp u.2 u.2
  have hP : ContDiff ℝ ∞ P := by
    let T := ContinuousLinearMap.flipₗᵢ ℝ V E ℝ
    let T' := ContinuousLinearMap.flipₗᵢ ℝ V V ℝ
    exact T'.toContinuousLinearEquiv.contDiff.comp
      ((T.toContinuousLinearEquiv.contDiff.comp (contDiff_fst.clm_comp contDiff_snd)).clm_comp
        contDiff_snd)
  exact tendsto_smooth_jet_evaluation P hP hf hb hs hB hA hDA hD hDD

end DifferentialGeometry.HarmonicRadius
