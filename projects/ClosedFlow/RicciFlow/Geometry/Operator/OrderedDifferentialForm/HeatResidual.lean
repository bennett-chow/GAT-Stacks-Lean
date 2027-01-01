/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Geometry.Operator.Differential.TimeDerivative
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.TimeDerivative
import DifferentialGeometry.Geometry.Connection.Laplacian.CovariantTensor
import DifferentialGeometry.Tensor.Alternating.Wedge
import RicciFlow.Geometry.Operator.Differential.RoughLaplacian
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.RoughLaplacian
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.RicciDerivation

/-! # Heat residual of the original ordered differential prefix

This is the symbolic corrected-time identity for an arbitrary smooth spatial metric
family. It asserts no metric-time compatibility of norms.
References: Bamler, arXiv2009.03243v2, §17.2, `eq_omega_l_def` and its following
heat computation; Chow–Chow, GSM245, `chow-lecture11.tex`,
`eq: Laplace d commutator` and `Laplace Nabla Commutator`.
-/

set_option autoImplicit false
noncomputable section
open Set Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff BigOperators
universe uE uH uM

namespace DifferentialGeometry.PDE.RicciFlow

private theorem ordered_prefix_factor_add :
∀ {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M],
∀ (x : M) (l : ℕ) (α : Fin l → Tensor0SSpace 1 I x)
    (i : Fin l) (β γ : Tensor0SSpace 1 I x),
  let q0 : Tensor0SSpace 1 I x → (TangentSpace I x →L[ℝ] ℝ) :=
    cotangentToCLM (I := I)
  let omega0 : ∀ n : ℕ, (Fin n → Tensor0SSpace 1 I x) →
      (TangentSpace I x) [⋀^Fin n]→L[ℝ] ℝ :=
    Nat.rec
      (motive := fun n => (Fin n → Tensor0SSpace 1 I x) →
        (TangentSpace I x) [⋀^Fin n]→L[ℝ] ℝ)
      (fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ
        (TangentSpace I x) (Fin 0) 1)
      (fun n rec α => ContinuousAlternatingMap.covectorWedge
        (q0 (α 0)) (rec (fun i : Fin n => α i.succ)))
  omega0 l (Function.update α i (β + γ)) =
    omega0 l (Function.update α i β) + omega0 l (Function.update α i γ) := by
  intro E _ _ H _ I M _ _ _ x l α i β γ
  classical
  dsimp only
  let Q : Tensor0SSpace 1 I x →ₗ[ℝ] (TangentSpace I x →L[ℝ] ℝ) :=
    { toFun := cotangentToCLM (I := I)
      map_add' := by intro a b; ext v; rfl
      map_smul' := by intro c a; ext v; rfl }
  let form (n : ℕ) (a : Fin n → Tensor0SSpace 1 I x) :
      (TangentSpace I x) [⋀^Fin n]→L[ℝ] ℝ :=
    Nat.rec
      (motive := fun n => (Fin n → Tensor0SSpace 1 I x) →
        (TangentSpace I x) [⋀^Fin n]→L[ℝ] ℝ)
      (fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ
        (TangentSpace I x) (Fin 0) 1)
      (fun n rec a => ContinuousAlternatingMap.covectorWedge
        (Q (a 0)) (rec (fun j : Fin n => a j.succ))) n a
  have hadd : ∀ n : ℕ, ∀ (a : Fin n → Tensor0SSpace 1 I x) (j : Fin n)
      (b c : Tensor0SSpace 1 I x),
      form n (Function.update a j (b + c)) =
        form n (Function.update a j b) + form n (Function.update a j c) := by
    intro n
    induction n with
    | zero => intro a j; exact Fin.elim0 j
    | succ n ih =>
      intro a j b c
      let U := ContinuousAlternatingMap.uncurryFinCLM
        (𝕜 := ℝ) (E := TangentSpace I x) (F := ℝ) (n := n)
      let B := ContinuousLinearMap.smulRightL ℝ (TangentSpace I x)
        ((TangentSpace I x) [⋀^Fin n]→L[ℝ] ℝ)
      refine Fin.cases ?_ (fun j => ?_) j
      · change U (B (Q (Function.update a 0 (b + c) 0))
            (form n (Fin.tail (Function.update a 0 (b + c))))) =
          U (B (Q (Function.update a 0 b 0))
            (form n (Fin.tail (Function.update a 0 b)))) +
          U (B (Q (Function.update a 0 c 0))
            (form n (Fin.tail (Function.update a 0 c))))
        simp only [Function.update_self, Fin.tail_update_zero]
        let L := U.toLinearMap.comp ((B.flip (form n (Fin.tail a))).toLinearMap.comp Q)
        exact map_add L b c
      · change U (B (Q (Function.update a j.succ (b + c) 0))
            (form n (Fin.tail (Function.update a j.succ (b + c))))) =
          U (B (Q (Function.update a j.succ b 0))
            (form n (Fin.tail (Function.update a j.succ b)))) +
          U (B (Q (Function.update a j.succ c 0))
            (form n (Fin.tail (Function.update a j.succ c))))
        simp only [Function.update_of_ne (Fin.succ_ne_zero j).symm, Fin.tail_update_succ]
        rw [ih (Fin.tail a) j b c, map_add, map_add]
  exact hadd l α i β γ

private theorem heat_assembly_ricci_degree_one :
∀ {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [BoundarylessManifold I M],
∀ (g : SmoothRiemannianMetric I M) (x : M) (α : Tensor0SSpace 1 I x),
  ricciTimeCorrection g α =
    dualToCotangent (I := I)
      (((cotangentToCLM (I := I) α).comp (ricciSharp g x)).toLinearMap) := by
  intro E _ _ _ H _ I M _ _ _ _ _ g x α
  apply tensor0SSpace_ext 1 x
  intro v
  have hv : v = fun _ : Fin 1 => v 0 := by
    funext i
    exact congrArg v (Subsingleton.elim i 0)
  rw [ricciTimeCorrection_apply, Fin.sum_univ_one]
  have hu : Function.update v 0 (ricciSharp g x (v 0)) =
      fun _ : Fin 1 => ricciSharp g x (v 0) := by
    funext i
    fin_cases i
    exact Function.update_self _ _ _
  rw [hu, hv, dualToCotangent_apply]
  rfl

/-- Whole within derivative and exact negative ordered-pair heat residual on both closed faces. -/
theorem covariantTimeDerivWithin_ordered_prefix_sub_roughLap
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [I.Boundaryless]
    (g : ℝ → SmoothRiemannianMetric I M)
    {k l : ℕ} (y : Fin k → ℝ → M → ℝ) (hl : l ≤ k)
    (c d : ℝ) (hcd : c < d)
    (hy : ∀ i : Fin l, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (y (Fin.castLE hl i))) (Icc c d ×ˢ (univ : Set M)))
    (hheat : ∀ i : Fin l, ∀ s ∈ Icc c d, ∀ z : M,
      HasDerivWithinAt (fun r => y (Fin.castLE hl i) r z)
        (laplacian (LeviCivita (g s)) (g s) (y (Fin.castLE hl i) s) z)
        (Icc c d) s)
    (x : M) (t : ℝ) (ht : t ∈ Icc c d) :
    let J := Icc c d
    let ydot : Fin k → M → ℝ := fun i z =>
      derivWithin (fun r => y i r z) J t
    let df0 : ℝ → Fin l → Tensor0SSpace 1 I x := fun r i =>
      differential1FormFun (I := I) (y (Fin.castLE hl i) r) x
    let dfDot : Fin l → Tensor0SSpace 1 I x := fun i =>
      differential1FormFun (I := I) (ydot (Fin.castLE hl i)) x
    let q0 : Tensor0SSpace 1 I x → (TangentSpace I x →L[ℝ] ℝ) :=
      cotangentToCLM (I := I)
    let omega0 : ∀ n : ℕ, (Fin n → Tensor0SSpace 1 I x) →
        (TangentSpace I x) [⋀^Fin n]→L[ℝ] ℝ :=
      Nat.rec
        (motive := fun n => (Fin n → Tensor0SSpace 1 I x) →
          (TangentSpace I x) [⋀^Fin n]→L[ℝ] ℝ)
        (fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ
          (TangentSpace I x) (Fin 0) 1)
        (fun n rec α => ContinuousAlternatingMap.covectorWedge
          (q0 (α 0)) (rec (fun i : Fin n => α i.succ)))
    let Ω : ℝ → (TangentSpace I x) [⋀^Fin l]→L[ℝ] ℝ :=
      fun r => omega0 l (df0 r)
    let Ωdot : (TangentSpace I x) [⋀^Fin l]→L[ℝ] ℝ :=
      ∑ i : Fin l, omega0 l (Function.update (df0 t) i (dfDot i))
    let toTensor := (tensor0SSpaceFiberContinuousLinearEquiv (I := I) l x).symm
    let T : ℝ → Tensor0SSpace l I x := fun r =>
      toTensor (Ω r).toContinuousMultilinearMap
    let spatialDf0 : (z : M) → Fin l → Tensor0SSpace 1 I z := fun z i =>
      differential1FormFun (I := I) (y (Fin.castLE hl i) t) z
    let spatialQ0 : (z : M) → Tensor0SSpace 1 I z → (TangentSpace I z →L[ℝ] ℝ) :=
      fun z => cotangentToCLM (I := I) (x := z)
    let spatialOmega0 : (z : M) → ∀ n : ℕ, (Fin n → Tensor0SSpace 1 I z) →
        (TangentSpace I z) [⋀^Fin n]→L[ℝ] ℝ := fun z =>
      Nat.rec
        (motive := fun n => (Fin n → Tensor0SSpace 1 I z) →
          (TangentSpace I z) [⋀^Fin n]→L[ℝ] ℝ)
        (fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ
          (TangentSpace I z) (Fin 0) 1)
        (fun n rec α => ContinuousAlternatingMap.covectorWedge
          (spatialQ0 z (α 0)) (rec (fun i : Fin n => α i.succ)))
    let spatialToTensor := fun z : M =>
      (tensor0SSpaceFiberContinuousLinearEquiv (I := I) l z).symm
    let Tspace : (z : M) → Tensor0SSpace l I z := fun z =>
      spatialToTensor z (spatialOmega0 z l (spatialDf0 z)).toContinuousMultilinearMap
    let nablaDf : Fin l → TangentSpace I x → Tensor0SSpace 1 I x := fun i X =>
      ((LeviCivita (g t)).multilinear 1)
        (fun z => spatialDf0 z i) x X
    let pairSum : (TangentSpace I x) [⋀^Fin l]→L[ℝ] ℝ :=
      ∑ m : Fin (Module.finrank ℝ E),
        ∑ p ∈ (Finset.univ : Finset (Fin l × Fin l)).filter (fun p => p.1 < p.2),
          spatialOmega0 x l (Function.update
            (Function.update (spatialDf0 x) p.1
              (nablaDf p.1 (smoothOrthoFrame (g t) x m x))) p.2
              (nablaDf p.2 (smoothOrthoFrame (g t) x m x)))
    HasDerivWithinAt T (toTensor Ωdot.toContinuousMultilinearMap) J t ∧
    (@Sub.sub (Tensor0SSpace l I x) inferInstance
      (covariantTimeDerivWithin g T J t)
      (rawBundleConnLap (g t) ((LeviCivita (g t)).multilinear l) Tspace x)) =
        (-2 : ℝ) • toTensor pairSum.toContinuousMultilinearMap := by
  classical
  extract_lets (config := { descend := false }) J ydot df0 dfDot q0 omega0 Ω Ωdot
    toTensor T spatialDf0 spatialQ0 spatialOmega0 spatialToTensor Tspace nablaDf pairSum
  have hJ : UniqueDiffWithinAt ℝ J t := uniqueDiffOn_Icc hcd t ht
  have hslice (i : Fin l) : ContMDiff I 𝓘(ℝ) ∞ (y (Fin.castLE hl i) t) := by
    have hs : ContMDiffOn I 𝓘(ℝ) ∞ (y (Fin.castLE hl i) t) univ :=
      (hy i).comp (contMDiffOn_const.prodMk contMDiffOn_id)
        (fun _ _ => ⟨ht, mem_univ _⟩)
    exact contMDiffOn_univ.mp hs
  have hdy (i : Fin l) : HasDerivWithinAt
      (fun r => differential1FormFun (I := I) (y (Fin.castLE hl i) r) x)
      (dfDot i) J t :=
    hasDerivWithinAt_differential1FormFun_time_Icc c d hcd
      (y (Fin.castLE hl i)) ((hy i).of_le (by simp)) x
      (BoundarylessManifold.isInteriorPoint (x := x)) t ht
  have hwhole : HasDerivWithinAt T (toTensor Ωdot.toContinuousMultilinearMap) J t :=
    (covariantTimeDerivWithin_ordered_prefix_eval g y hl J t hJ x hdy).1
  refine ⟨hwhole, ?_⟩
  have hheatFun (i : Fin l) : ydot (Fin.castLE hl i) =
      laplacian (LeviCivita (g t)) (g t) (y (Fin.castLE hl i) t) := by
    funext z
    exact (hheat i t ht z).derivWithin hJ
  let R (i : Fin l) : Tensor0SSpace 1 I x :=
    dualToCotangent (I := I)
      (((q0 (df0 t i)).comp (ricciSharp (g t) x)).toLinearMap)
  have hfactor (i : Fin l) :
      rawBundleConnLap (g t) ((LeviCivita (g t)).multilinear 1)
        (fun z => spatialDf0 z i) x = dfDot i + R i := by
    have hbridge := rawBundleConnLap_multilinear_eq_roughLap0SField
      (g t) (duSec (I := I) (y (Fin.castLE hl i) t) (hslice i)) x
    have hraw : rawBundleConnLap (g t) ((LeviCivita (g t)).multilinear 1)
        (fun z => spatialDf0 z i) x =
        roughLap0SField (g t) (duSec (I := I) (y (Fin.castLE hl i) t) (hslice i)) x := by
      simpa only [duSec_apply] using hbridge
    rw [hraw, roughLap0SField_duSec (g t) _ (hslice i) x,
      heat_assembly_ricci_degree_one (g t) x]
    have hd : dfDot i = differential1FormFun (I := I)
        (laplacian (LeviCivita (g t)) (g t) (y (Fin.castLE hl i) t)) x := by
      change differential1FormFun (I := I) (ydot (Fin.castLE hl i)) x = _
      rw [hheatFun i]
    rw [hd]
  let ricciSum := ∑ i : Fin l, omega0 l (Function.update (df0 t) i (R i))
  have hdiag : (∑ i : Fin l, omega0 l (Function.update (df0 t) i
      (rawBundleConnLap (g t) ((LeviCivita (g t)).multilinear 1)
        (fun z => spatialDf0 z i) x))) = Ωdot + ricciSum := by
    simp_rw [hfactor]
    calc
      _ = ∑ i : Fin l, (omega0 l (Function.update (df0 t) i (dfDot i)) +
          omega0 l (Function.update (df0 t) i (R i))) := by
        apply Finset.sum_congr rfl
        intro i _
        exact ordered_prefix_factor_add x l (df0 t) i (dfDot i) (R i)
      _ = Ωdot + ricciSum := Finset.sum_add_distrib
  have hricci : ricciTimeCorrection (g t) (T t) =
      toTensor ricciSum.toContinuousMultilinearMap :=
    ricciTimeCorrection_ordered_prefix (g t) x l (df0 t)
  have hstatic : rawBundleConnLap (g t) ((LeviCivita (g t)).multilinear l) Tspace x =
      toTensor ((Ωdot + ricciSum) + (2 : ℝ) • pairSum).toContinuousMultilinearMap := by
    have hs := rawBundleConnLap_ordered_differential_prefix (g t)
      (fun i => y i t) hl hslice x
    change rawBundleConnLap (g t) ((LeviCivita (g t)).multilinear l) Tspace x =
      toTensor ((∑ i : Fin l, omega0 l (Function.update (df0 t) i
        (rawBundleConnLap (g t) ((LeviCivita (g t)).multilinear 1)
          (fun z => spatialDf0 z i) x))) + (2 : ℝ) • pairSum).toContinuousMultilinearMap at hs
    rw [hdiag] at hs
    exact hs
  erw [covariantTimeDerivWithin, hwhole.derivWithin hJ, hricci, hstatic]
  apply tensor0SSpace_ext l x
  intro v
  change Ωdot v + ricciSum v - ((Ωdot + ricciSum) + (2 : ℝ) • pairSum) v =
    (-2 : ℝ) * pairSum v
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul]
  ring

end DifferentialGeometry.PDE.RicciFlow
