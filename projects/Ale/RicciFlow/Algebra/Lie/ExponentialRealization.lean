/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Algebra.Lie.ContinuousAdjoint
import RicciFlow.Analysis.NormedAlgebra.ExponentialPrimitive
import DifferentialGeometry.Analysis.Calculus.TimeJet.Commutation
import DifferentialGeometry.Analysis.ODE.Flow.Interval

/-! # A genuine local Maurer–Cartan coframe for any real Lie algebra

The form is the actual integral of `exp (-t ad x)`, on the given Lie algebra
with its specified inner-product core. Its Maurer–Cartan identity is derived
from Jacobi and the linear ODE for this integral. No integrating group,
nilpotence, solvability, or local multiplication is an input.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter DifferentialGeometry.Analysis DifferentialGeometry.Analysis.ODE.Flow
open scoped ContDiff Topology
namespace LieAlgebra
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [c : InnerProductSpace.Core ℝ L]
private local instance : NormedAddCommGroup L := c.toNormedAddCommGroup
private local instance : InnerProductSpace ℝ L :=
  InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ L)
private local instance : NormedSpace ℝ L := InnerProductSpace.toNormedSpace

private def realizationEvolution (t : ℝ) (x : L) : L →L[ℝ] L :=
  NormedSpace.expPrimitive (-continuousAdjoint x) t

private theorem smooth_evolution :
    ContDiff ℝ ∞ (Function.uncurry (realizationEvolution (L := L))) := by
  have hA : ContDiff ℝ ∞ (fun q : ℝ × L => -continuousAdjoint q.2) :=
    ((continuousAdjoint (L := L)).contDiff.comp contDiff_snd).neg
  have hp : ContDiff ℝ ∞ (fun q : ℝ × L => (q.1, -continuousAdjoint q.2)) :=
    contDiff_fst.prodMk hA
  exact (NormedSpace.contDiff_expPrimitive (A := L →L[ℝ] L)).comp hp

private theorem evolution_ode (t : ℝ) (x : L) :
    HasDerivAt (fun s => realizationEvolution s x)
      (1 - continuousAdjoint x * realizationEvolution t x) t := by
  simpa only [realizationEvolution, neg_mul, ← sub_eq_add_neg] using
    NormedSpace.hasDerivAt_expPrimitive (-continuousAdjoint x) t

private theorem evolution_apply_ode (t : ℝ) (x v : L) :
    HasDerivAt (fun s => realizationEvolution s x v)
      (v - ⁅x, realizationEvolution t x v⁆) t := by
  simpa only [_root_.sub_apply, one_apply_eq_self,
    mul_apply_eq_comp, continuousAdjoint_apply, map_zero, add_zero]
      using! (evolution_ode t x).clm_apply (hasDerivAt_const t v)

private theorem derivative_evolution (t : ℝ) (x u v : L) :
    HasDerivAt (fun s => fderiv ℝ (realizationEvolution s) x u v)
      (-⁅u, realizationEvolution t x v⁆ -
        ⁅x, fderiv ℝ (realizationEvolution t) x u v⁆) t := by
  have hs : ContDiff ℝ ∞ (fun q : ℝ × L =>
      fderiv ℝ (realizationEvolution q.1) q.2) := by
    apply contDiffOn_univ.mp
    simpa only [univ_prod_univ] using! spatialFDeriv_contDiffOn
      (G := realizationEvolution (L := L)) uniqueDiffOn_univ isOpen_univ
      (by simpa only [univ_prod_univ] using smooth_evolution.contDiffOn)
  have hd := ((hs.comp (contDiff_id.prodMk (contDiff_const (c := x)))).differentiable
    (by simp) t).hasDerivAt
  have hcomm := fderiv_deriv_time_comm t x smooth_evolution
  have he : (fun y => deriv (fun s => realizationEvolution s y) t) =
      (fun y : L => (1 : L →L[ℝ] L) - continuousAdjoint y * realizationEvolution t y) :=
    funext fun y => (evolution_ode t y).deriv
  have hFt : DifferentiableAt ℝ (realizationEvolution t) x :=
    (smooth_evolution.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) x
  have hpartial : deriv (fun s => fderiv ℝ (realizationEvolution s) x) t u v =
      -⁅u, realizationEvolution t x v⁆ -
        ⁅x, fderiv ℝ (realizationEvolution t) x u v⁆ := by
    rw [← hcomm, he]
    rw [fderiv_const_sub]
    change ((-fderiv ℝ (fun y : L =>
      (ContinuousLinearMap.mul ℝ (L →L[ℝ] L)) (continuousAdjoint y)
        (realizationEvolution t y)) x) u) v = _
    rw [(ContinuousLinearMap.mul ℝ (L →L[ℝ] L)).fderiv_of_bilinear
      continuousAdjoint.differentiableAt hFt]
    simp only [_root_.neg_apply, _root_.add_apply,
      mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.mul_apply',
      ContinuousLinearMap.fderiv, continuousAdjoint_apply]
    abel
  have hh := (hd.clm_apply (hasDerivAt_const t u)).clm_apply (hasDerivAt_const t v)
  simpa only [Function.comp_def, id_eq, map_zero, add_zero, hpartial] using hh

/-- The actual exponential integral, regarded as a one-form on the original
Lie algebra. It becomes a coframe on a neighborhood of zero. -/
def realizationForm (x : L) : L →L[ℝ] L := realizationEvolution 1 x

/-- Smoothness of the actual one-form, with no Lie group input. -/
theorem contDiff_realizationForm : ContDiff ℝ ∞ (realizationForm (L := L)) :=
  smooth_evolution.comp (contDiff_const.prodMk contDiff_id)

@[simp] theorem realizationForm_zero : realizationForm (0 : L) = 1 := by
  simp [realizationForm, realizationEvolution, NormedSpace.expPrimitive]

/-- The actual ordinary antisymmetric derivative obeys the Maurer–Cartan
equation with the original Lie bracket, without an integrating group. -/
theorem realizationForm_maurerCartan (x u v : L) :
    fderiv ℝ realizationForm x u v - fderiv ℝ realizationForm x v u +
      ⁅realizationForm x u, realizationForm x v⁆ = 0 := by
  let D : ℝ → L := fun s =>
    fderiv ℝ (realizationEvolution s) x u v -
      fderiv ℝ (realizationEvolution s) x v u +
      ⁅realizationEvolution s x u, realizationEvolution s x v⁆
  have hD (s : ℝ) : HasDerivAt D (-continuousAdjoint x (D s)) s := by
    have hb := continuousAdjoint.hasDerivAt_of_bilinear
      (fun _ => evolution_apply_ode s x u) (fun _ => evolution_apply_ode s x v)
    have hd := ((derivative_evolution s x u v).sub (derivative_evolution s x v u)).add hb
    apply hd.congr_deriv
    change _ = -⁅x, D s⁆
    dsimp [D]
    simp only [lie_sub, sub_lie, lie_add]
    rw [leibniz_lie x (realizationEvolution s x u) (realizationEvolution s x v)]
    rw [lie_skew (realizationEvolution s x u) v]
    abel
  have hzero : D 0 = 0 := by
    have hz : realizationEvolution (L := L) 0 = 0 := by
      funext y
      exact NormedSpace.expPrimitive_zero _
    simp [D, hz]
  have hW (s : ℝ) : HasDerivWithinAt (fun _ : ℝ => (0 : L))
      ((-continuousAdjoint x) 0) univ s := by
    simpa only [map_zero] using! (hasDerivAt_const s (0 : L)).hasDerivWithinAt (s := univ)
  have he := linear_ode_unique_on_interval (J := univ) (Z := D) (W := fun _ => (0 : L))
    ordConnected_univ (mem_univ 0)
    (A := fun _ => -continuousAdjoint x) continuousOn_const
    (fun s _ => (hD s).hasDerivWithinAt)
    (fun s _ => hW s)
    hzero
  exact he (mem_univ 1)

/-- Near zero the actual smooth realization form is invertible, so it is a
genuine coframe. This is a local assertion, with no global group conclusion. -/
theorem eventually_isInvertible_realizationForm :
    ∀ᶠ x : L in 𝓝 0, (realizationForm x).IsInvertible := by
  have h : (realizationForm (0 : L)).IsInvertible := by
    rw [realizationForm_zero]
    exact ⟨ContinuousLinearEquiv.refl ℝ L, rfl⟩
  exact contDiff_realizationForm.continuous.continuousAt h.eventually_nhds

end LieAlgebra
