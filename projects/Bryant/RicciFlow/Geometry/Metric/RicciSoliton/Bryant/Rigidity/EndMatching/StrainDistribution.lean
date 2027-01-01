/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.VelocityDistribution

/-! # Recovering the strain of the limiting vector field by distributional calculus

The corrected field itself needs only exterior smoothness. Polynomial derivative bounds
are used on the actual pulled metric and on the explicit limiting field. Integrating the
first derivatives of the velocity errors by parts raises the test order from one to two.
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff InnerProductSpace BigOperators
namespace BryantBlueprint

local notation "E" => Euc 4
local notation "∞₄" => comap (norm : Euc 4 → ℝ) atTop

private theorem smooth_strainAt {G : E → CartesianBilinear} {W : E → E} {x : E}
    (hG : ContDiffAt ℝ ∞ G x) (hW : ContDiffAt ℝ ∞ W x) (u v : E) :
    ContDiffAt ℝ ∞ (fun y => cartesianStrain G W y u v) x := by
  have hg := (hG.clm_apply (contDiffAt_const (c := u))).clm_apply (contDiffAt_const (c := v))
  have hD := hW.fderiv_right (m := ∞) le_rfl
  exact (((hg.fderiv_right (m := ∞) le_rfl).clm_apply hW).add
    ((hG.clm_apply (hD.clm_apply contDiffAt_const)).clm_apply contDiffAt_const)).add
    ((hG.clm_apply contDiffAt_const).clm_apply (hD.clm_apply contDiffAt_const))

/-- A metric and an explicit vector field with polynomial jets give a genuine scalar Lie
strain coefficient with polynomial jets, on every fixed pair of Cartesian test slots. -/
theorem ExteriorPolynomial.cartesianStrain {G : E → CartesianBilinear} {V : E → E}
    (hG : ExteriorPolynomial G) (hV : ExteriorPolynomial V) (u v : E) :
    ExteriorPolynomial (fun y => cartesianStrain G V y u v) := by
  let U := ExteriorPolynomial.const u
  let H := ExteriorPolynomial.const v
  exact ((((hG.clm_apply U).clm_apply H).fderiv.clm_apply hV).add
    ((hG.clm_apply (hV.fderiv.clm_apply U)).clm_apply H)).add
    ((hG.clm_apply U).clm_apply (hV.fderiv.clm_apply H))

private theorem basis_coefficient_sum (e : OrthonormalBasis (Fin 4) ℝ E)
    (B : E →L[ℝ] ℝ) (z : E) : (∑ i : Fin 4, B (e i) * ⟪e i, z⟫_ℝ) = B z := by
  have h := congrArg B (e.sum_repr' z)
  simpa only [map_sum, map_smul, smul_eq_mul, mul_comm] using h

/-- Exact coordinate expansion of the strain difference, including the transport term
and both derivatives of the vector-field slots. -/
theorem cartesianStrain_difference_basis (G : E → CartesianBilinear) {W V : E → E} {x : E}
    (hW : DifferentiableAt ℝ W x) (hV : DifferentiableAt ℝ V x) (u v : E)
    (e : OrthonormalBasis (Fin 4) ℝ E) :
    cartesianStrain G W x u v - cartesianStrain G V x u v =
      ∑ i : Fin 4, (
        fderiv ℝ (fun y => G y u v) x (e i) * velocityDifferenceComponent W V (e i) x +
        G x (e i) v * fderiv ℝ (velocityDifferenceComponent W V (e i)) x u +
        G x u (e i) * fderiv ℝ (velocityDifferenceComponent W V (e i)) x v) := by
  let D := fderiv ℝ W x - fderiv ℝ V x
  have he (i : Fin 4) (z : E) :
      fderiv ℝ (velocityDifferenceComponent W V (e i)) x z = ⟪e i, D z⟫_ℝ := by
    have h := (innerSL ℝ (e i)).hasFDerivAt.comp x (hW.hasFDerivAt.fun_sub hV.hasFDerivAt)
    exact congrArg (fun L : E →L[ℝ] ℝ => L z) h.fderiv
  simp_rw [he]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  change _ = (∑ i, fderiv ℝ (fun y => G y u v) x (e i) * ⟪e i, W x - V x⟫_ℝ) +
    (∑ i, (G x).flip v (e i) * ⟪e i, D u⟫_ℝ) +
    ∑ i, G x u (e i) * ⟪e i, D v⟫_ℝ
  rw [basis_coefficient_sum e, basis_coefficient_sum e, basis_coefficient_sum e]
  simp only [cartesianStrain, D, ContinuousLinearMap.flip_apply,
    sub_apply, map_sub]
  abel

/-- An order-one distributional error in the components of the velocities implies an
order-two distributional error in their Lie strains. The only metric bounds used here
are on the coefficients of the true metric. -/
theorem distribution_cartesianStrain_difference {μ : Measure E} [μ.IsAddHaarMeasure]
    {G : E → CartesianBilinear} {W V : E → E} (hG : ExteriorPolynomial G)
    (hW : ∀ᶠ x in ∞₄, ContDiffAt ℝ ∞ W x) (hV : ∀ᶠ x in ∞₄, ContDiffAt ℝ ∞ V x)
    (hvel : ∀ e : E, ExteriorDistribution μ (velocityDifferenceComponent W V e) 1) (u v : E) :
    ExteriorDistribution μ (fun x => cartesianStrain G W x u v - cartesianStrain G V x u v) 2 := by
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  let U := ExteriorPolynomial.const u
  let H := ExteriorPolynomial.const v
  let P := fun i : Fin 4 => ExteriorPolynomial.const (e i)
  have hq := ((hG.clm_apply U).clm_apply H).fderiv
  let L := fun i : Fin 4 => fun x : E =>
    fderiv ℝ (fun y => G y u v) x (e i) * velocityDifferenceComponent W V (e i) x +
    G x (e i) v * fderiv ℝ (velocityDifferenceComponent W V (e i)) x u +
    G x u (e i) * fderiv ℝ (velocityDifferenceComponent W V (e i)) x v
  have hL (i : Fin 4) : ExteriorDistribution μ (L i) 2 := by
    let f := hvel (e i)
    exact (((f.weaken (by decide : 1 ≤ 2)).mul_coeff (hq.clm_apply (P i))).add
      ((f.directional u).mul_coeff ((hG.clm_apply (P i)).clm_apply H))).add
      ((f.directional v).mul_coeff ((hG.clm_apply U).clm_apply (P i)))
  apply (ExteriorDistribution.sum Finset.univ L (fun i _ => hL i)).congr
  filter_upwards [hW, hV] with x hx₁ hx₂
  exact (cartesianStrain_difference_basis G (hx₁.differentiableAt (by simp))
    (hx₂.differentiableAt (by simp)) u v e).symm

/-- The canonical rotation plus a constant radial speed has exponentially small full
Cartesian strain jets, obtained from the weak estimates of the corrected field. -/
theorem shellJetDecay_rotationWithRadialConstant {G : E → CartesianBilinear} {W : E → E}
    (A : E →L[ℝ] E) (c : ℝ) (hG : ExteriorPolynomial G)
    (hW : ∀ᶠ x in ∞₄, ContDiffAt ℝ ∞ W x)
    (hang : ∀ e : E, ShellDistributionDecay volume norm (angularErrorComponent W A e) 1)
    (hrad : WeightedShell volume (fun y => radialFieldAction W y - c))
    (hstrain : ∀ u v : E, WeightedShell volume (fun x => cartesianStrain G W x u v))
    (u v : E) :
    ShellJetDecay (fun x => cartesianStrain G (rotationWithRadialConstant A c) x u v) := by
  let V := rotationWithRadialConstant A c
  have hV := exteriorPolynomial_rotationWithRadialConstant A c
  have hvel := distribution_velocityDifference A c hW hang hrad
  have hdiff := distribution_cartesianStrain_difference hG hW hV.smooth hvel u v
  have hstr := ExteriorDistribution.of_weighted (hstrain u v)
    ((hG.smooth.and hW).mono (fun _ h => smooth_strainAt h.1 h.2 u v))
  have hweak : ExteriorDistribution volume (fun x => cartesianStrain G V x u v) 2 := by
    simpa only [sub_sub_cancel] using (hstr.weaken (by decide : 0 ≤ 2)).sub hdiff
  exact hweak.shellJets (hG.cartesianStrain hV u v).jets

end BryantBlueprint
