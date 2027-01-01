/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.ExteriorEuler
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.IntrinsicShell

/-! # From weighted strain and drift to tested angular convergence

The corrected angular error solves an Euler equation whose forcing and fluxes
are exponentially integrable in ordinary Cartesian volume. In particular no
pointwise derivative estimates for the corrected field or strain are inputs.
-/

noncomputable section
open Filter Function Metric MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace

namespace BryantBlueprint
local notation "L∞" => comap (norm : Euc 4 → ℝ) atTop

/-- Smoothness on a full exterior, used to differentiate the distributional
identities only where the end coordinates are valid. -/
def ExteriorSmooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (u : Euc 4 → F) : Prop :=
  ∀ᶠ x in L∞, ContDiffAt ℝ ∞ u x

theorem exteriorSmooth_radialAction {W : Euc 4 → Euc 4} (hW : ExteriorSmooth W) :
    ExteriorSmooth (radialFieldAction W) := by
  filter_upwards [FluxCoefficient.radial.smooth, hW] with x hx hy using hx.inner ℝ hy

theorem exteriorSmooth_angularComponent {W : Euc 4 → Euc 4} (hW : ExteriorSmooth W)
    (A : Euc 4 →L[ℝ] Euc 4) (e : Euc 4) : ExteriorSmooth (angularErrorComponent W A e) := by
  filter_upwards [FluxCoefficient.radial.smooth, hW,
    tendsto_comap.eventually_gt_atTop (0 : ℝ)] with x hn hw hx
  exact contDiffAt_const.inner ℝ
    ((angularField_contDiffAt hx hw).sub (A.contDiff.contDiffAt.comp x hn))

theorem exteriorSmooth_cartesianStrain {G : Euc 4 → CartesianBilinear} {W v z : Euc 4 → Euc 4}
    (hG : ExteriorSmooth G) (hW : ExteriorSmooth W) (hv : ExteriorSmooth v)
    (hz : ExteriorSmooth z) :
    ExteriorSmooth (fun x => cartesianStrain G W x (v x) (z x)) := by
  let Q (x : Euc 4) := fderiv ℝ G x (W x) (v x) (z x) +
    G x (fderiv ℝ W x (v x)) (z x) + G x (v x) (fderiv ℝ W x (z x))
  have hQ : ExteriorSmooth Q := by
    filter_upwards [hG, hW, hv, hz] with x hg hw ht hu
    have hg' := hg.fderiv_right (m := ∞) le_rfl
    have hw' := hw.fderiv_right (m := ∞) le_rfl
    exact ((((hg'.clm_apply hw).clm_apply ht).clm_apply hu).add
      ((hg.clm_apply (hw'.clm_apply ht)).clm_apply hu)).add
        ((hg.clm_apply ht).clm_apply (hw'.clm_apply hu))
  have he : ∀ᶠ x in L∞, cartesianStrain G W x (v x) (z x) = Q x := by
    filter_upwards [hG] with x hg
    have H := hg.differentiableAt (by simp)
    unfold cartesianStrain Q
    rw [fderiv_clm_apply (H.clm_apply (differentiableAt_const _)) (differentiableAt_const _),
      fderiv_clm_apply H (differentiableAt_const _)]
    simp
  filter_upwards [hQ, eventually_nhds_of_exterior he] with x hx hh using hx.congr_of_eventuallyEq hh

/-- A single fixed vector tests the Euler equation. The radial scalar is permitted
a constant drift; only its difference from that constant enters the flux. -/
theorem angularErrorComponent_distribution {G : Euc 4 → CartesianBilinear} {W : Euc 4 → Euc 4}
    (A : Euc 4 →L[ℝ] Euc 4) (c : ℝ) (hG : FluxCoefficient G) (hW : ExteriorSmooth W)
    {m : ℕ} (hc : ∀ᶠ x in L∞, ∀ z : Euc 4, ‖z‖ ^ 2 ≤ ‖x‖ ^ m * G x z z)
    (hsym : ∀ᶠ x in L∞, ∀ v z, G x v z = G x z v)
    (hnormal : ∀ᶠ x in L∞, ∀ z, G x (radialDirection x) z =
      G x (radialDirection x) (radialDirection x) * inner ℝ (radialDirection x) z)
    (hact : WeightedShell volume (fun x => radialFieldAction W x - c))
    (hstrain : ∀ e : Euc 4, WeightedShell volume
      (fun x => cartesianStrain G W x (radialDirection x) (angularDual G x e)))
    (hlim : Tendsto (angularError W A) L∞ (𝓝 0)) (e : Euc 4) :
    ShellDistributionDecay volume norm (angularErrorComponent W A e) 1 := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  let q (x : Euc 4) := radialFieldAction W x - c
  let B (i : Fin 4) := angularFluxCoeff G e (b i)
  let z (x : Euc 4) := angularDual G x e
  let a (x : Euc 4) := G x (radialDirection x) (radialDirection x)
  let h (x : Euc 4) := cartesianStrain G W x (radialDirection x) (z x)
  let L (i : Fin 4) (x : Euc 4) := B i x * q x
  let T (i : Fin 4) (x : Euc 4) := fderiv ℝ (B i) x (b i) * q x
  let H (x : Euc 4) := h x + -(∑ i, T i x)
  have hB (i : Fin 4) : FluxCoefficient (B i) := angularFluxCoeff_bound hG hc e (b i)
  have ha : FluxCoefficient a := (hG.clm_apply .radial).clm_apply .radial
  have hz : FluxCoefficient z := hG.angularDual hc e
  have hq : ExteriorSmooth q :=
    (exteriorSmooth_radialAction hW).mono fun _ hx => hx.sub contDiffAt_const
  have hh : ExteriorSmooth h := exteriorSmooth_cartesianStrain hG.smooth hW
    FluxCoefficient.radial.smooth hz.smooth
  have hL (i : Fin 4) : ExteriorSmooth (L i) :=
    ((hB i).smooth.and hq).mono fun _ hx => hx.1.mul hx.2
  have hT (i : Fin 4) : ExteriorSmooth (T i) :=
    ((hB i).smooth.and hq).mono fun _ hx =>
      ((hx.1.fderiv_right (m := ∞) le_rfl).clm_apply contDiffAt_const).mul hx.2
  have hH : ExteriorSmooth H := by
    filter_upwards [hh, Filter.eventually_all.mpr hT] with x hx hy
    exact hx.add (ContDiffAt.sum fun i _ => hy i).neg
  have hIL (i : Fin 4) : WeightedShell volume (L i) :=
    hact.of_polynomialSize (hB i).size ((hL i).mono fun _ hx => hx.continuousAt) (.of_forall
      fun x => by simp only [L, q, abs_mul, Real.norm_eq_abs, le_refl])
  have hIT (i : Fin 4) : WeightedShell volume (T i) :=
    hact.of_polynomialSize ((hB i).first (b i)) ((hT i).mono fun _ hx => hx.continuousAt)
      (.of_forall fun x => by simp only [T, q, abs_mul, Real.norm_eq_abs, le_refl])
  have hIH : WeightedShell volume H := (hstrain e).add
    ((WeightedShell.finsetSum Finset.univ T (fun i _ => hIT i)
      (fun i _ => (hT i).mono fun _ hx => hx.continuousAt)).neg)
    (hH.mono fun _ hx => hx.continuousAt)
  apply shellDistributionDecay_of_exteriorEuler b hIH hIL (exteriorSmooth_angularComponent hW A e)
    (hH.mono fun _ hx => hx.continuousAt) hL _ _
  · filter_upwards [hG.smooth, hW, ha.smooth, hc, hsym, eventually_nhds_of_exterior hnormal,
      tendsto_comap.eventually_gt_atTop (0 : ℝ), Filter.eventually_all.mpr (fun i => (hB i).smooth),
      exteriorSmooth_radialAction hW, hq] with x hg hw hax hcx hs hn hx hBx h₀ hqx
    have hstat := euler_angularErrorComponent G a W A e hx hg hw (hax.differentiableAt (by simp))
      (gram_invertible_of_coercive _ hcx) hs hn
    have hqD : fderiv ℝ q x = fderiv ℝ (radialFieldAction W) x := by
      exact ((h₀.differentiableAt (by simp)).hasFDerivAt.sub_const c).fderiv
    have hder (i : Fin 4) : fderiv ℝ (L i) x (b i) =
        T i x + B i x * fderiv ℝ q x (b i) := by
      have hd := ((hBx i).differentiableAt (by simp)).hasFDerivAt.mul
        ((hqx.differentiableAt (by simp)).hasFDerivAt)
      change fderiv ℝ (B i * q) x (b i) = _
      rw [hd.fderiv]
      change B i x * fderiv ℝ q x (b i) + q x * fderiv ℝ (B i) x (b i) = _
      dsimp only [T]; ring
    have hsum : ∑ i, B i x * fderiv ℝ q x (b i) = -a x * fderiv ℝ q x (z x) := by
      have h := congrArg (fderiv ℝ q x) (b.sum_repr' (z x))
      simp only [map_sum, map_smul, smul_eq_mul] at h
      calc
        _ = ∑ i, -a x * (inner ℝ (b i) (z x) * fderiv ℝ q x (b i)) := by
          apply Finset.sum_congr rfl fun i _ => ?_
          dsimp only [B, angularFluxCoeff, a, z]; ring
        _ = _ := by rw [← Finset.mul_sum, h]
    change fderiv ℝ (angularErrorComponent W A e) x x = h x + -(∑ i, T i x) +
      ∑ i, fderiv ℝ (L i) x (b i)
    simp_rw [hder]
    rw [Finset.sum_add_distrib, hsum, hqD, hstat]
    change h x - a x * _ = _
    ring
  · have h := ((innerSL ℝ e).continuous.tendsto 0).comp hlim
    change Tendsto ((innerSL ℝ e) ∘ angularError W A) L∞ (𝓝 0)
    simpa only [map_zero] using h

end BryantBlueprint
