module

public import DifferentialGeometry.Analysis.Elliptic.Lichnerowicz
public import DifferentialGeometry.Geometry.Curvature.RoundSphere
public import DifferentialGeometry.Geometry.Metric.Sphere.Round.TotalArea
public import DifferentialGeometry.Geometry.Metric.Sphere.Isometry.OrthogonalAction
public import DifferentialGeometry.Geometry.Measure.Isometry
public import Mathlib.Analysis.Normed.Lp.PiLp
public import DifferentialGeometry.Geometry.Metric.Sphere.Round.Intrinsic
public import DifferentialGeometry.Geometry.Metric.Sphere.Round.Shape
public import DifferentialGeometry.Geometry.Operator.Gradient.Basic
public import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian
public import DifferentialGeometry.Analysis.Calculus.InnerProduct
public import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
public import DifferentialGeometry.Geometry.Operator.Laplacian
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Scaling
public import DifferentialGeometry.Geometry.Comparison.Busemann.Support.HorosphereHessianLimit
public import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Green.Identities
public import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification

/-!
# Low spherical harmonics, area, and the first spectral gap on `S²`

This file formalizes the first- and second-order spherical harmonics on the round
two-sphere `S²(1) ⊂ ℝ³`, the rescaled round sphere `S²(√2)` obtained by
`scaleMetric 2 (roundMetric)`, its area, and the Lichnerowicz--Obata lower bound
for the first nonzero Laplace eigenvalue.  The results correspond to the round
factor used in `paper/generic-type-i.tex`, lines 1082--1092 and 1997--1999, and
to the spectral discussion in Sections 6--15.

The Laplace--Beltrami operator is DG's `ΔG = divergenceG ∘ gradG`, i.e. the
analyst's `div ∇`; hence on `S²(1)` one has `Δ x_i = -2 x_i`, and on
`S²(√2)` one has `Δ x_i = -x_i`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Bundle Manifold Metric Set MeasureTheory
open DifferentialGeometry
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Geometry.Topology
open scoped Manifold ContDiff RealInnerProductSpace ENNReal Topology

namespace DifferentialGeometry.Geometry.Sphere

local notation "Amb" => EuclideanSpace ℝ (Fin 3)
local notation "SS" => Metric.sphere (0 : Amb) 1
local instance : Fact (Module.finrank ℝ Amb = 2 + 1) := ⟨by simp⟩

/-- The scaling factor `2` is positive. -/
theorem two_pos : (0 : ℝ) < 2 := by norm_num


private noncomputable def coordGrad (w : Amb) (x : SS) : TangentSpace (𝓡 2) x :=
  (dInclEquiv (n := 2) x).symm ((ℝ ∙ (x : Amb))ᗮ.orthogonalProjectionOnto w)

private lemma dIncl_coordGrad (w : Amb) (x : SS) :
    dIncl (n := 2) x (coordGrad w x) = w - ⟪(x : Amb), w⟫ • (x : Amb) := by
  rw [coordGrad]
  change (↑((dInclEquiv (n := 2) x)
    ((dInclEquiv (n := 2) x).symm ((ℝ ∙ (x : Amb))ᗮ.orthogonalProjectionOnto w))) : Amb) = _
  rw [(dInclEquiv (n := 2) x).apply_symm_apply]
  rw [Submodule.coe_orthogonalProjectionOnto_apply]
  have hsing : (ℝ ∙ (x : Amb)).starProjection w = ⟪(x : Amb), w⟫ • (x : Amb) :=
    Submodule.starProjection_unit_singleton ℝ (norm_eq_of_mem_sphere x) w
  have hsplit := (ℝ ∙ (x : Amb)).starProjection_add_starProjection_orthogonal w
  rw [hsing] at hsplit
  exact eq_sub_of_add_eq (by rw [add_comm]; exact hsplit)

private lemma gradFun_innerCoordFun (w : Amb) (x : SS) :
    gradFun (I := 𝓡 2) (roundMetric (E := Amb) (n := 2))
      (fun p => innerCoordFun (E := Amb) (n := 2) w p) x = coordGrad w x := by
  apply (gradFun_unique (I := 𝓡 2) (roundMetric (E := Amb) (n := 2))
    (fun p => innerCoordFun (E := Amb) (n := 2) w p) (w := coordGrad w x) ?_).symm
  intro v
  rw [roundMetric_inner]
  rw [dIncl_coordGrad]
  rw [mfderiv_innerCoordFun]
  simp only [inner_sub_left, inner_smul_left, dIncl_orth]
  ring

private lemma dInclField_coordGrad (w : Amb) (x : SS) :
    dInclField (n := 2) (coordGrad w) x = w - ⟪(x : Amb), w⟫ • (x : Amb) := by
  rw [dInclField_apply, dIncl_coordGrad]

private lemma ambDeriv_coordGrad (w : Amb) (x : SS) (v : TangentSpace (𝓡 2) x) :
    ambDeriv (n := 2) (coordGrad w) x v =
      - (⟪w, dIncl (n := 2) x v⟫ • (x : Amb) + ⟪(x : Amb), w⟫ • dIncl (n := 2) x v) := by
  rw [ambDeriv_apply]
  have hfun : dInclField (n := 2) (coordGrad w) =
      fun p : SS => w - ⟪(p : Amb), w⟫ • (p : Amb) := by
    funext p
    exact dInclField_coordGrad w p
  rw [hfun]
  have hderiv : mvfderiv (𝓡 2) (fun p : SS => w - ⟪(p : Amb), w⟫ • (p : Amb)) x v =
      - (⟪w, dIncl (n := 2) x v⟫ • (x : Amb) + ⟪(x : Amb), w⟫ • dIncl (n := 2) x v) := by
    have hinnerC : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun p : SS => ⟪w, (p : Amb)⟫) :=
      (innerCoordFun (E := Amb) (n := 2) w).contMDiff
    have hc : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) (fun p : SS => ⟪w, (p : Amb)⟫) x :=
      hinnerC.contMDiffAt.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hid : MDifferentiableAt (𝓡 2) 𝓘(ℝ, Amb) (fun p : SS => (p : Amb)) x :=
      (contMDiff_coe_sphere (E := Amb) (n := 2)).contMDiffAt.mdifferentiableAt
        (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hfun' : (fun p : SS => w - ⟪(p : Amb), w⟫ • (p : Amb)) =
        fun p : SS => w - ⟪w, (p : Amb)⟫ • (p : Amb) := by
      funext p
      rw [real_inner_comm]
    rw [hfun']
    change mvfderiv (𝓡 2) ((fun _ : SS => w) -
      ((fun p : SS => ⟪w, (p : Amb)⟫) • (fun p : SS => (p : Amb)))) x v = _
    rw [mvfderiv_sub mdifferentiableAt_const (hc.smul hid)]
    rw [mvfderiv_const]
    rw [mvfderiv_smul hc hid]
    simp only [neg_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, zero_sub]
    have hd : mvfderiv (𝓡 2) (fun p : SS => ⟪w, (p : Amb)⟫) x v =
        ⟪w, dIncl (n := 2) x v⟫ :=
      mvfderiv_inner_left (n := 2) w hid v
    rw [hd]
    simp only [neg_add_rev]
    rw [real_inner_comm (x : Amb) w]
    abel
  exact hderiv

private lemma hessFun_coord (w : Amb) (x : SS) (v W : TangentSpace (𝓡 2) x) :
    hessFun (I := 𝓡 2) (roundMetric (E := Amb) (n := 2))
      (fun p => innerCoordFun (E := Amb) (n := 2) w p) x v W =
        - innerCoordFun (E := Amb) (n := 2) w x *
          (roundMetric (E := Amb) (n := 2)).inner x v W := by
  rw [hessFun_eq_cov_grad (I := 𝓡 2) (g := roundMetric (E := Amb) (n := 2))
    (f := fun p => innerCoordFun (E := Amb) (n := 2) w p)
    (innerCoordFun (E := Amb) (n := 2) w).contMDiff x v W]
  have hS : MDifferentiableAt (𝓡 2) (𝓡 2).tangent
      (fun y => TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) y
        (gradFun (I := 𝓡 2) (roundMetric (E := Amb) (n := 2))
          (fun p => innerCoordFun (E := Amb) (n := 2) w p) y)) x :=
    (gradFun_contMDiff_total (I := 𝓡 2) (g := roundMetric (E := Amb) (n := 2))
      (f := fun p => innerCoordFun (E := Amb) (n := 2) w p)
      (innerCoordFun (E := Amb) (n := 2) w).contMDiff).contMDiffAt.mdifferentiableAt
        (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  rw [roundMetric_inner]
  rw [show (leviCivitaConnection (I := 𝓡 2) (roundMetric (E := Amb) (n := 2))) =
      metricCov (I := 𝓡 2) (g := roundMetric (E := Amb) (n := 2)) from rfl]
  rw [inner_dIncl_metricCov (n := 2)
    (S := fun y => gradFun (I := 𝓡 2) (roundMetric (E := Amb) (n := 2))
      (fun p => innerCoordFun (E := Amb) (n := 2) w p) y) hS v W]
  have hgrad : (fun y => gradFun (I := 𝓡 2) (roundMetric (E := Amb) (n := 2))
      (fun p => innerCoordFun (E := Amb) (n := 2) w p) y) = coordGrad w := by
    funext y
    exact gradFun_innerCoordFun w y
  rw [hgrad]
  rw [ambDeriv_coordGrad]
  rw [roundMetric_inner]
  have hfx : innerCoordFun (E := Amb) (n := 2) w x = ⟪w, (x : Amb)⟫ := rfl
  rw [hfx]
  simp only [inner_neg_left, inner_add_left, inner_smul_left, dIncl_orth, mul_zero, zero_add,
    starRingEnd_apply, star_trivial]
  rw [real_inner_comm (x : Amb) w]
  ring

private lemma exists_onb (x : SS) :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
        (TangentSpace (𝓡 2) x),
      ∀ i j, (roundMetric (E := Amb) (n := 2)).inner x (b i) (b j) =
        if i = j then (1 : ℝ) else 0 := by
  let g := roundMetric (E := Amb) (n := 2)
  let D := (tangentMetricData (I := 𝓡 2) g x).metric
  let : InnerProductSpace.Core ℝ (TangentSpace (𝓡 2) x) := D.toCore
  let : NormedAddCommGroup (TangentSpace (𝓡 2) x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ (TangentSpace (𝓡 2) x) _ _ _ D.toCore
  let : InnerProductSpace ℝ (TangentSpace (𝓡 2) x) :=
    @InnerProductSpace.ofCore ℝ (TangentSpace (𝓡 2) x) _ _ _ D.toCore.toCore
  let ob := stdOrthonormalBasis ℝ (TangentSpace (𝓡 2) x)
  let h : Module.finrank ℝ (TangentSpace (𝓡 2) x) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    have h1 : Module.finrank ℝ (TangentSpace (𝓡 2) x) = 2 := by
      change Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2
      exact finrank_euclideanSpace_fin
    have h2 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 :=
      finrank_euclideanSpace_fin
    rw [h1, h2]
  let ob' := ob.reindex (finCongr h)
  let basis := ob'.toBasis
  refine ⟨basis, ?_⟩
  intro i j
  have hinner : Inner.inner ℝ (ob' i) (ob' j) = D.inner (ob' i) (ob' j) :=
    MetricFiberData.toCore_inner D (ob' i) (ob' j)
  have hob := ob'.inner_eq_ite i j
  change g.inner x (basis i) (basis j) = if i = j then (1 : ℝ) else 0
  rw [← TangentMetricData.inner_eq (tangentMetricData (I := 𝓡 2) g x) (basis i) (basis j)]
  change D.inner (ob' i) (ob' j) = if i = j then (1 : ℝ) else 0
  rw [← hinner]
  exact hob

/-- `Δ x_w = -2 x_w` on the unit round sphere. -/
lemma laplacian_innerCoordFun (w : Amb) (x : SS) :
    ΔG (I := 𝓡 2) (roundMetric (E := Amb) (n := 2))
      (innerCoordFun (E := Amb) (n := 2) w) x =
        -2 * innerCoordFun (E := Amb) (n := 2) w x := by
  change ΔG (I := 𝓡 2) (roundMetric (E := Amb) (n := 2))
    (⟨fun p => innerCoordFun (E := Amb) (n := 2) w p,
      (innerCoordFun (E := Amb) (n := 2) w).contMDiff⟩ : C^∞⟮𝓡 2, SS; ℝ⟯) x =
        -2 * innerCoordFun (E := Amb) (n := 2) w x
  rw [← laplacian_levi_eq (I := 𝓡 2) (roundMetric (E := Amb) (n := 2))
    (innerCoordFun (E := Amb) (n := 2) w).contMDiff x]
  obtain ⟨b, hON⟩ := exists_onb x
  rw [laplacian_eq_sum_hessian (I := 𝓡 2) (g := roundMetric (E := Amb) (n := 2))
    (f := fun p => innerCoordFun (E := Amb) (n := 2) w p) isOpen_univ
    (innerCoordFun (E := Amb) (n := 2) w).contMDiff.contMDiffOn (mem_univ x) b hON]
  have hsum : (∑ i, hessFun (I := 𝓡 2) (roundMetric (E := Amb) (n := 2))
      (fun p => innerCoordFun (E := Amb) (n := 2) w p) x (b i) (b i)) =
      ∑ _i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))),
        -innerCoordFun (E := Amb) (n := 2) w x := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hessFun_coord]
    rw [hON i i]
    simp
  rw [hsum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 :=
    finrank_euclideanSpace_fin
  rw [hdim]
  norm_num


private lemma inner_grad_coord (i j : Fin 3) (x : SS) :
    (roundMetric (E := Amb) (n := 2)).inner x
      (gradFun (I := 𝓡 2) (roundMetric (E := Amb) (n := 2))
        (fun p => innerCoordFun (E := Amb) (n := 2) (EuclideanSpace.single i (1 : ℝ)) p) x)
      (gradFun (I := 𝓡 2) (roundMetric (E := Amb) (n := 2))
        (fun p => innerCoordFun (E := Amb) (n := 2) (EuclideanSpace.single j (1 : ℝ)) p) x) =
      (if i = j then (1 : ℝ) else 0) -
        innerCoordFun (E := Amb) (n := 2) (EuclideanSpace.single i (1 : ℝ)) x *
          innerCoordFun (E := Amb) (n := 2) (EuclideanSpace.single j (1 : ℝ)) x := by
  have hcoord : ∀ w : Amb, dIncl (n := 2) x (coordGrad w x) = w - ⟪w, (x : Amb)⟫ • (x : Amb) := by
    intro w
    rw [dIncl_coordGrad, real_inner_comm]
  rw [gradFun_innerCoordFun, gradFun_innerCoordFun]
  rw [roundMetric_inner, hcoord, hcoord]
  change ⟪EuclideanSpace.single i (1 : ℝ) -
      ⟪EuclideanSpace.single i (1 : ℝ), (x : Amb)⟫ • (x : Amb),
    EuclideanSpace.single j (1 : ℝ) -
      ⟪EuclideanSpace.single j (1 : ℝ), (x : Amb)⟫ • (x : Amb)⟫ =
    (if i = j then (1 : ℝ) else 0) -
      ⟪EuclideanSpace.single i (1 : ℝ), (x : Amb)⟫ *
        ⟪EuclideanSpace.single j (1 : ℝ), (x : Amb)⟫
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
  norm_num
  by_cases hij : i = j
  · subst j
    simp only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
      PiLp.single_apply, one_mul, conj_trivial]
  · have hji : ¬ j = i := fun h => hij h.symm
    simp only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
      PiLp.single_apply, hij, hji, one_mul, conj_trivial]


private lemma Delta_mul {F H : SS → ℝ}
    (hF : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ F)
    (hH : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ H) (x : SS) :
    ΔG (I := 𝓡 2) (roundMetric (E := Amb) (n := 2))
        (⟨F * H, hF.mul hH⟩ : C^∞⟮𝓡 2, SS; 𝓘(ℝ, ℝ), ℝ⟯) x =
      F x * ΔG (I := 𝓡 2) (roundMetric (E := Amb) (n := 2))
          (⟨H, hH⟩ : C^∞⟮𝓡 2, SS; 𝓘(ℝ, ℝ), ℝ⟯) x +
        H x * ΔG (I := 𝓡 2) (roundMetric (E := Amb) (n := 2))
          (⟨F, hF⟩ : C^∞⟮𝓡 2, SS; 𝓘(ℝ, ℝ), ℝ⟯) x +
          2 * (roundMetric (E := Amb) (n := 2)).inner x
            (gradFun (I := 𝓡 2) (roundMetric (E := Amb) (n := 2)) F x)
            (gradFun (I := 𝓡 2) (roundMetric (E := Amb) (n := 2)) H x) := by
  let g := roundMetric (E := Amb) (n := 2)
  have hFmd : ∀ᶠ y in nhds x, MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) F y :=
    Filter.Eventually.of_forall fun y =>
      hF.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hHmd : ∀ᶠ y in nhds x, MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) H y :=
    Filter.Eventually.of_forall fun y =>
      hH.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hgradF : MDifferentiableAt (𝓡 2) (𝓡 2).tangent
      (fun y : SS => TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) y
        (gradientFun (I := 𝓡 2) g F y)) x :=
    (gradFun_contMDiff_total (I := 𝓡 2) (g := g) hF).contMDiffAt.mdifferentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hgradH : MDifferentiableAt (𝓡 2) (𝓡 2).tangent
      (fun y : SS => TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) y
        (gradientFun (I := 𝓡 2) g H y)) x :=
    (gradFun_contMDiff_total (I := 𝓡 2) (g := g) hH).contMDiffAt.mdifferentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  rw [← laplacian_levi_eq (I := 𝓡 2) g (hF.mul hH) x]
  change laplacian (I := 𝓡 2) (leviCivitaConnection (I := 𝓡 2) g) g
      (fun y : SS => F y * H y) x =
    F x * ΔG (I := 𝓡 2) g (⟨H, hH⟩ : C^∞⟮𝓡 2, SS; 𝓘(ℝ, ℝ), ℝ⟯) x +
      H x * ΔG (I := 𝓡 2) g (⟨F, hF⟩ : C^∞⟮𝓡 2, SS; 𝓘(ℝ, ℝ), ℝ⟯) x +
        2 * g.inner x (gradFun (I := 𝓡 2) g F x) (gradFun (I := 𝓡 2) g H x)
  rw [laplacian_mul_at (I := 𝓡 2) (cov := leviCivitaConnection (I := 𝓡 2) g) g
    (f := F) (h := H) hFmd hHmd hgradF hgradH]
  rw [laplacian_levi_eq (I := 𝓡 2) g hH x,
    laplacian_levi_eq (I := 𝓡 2) g hF x]
  rfl


/-- The `i`-th ambient coordinate restricted to the unit sphere: `p ↦ p_i`. -/
noncomputable def coordFun (i : Fin 3) : C^∞⟮𝓡 2, SS; 𝓘(ℝ, ℝ), ℝ⟯ :=
  innerCoordFun (E := Amb) (n := 2) (EuclideanSpace.single i (1 : ℝ))

/-- The product `x_i x_j` of two coordinate functions on `S²`. -/
noncomputable def prodFun (i j : Fin 3) : C^∞⟮𝓡 2, SS; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨(coordFun i : SS → ℝ) * (coordFun j : SS → ℝ),
    (coordFun i).contMDiff.mul (coordFun j).contMDiff⟩

/-- The traceless quadratic harmonic `x_i x_j - (1/3) δ_ij` on `S²`. -/
noncomputable def qFun (i j : Fin 3) : C^∞⟮𝓡 2, SS; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun p => prodFun i j p - (if i = j then (1 / 3 : ℝ) else 0),
    (prodFun i j).contMDiff.sub contMDiff_const⟩

/-- `Δ q_ij = -6 q_ij` on the unit round sphere. -/
lemma laplacian_qFun (i j : Fin 3) (x : SS) :
    ΔG (I := 𝓡 2) (roundMetric (E := Amb) (n := 2)) (qFun i j) x =
      -6 * qFun i j x := by
  let g := roundMetric (E := Amb) (n := 2)
  let F : SS → ℝ := coordFun i
  let H : SS → ℝ := coordFun j
  let c : ℝ := if i = j then (1 / 3 : ℝ) else 0
  have hF : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ F := (coordFun i).contMDiff
  have hH : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ H := (coordFun j).contMDiff
  change ΔG (I := 𝓡 2) g
    (⟨fun y => prodFun i j y - c,
      (prodFun i j).contMDiff.sub contMDiff_const⟩ : C^∞⟮𝓡 2, SS; 𝓘(ℝ, ℝ), ℝ⟯) x =
    -6 * qFun i j x
  rw [laplacian_sub_const (I := 𝓡 2) g (prodFun i j) c
    ((prodFun i j).contMDiff.sub contMDiff_const) x]
  have hmul := Delta_mul (F := F) (H := H) hF hH x
  have hprod : (⟨F * H, hF.mul hH⟩ : C^∞⟮𝓡 2, SS; 𝓘(ℝ, ℝ), ℝ⟯) = prodFun i j := rfl
  rw [hprod] at hmul
  rw [hmul]
  have hF2 : ΔG (I := 𝓡 2) g (⟨F, hF⟩ : C^∞⟮𝓡 2, SS; 𝓘(ℝ, ℝ), ℝ⟯) x = -2 * F x :=
    laplacian_innerCoordFun (EuclideanSpace.single i (1 : ℝ)) x
  have hH2 : ΔG (I := 𝓡 2) g (⟨H, hH⟩ : C^∞⟮𝓡 2, SS; 𝓘(ℝ, ℝ), ℝ⟯) x = -2 * H x :=
    laplacian_innerCoordFun (EuclideanSpace.single j (1 : ℝ)) x
  rw [hF2, hH2]
  have hgrad : (roundMetric (E := Amb) (n := 2)).inner x
      (gradFun (I := 𝓡 2) (roundMetric (E := Amb) (n := 2)) F x)
      (gradFun (I := 𝓡 2) (roundMetric (E := Amb) (n := 2)) H x) =
      (if i = j then (1 : ℝ) else 0) - F x * H x := by
    simpa only [F, H, coordFun] using inner_grad_coord i j x
  rw [hgrad]
  have hqval : qFun i j x = F x * H x - c := rfl
  rw [hqval]
  change F x * (-2 * H x) + H x * (-2 * F x) +
      2 * ((if i = j then (1 : ℝ) else 0) - F x * H x) =
    -6 * (F x * H x - c)
  rw [show c = (if i = j then (1 / 3 : ℝ) else 0) from rfl]
  split_ifs <;> ring


/-- `Δ x_w = -x_w` on `S²(√2) = scaleMetric 2 roundMetric`. -/
lemma laplacian_innerCoordFun_scaled (w : Amb) (x : SS) :
    ΔG (I := 𝓡 2) (scaleMetric (I := 𝓡 2) 2 two_pos
      (roundMetric (E := Amb) (n := 2)))
      (innerCoordFun (E := Amb) (n := 2) w) x = -innerCoordFun (E := Amb) (n := 2) w x := by
  let g := roundMetric (E := Amb) (n := 2)
  let gs := scaleMetric (I := 𝓡 2) 2 two_pos g
  have hgrad : MDifferentiableAt (𝓡 2) (𝓡 2).tangent
      (fun y : SS => TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) y
        (gradientFun (I := 𝓡 2) g (fun p => innerCoordFun (E := Amb) (n := 2) w p) y)) x :=
    (gradFun_contMDiff_total (I := 𝓡 2) (g := g)
      (f := fun p => innerCoordFun (E := Amb) (n := 2) w p)
      (innerCoordFun (E := Amb) (n := 2) w).contMDiff).contMDiffAt.mdifferentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  change ΔG (I := 𝓡 2) gs
    (⟨fun p => innerCoordFun (E := Amb) (n := 2) w p,
      (innerCoordFun (E := Amb) (n := 2) w).contMDiff⟩ : C^∞⟮𝓡 2, SS; 𝓘(ℝ, ℝ), ℝ⟯) x =
    -innerCoordFun (E := Amb) (n := 2) w x
  rw [← laplacian_levi_eq (I := 𝓡 2) gs (innerCoordFun (E := Amb) (n := 2) w).contMDiff x]
  rw [show leviCivitaConnection (I := 𝓡 2) gs = leviCivitaConnection (I := 𝓡 2) g from
    lcConn_scaleMetric 2 two_pos g]
  rw [laplacian_scaleMetric (I := 𝓡 2) 2 two_pos
    (leviCivitaConnection (I := 𝓡 2) g) g hgrad]
  rw [laplacian_levi_eq (I := 𝓡 2) g (innerCoordFun (E := Amb) (n := 2) w).contMDiff x]
  change 2⁻¹ * ΔG (I := 𝓡 2) g (innerCoordFun (E := Amb) (n := 2) w) x =
    -innerCoordFun (E := Amb) (n := 2) w x
  rw [laplacian_innerCoordFun]
  ring

/-- `Δ q_ij = -3 q_ij` on `S²(√2)`. -/
lemma laplacian_qFun_scaled (i j : Fin 3) (x : SS) :
    ΔG (I := 𝓡 2) (scaleMetric (I := 𝓡 2) 2 two_pos
      (roundMetric (E := Amb) (n := 2))) (qFun i j) x = -3 * qFun i j x := by
  let g := roundMetric (E := Amb) (n := 2)
  let gs := scaleMetric (I := 𝓡 2) 2 two_pos g
  have hgrad : MDifferentiableAt (𝓡 2) (𝓡 2).tangent
      (fun y : SS => TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) y
        (gradientFun (I := 𝓡 2) g (⇑(qFun i j)) y)) x :=
    (gradFun_contMDiff_total (I := 𝓡 2) (g := g) (f := ⇑(qFun i j))
      (qFun i j).contMDiff).contMDiffAt.mdifferentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  change ΔG (I := 𝓡 2) gs
    (⟨fun p => qFun i j p, (qFun i j).contMDiff⟩ : C^∞⟮𝓡 2, SS; 𝓘(ℝ, ℝ), ℝ⟯) x =
    -3 * qFun i j x
  rw [← laplacian_levi_eq (I := 𝓡 2) gs (qFun i j).contMDiff x]
  rw [show leviCivitaConnection (I := 𝓡 2) gs = leviCivitaConnection (I := 𝓡 2) g from
    lcConn_scaleMetric 2 two_pos g]
  rw [laplacian_scaleMetric (I := 𝓡 2) 2 two_pos
    (leviCivitaConnection (I := 𝓡 2) g) g hgrad]
  rw [laplacian_levi_eq (I := 𝓡 2) g (qFun i j).contMDiff x]
  change 2⁻¹ * ΔG (I := 𝓡 2) g (qFun i j) x = -3 * qFun i j x
  rw [laplacian_qFun]
  ring


/-- The area of the unit round sphere is `4π`, matching `paper/generic-type-i.tex:1088`. -/
theorem volume_roundMetric :
    riemannianVolumeMeasure (I := 𝓡 2) (M := SS)
      (roundMetric (E := Amb) (n := 2)) univ = ENNReal.ofReal (4 * Real.pi) :=
  riemannianVolumeMeasure_roundMetric_sphere_univ_eq

/-- The real-valued area of the unit round sphere is `4π`. -/
theorem volume_roundMetric_real :
    (riemannianVolumeMeasure (I := 𝓡 2) (M := SS)
      (roundMetric (E := Amb) (n := 2))).real univ = 4 * Real.pi :=
  riemannianVolumeMeasure_roundMetric_sphere_univ_real_eq

/-- The area of `S²(√2)` is `8π`, matching `paper/generic-type-i.tex:1998`. -/
lemma volume_roundMetric_scaled :
    riemannianVolumeMeasure (I := 𝓡 2) (M := SS)
      (scaleMetric (I := 𝓡 2) 2 two_pos (roundMetric (E := Amb) (n := 2))) univ =
        ENNReal.ofReal (8 * Real.pi) := by
  let g := roundMetric (E := Amb) (n := 2)
  rw [volume_scale_apply (I := 𝓡 2) (M := SS) 2 two_pos g univ]
  rw [show Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 from finrank_euclideanSpace_fin]
  rw [riemannianVolumeMeasure_roundMetric_sphere_univ_eq]
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg 2) 2]
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2)]
  congr 1
  ring

/-- The real-valued area of `S²(√2)` is `8π`. -/
lemma volume_roundMetric_scaled_real :
    (riemannianVolumeMeasure (I := 𝓡 2) (M := SS)
      (scaleMetric (I := 𝓡 2) 2 two_pos (roundMetric (E := Amb) (n := 2)))).real univ =
        8 * Real.pi := by
  rw [Measure.real_def, volume_roundMetric_scaled, ENNReal.toReal_ofReal (by positivity)]


local instance : MeasurableSpace SS := borel SS
local instance : BorelSpace SS := ⟨rfl⟩

local notation "μ" => riemannianVolumeMeasure (I := 𝓡 2) (M := SS) (roundMetric (E := Amb) (n := 2))
local notation "μ2" => riemannianVolumeMeasure (I := 𝓡 2) (M := SS)
  (scaleMetric (I := 𝓡 2) 2 two_pos (roundMetric (E := Amb) (n := 2)))

private local instance : IsLocallyFiniteMeasure μ :=
  riemannianVolumeMeasure_isLocallyFiniteMeasure (roundMetric (E := Amb) (n := 2))

private local instance : IsLocallyFiniteMeasure μ2 :=
  riemannianVolumeMeasure_isLocallyFiniteMeasure
    (scaleMetric (I := 𝓡 2) 2 two_pos (roundMetric (E := Amb) (n := 2)))

private lemma measurePreserving_sphereDiffeo (e : Amb ≃ₗᵢ[ℝ] Amb) :
    MeasurePreserving (sphereDiffeo (n := 2) e) μ μ := by
  refine ⟨(sphereDiffeo (n := 2) e).contMDiff.continuous.measurable, ?_⟩
  have hmetric : ∀ (x : SS) (v w : TangentSpace (𝓡 2) x),
      (roundMetric (E := Amb) (n := 2)).inner x v w =
        (roundMetric (E := Amb) (n := 2)).inner (sphereDiffeo (n := 2) e x)
          (mfderiv (𝓡 2) (𝓡 2) (sphereDiffeo (n := 2) e) x v)
          (mfderiv (𝓡 2) (𝓡 2) (sphereDiffeo (n := 2) e) x w) := by
    intro x v w
    exact (roundInner_sphereDiffeo (n := 2) e x v w).symm
  rw [DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_map_of_injective_local_isometry
    (roundMetric (E := Amb) (n := 2)) (roundMetric (E := Amb) (n := 2))
    (sphereDiffeo (n := 2) e) (sphereDiffeo (n := 2) e).isLocalDiffeomorph
    (sphereDiffeo (n := 2) e).injective hmetric]
  rw [show Set.range (sphereDiffeo (n := 2) e : SS → SS) = Set.univ from
    (sphereDiffeo (n := 2) e).surjective.range_eq, Measure.restrict_univ]

private lemma integral_comp_sphereDiffeo (e : Amb ≃ₗᵢ[ℝ] Amb) (F : SS → ℝ) :
    ∫ x, F (sphereDiffeo (n := 2) e x) ∂μ = ∫ x, F x ∂μ := by
  have hme : MeasurableEmbedding (sphereDiffeo (n := 2) e : SS → SS) :=
    (sphereDiffeo (n := 2) e).toHomeomorph.measurableEmbedding
  calc
    ∫ x, F (sphereDiffeo (n := 2) e x) ∂μ =
        ∫ y, F y ∂Measure.map (sphereDiffeo (n := 2) e) μ :=
      (hme.integral_map F).symm
    _ = ∫ y, F y ∂μ := by rw [(measurePreserving_sphereDiffeo e).map_eq]

private lemma measurePreserving_sphereDiffeo_scaled (e : Amb ≃ₗᵢ[ℝ] Amb) :
    MeasurePreserving (sphereDiffeo (n := 2) e) μ2 μ2 := by
  let g2 := scaleMetric (I := 𝓡 2) 2 two_pos (roundMetric (E := Amb) (n := 2))
  change MeasurePreserving (sphereDiffeo (n := 2) e)
    (riemannianVolumeMeasure (I := 𝓡 2) (M := SS) g2)
    (riemannianVolumeMeasure (I := 𝓡 2) (M := SS) g2)
  refine ⟨(sphereDiffeo (n := 2) e).contMDiff.continuous.measurable, ?_⟩
  have hmetric : ∀ (x : SS) (v w : TangentSpace (𝓡 2) x),
      g2.inner x v w = g2.inner (sphereDiffeo (n := 2) e x)
        (mfderiv (𝓡 2) (𝓡 2) (sphereDiffeo (n := 2) e) x v)
        (mfderiv (𝓡 2) (𝓡 2) (sphereDiffeo (n := 2) e) x w) := by
    intro x v w
    rw [scaleMetric_inner, scaleMetric_inner]
    change 2 * roundInner (n := 2) x v w =
      2 * roundInner (n := 2) (sphereDiffeo (n := 2) e x)
        (mfderiv (𝓡 2) (𝓡 2) (sphereDiffeo (n := 2) e) x v)
        (mfderiv (𝓡 2) (𝓡 2) (sphereDiffeo (n := 2) e) x w)
    rw [roundInner_sphereDiffeo]
  rw [DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_map_of_injective_local_isometry
    g2 g2 (sphereDiffeo (n := 2) e) (sphereDiffeo (n := 2) e).isLocalDiffeomorph
    (sphereDiffeo (n := 2) e).injective hmetric]
  rw [show Set.range (sphereDiffeo (n := 2) e : SS → SS) = Set.univ from
    (sphereDiffeo (n := 2) e).surjective.range_eq, Measure.restrict_univ]

private lemma integral_comp_sphereDiffeo_scaled (e : Amb ≃ₗᵢ[ℝ] Amb) (F : SS → ℝ) :
    ∫ x, F (sphereDiffeo (n := 2) e x) ∂μ2 = ∫ x, F x ∂μ2 := by
  have hme : MeasurableEmbedding (sphereDiffeo (n := 2) e : SS → SS) :=
    (sphereDiffeo (n := 2) e).toHomeomorph.measurableEmbedding
  calc
    ∫ x, F (sphereDiffeo (n := 2) e x) ∂μ2 =
        ∫ y, F y ∂Measure.map (sphereDiffeo (n := 2) e) μ2 :=
      (hme.integral_map F).symm
    _ = ∫ y, F y ∂μ2 := by rw [(measurePreserving_sphereDiffeo_scaled e).map_eq]

private lemma sphereDiffeo_neg_apply (p : SS) :
    sphereDiffeo (n := 2) (LinearIsometryEquiv.neg ℝ) p = -p := by
  apply Subtype.ext
  rw [sphereDiffeo_coe]
  rfl

private lemma coordFun_neg (i : Fin 3) (p : SS) :
    coordFun i (-p) = -coordFun i p := by
  change innerCoordFun (E := Amb) (n := 2) (EuclideanSpace.single i (1 : ℝ)) (-p) =
    -innerCoordFun (E := Amb) (n := 2) (EuclideanSpace.single i (1 : ℝ)) p
  change ⟪EuclideanSpace.single i (1 : ℝ), (-p : Amb)⟫ =
    -⟪EuclideanSpace.single i (1 : ℝ), (p : Amb)⟫
  rw [inner_neg_right]

/-- `∫_{S²(1)} x_i dV = 0`, by antipodal symmetry. -/
lemma integral_coord_zero (i : Fin 3) :
    ∫ p, coordFun i p ∂μ = 0 := by
  have h := integral_comp_sphereDiffeo (LinearIsometryEquiv.neg ℝ) (fun p => coordFun i p)
  simp only [sphereDiffeo_neg_apply, coordFun_neg] at h
  rw [integral_neg] at h
  linarith


private noncomputable def signFlip (k : Fin 3) : Amb ≃ₗᵢ[ℝ] Amb :=
  LinearIsometryEquiv.piLpCongrRight 2
    (fun i : Fin 3 => if i = k then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

private lemma signFlip_apply_self (k : Fin 3) (x : Amb) : signFlip k x k = -x k := by
  simp [signFlip, LinearIsometryEquiv.piLpCongrRight_apply]

private lemma signFlip_apply_of_ne {k i : Fin 3} (hi : i ≠ k) (x : Amb) :
    signFlip k x i = x i := by
  simp [signFlip, LinearIsometryEquiv.piLpCongrRight_apply, hi]

private lemma coordFun_signFlip_self (k : Fin 3) (p : SS) :
    coordFun k (sphereDiffeo (n := 2) (signFlip k) p) = -coordFun k p := by
  change innerCoordFun (E := Amb) (n := 2) (EuclideanSpace.single k (1 : ℝ))
      (sphereDiffeo (n := 2) (signFlip k) p) =
    -innerCoordFun (E := Amb) (n := 2) (EuclideanSpace.single k (1 : ℝ)) p
  change ⟪EuclideanSpace.single k (1 : ℝ),
      (sphereDiffeo (n := 2) (signFlip k) p : Amb)⟫ =
    -⟪EuclideanSpace.single k (1 : ℝ), (p : Amb)⟫
  rw [sphereDiffeo_coe, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left,
    signFlip_apply_self]
  simp

private lemma coordFun_signFlip_of_ne {k i : Fin 3} (hi : i ≠ k) (p : SS) :
    coordFun i (sphereDiffeo (n := 2) (signFlip k) p) = coordFun i p := by
  change innerCoordFun (E := Amb) (n := 2) (EuclideanSpace.single i (1 : ℝ))
      (sphereDiffeo (n := 2) (signFlip k) p) =
    innerCoordFun (E := Amb) (n := 2) (EuclideanSpace.single i (1 : ℝ)) p
  change ⟪EuclideanSpace.single i (1 : ℝ),
      (sphereDiffeo (n := 2) (signFlip k) p : Amb)⟫ =
    ⟪EuclideanSpace.single i (1 : ℝ), (p : Amb)⟫
  rw [sphereDiffeo_coe, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left,
    signFlip_apply_of_ne hi]

private noncomputable def coordSwap (i j : Fin 3) : Amb ≃ₗᵢ[ℝ] Amb :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)

private lemma coordSwap_apply_self (i j : Fin 3) (x : Amb) : coordSwap i j x i = x j := by
  simp [coordSwap, LinearIsometryEquiv.piLpCongrLeft_apply]

private lemma coordSwap_apply_other (i j : Fin 3) (x : Amb) : coordSwap i j x j = x i := by
  simp [coordSwap, LinearIsometryEquiv.piLpCongrLeft_apply]

private lemma coordFun_swap_self (i j : Fin 3) (p : SS) :
    coordFun i (sphereDiffeo (n := 2) (coordSwap i j) p) = coordFun j p := by
  change innerCoordFun (E := Amb) (n := 2) (EuclideanSpace.single i (1 : ℝ))
      (sphereDiffeo (n := 2) (coordSwap i j) p) =
    innerCoordFun (E := Amb) (n := 2) (EuclideanSpace.single j (1 : ℝ)) p
  change ⟪EuclideanSpace.single i (1 : ℝ),
      (sphereDiffeo (n := 2) (coordSwap i j) p : Amb)⟫ =
    ⟪EuclideanSpace.single j (1 : ℝ), (p : Amb)⟫
  rw [sphereDiffeo_coe, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left,
    coordSwap_apply_self]

private lemma coordFun_swap_other (i j : Fin 3) (p : SS) :
    coordFun j (sphereDiffeo (n := 2) (coordSwap i j) p) = coordFun i p := by
  change innerCoordFun (E := Amb) (n := 2) (EuclideanSpace.single j (1 : ℝ))
      (sphereDiffeo (n := 2) (coordSwap i j) p) =
    innerCoordFun (E := Amb) (n := 2) (EuclideanSpace.single i (1 : ℝ)) p
  change ⟪EuclideanSpace.single j (1 : ℝ),
      (sphereDiffeo (n := 2) (coordSwap i j) p : Amb)⟫ =
    ⟪EuclideanSpace.single i (1 : ℝ), (p : Amb)⟫
  rw [sphereDiffeo_coe, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left,
    coordSwap_apply_other]

private lemma integral_coord_mul_eq_zero_of_ne {i j : Fin 3} (hij : i ≠ j) :
    ∫ p, coordFun i p * coordFun j p ∂μ = 0 := by
  have h := integral_comp_sphereDiffeo (signFlip i)
    (fun p => coordFun i p * coordFun j p)
  simp only [coordFun_signFlip_self i,
    coordFun_signFlip_of_ne (k := i) (i := j) (Ne.symm hij)] at h
  rw [show (fun x : SS => -(coordFun i) x * (coordFun j) x) =
      fun x => -(coordFun i x * coordFun j x) from by funext x; ring] at h
  rw [integral_neg] at h
  linarith

private lemma integral_coord_sq_eq (i j : Fin 3) :
    ∫ p, coordFun i p ^ 2 ∂μ = ∫ p, coordFun j p ^ 2 ∂μ := by
  by_cases hij : i = j
  · subst j; rfl
  · have h := integral_comp_sphereDiffeo (coordSwap i j)
      (fun p => coordFun i p ^ 2)
    simp only [coordFun_swap_self i j] at h
    exact h.symm


/-- Evaluation of a coordinate function. -/
lemma coordFun_apply (i : Fin 3) (p : SS) : coordFun i p = (p : Amb) i := by
  change innerCoordFun (E := Amb) (n := 2) (EuclideanSpace.single i (1 : ℝ)) p = (p : Amb) i
  change ⟪EuclideanSpace.single i (1 : ℝ), (p : Amb)⟫ = (p : Amb) i
  rw [EuclideanSpace.inner_single_left]
  simp

private lemma integral_coord_sq_sum :
    ∑ i : Fin 3, ∫ p, coordFun i p ^ 2 ∂μ = 4 * Real.pi := by
  have hint : ∀ i : Fin 3, Integrable (fun p : SS => coordFun i p ^ 2) μ := by
    intro i
    exact Continuous.integrable_of_hasCompactSupport
      ((coordFun i).contMDiff.continuous.pow 2) (HasCompactSupport.of_compactSpace _)
  rw [← integral_finsetSum (Finset.univ)
    (f := fun i p => coordFun i p ^ 2) (fun i _ => hint i)]
  have hpoint : ∀ p : SS, ∑ i : Fin 3, coordFun i p ^ 2 = (1 : ℝ) := by
    intro p
    simp only [coordFun_apply]
    rw [← EuclideanSpace.real_norm_sq_eq (p : Amb), norm_eq_of_mem_sphere]
    norm_num
  rw [show (fun p : SS => ∑ i : Fin 3, coordFun i p ^ 2) = fun _ => (1 : ℝ) from
    funext hpoint]
  rw [integral_const, riemannianVolumeMeasure_roundMetric_sphere_univ_real_eq]
  norm_num

/-- `∫_{S²(1)} x_i² dV = 4π/3`. -/
lemma integral_coord_sq (i : Fin 3) :
    ∫ p, coordFun i p ^ 2 ∂μ = 4 * Real.pi / 3 := by
  have hsum := integral_coord_sq_sum
  have hconst : ∀ j : Fin 3, ∫ p, coordFun j p ^ 2 ∂μ =
      ∫ p, coordFun i p ^ 2 ∂μ := fun j => integral_coord_sq_eq j i
  have h3 : (∑ j : Fin 3, ∫ p, coordFun j p ^ 2 ∂μ) =
      3 * ∫ p, coordFun i p ^ 2 ∂μ := by
    calc
      (∑ j : Fin 3, ∫ p, coordFun j p ^ 2 ∂μ) =
          ∑ _j : Fin 3, ∫ p, coordFun i p ^ 2 ∂μ := by
        apply Finset.sum_congr rfl
        intro j _
        exact hconst j
      _ = 3 * ∫ p, coordFun i p ^ 2 ∂μ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
  rw [h3] at hsum
  linarith

/-- `∫_{S²(1)} x_i x_j dV = (4π/3) δ_ij`. -/
lemma integral_coord_mul (i j : Fin 3) :
    ∫ p, coordFun i p * coordFun j p ∂μ =
      (4 * Real.pi / 3) * (if i = j then (1 : ℝ) else 0) := by
  by_cases hij : i = j
  · subst j
    rw [show (fun p : SS => coordFun i p * coordFun i p) =
        fun p => coordFun i p ^ 2 from by funext p; ring]
    rw [integral_coord_sq]
    simp
  · rw [integral_coord_mul_eq_zero_of_ne hij]
    simp [hij]

private lemma volume_scaled_eq_smul : μ2 = (2 : ℝ≥0∞) • μ := by
  let g := roundMetric (E := Amb) (n := 2)
  rw [volume_scaleMetric (I := 𝓡 2) (M := SS) 2 two_pos g]
  rw [show Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 from finrank_euclideanSpace_fin]
  rw [show ENNReal.ofReal (Real.sqrt 2) ^ 2 = (2 : ℝ≥0∞) by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg 2) 2, Real.sq_sqrt (by norm_num)]
    norm_num]

private lemma integral_scaled_eq_two_mul (F : SS → ℝ) :
    ∫ p, F p ∂μ2 = 2 * ∫ p, F p ∂μ := by
  rw [volume_scaled_eq_smul, integral_smul_measure]
  norm_num

/-- `∫_{S²(√2)} x_i x_j dV = (8π/3) δ_ij`. -/
lemma integral_coord_mul_scaled (i j : Fin 3) :
    ∫ p, coordFun i p * coordFun j p ∂μ2 =
      (8 * Real.pi / 3) * (if i = j then (1 : ℝ) else 0) := by
  rw [integral_scaled_eq_two_mul, integral_coord_mul]
  ring


/-- Evaluation of the quadratic harmonic. -/
lemma qFun_apply (i j : Fin 3) (p : SS) :
    qFun i j p = coordFun i p * coordFun j p -
      (if i = j then (1 / 3 : ℝ) else 0) := rfl

private lemma qFun_neg (i j : Fin 3) (p : SS) : qFun i j (-p) = qFun i j p := by
  rw [qFun_apply, qFun_apply, coordFun_neg, coordFun_neg]
  ring

private lemma integrable_coord_mul (i j : Fin 3) :
    Integrable (fun p : SS => coordFun i p * coordFun j p) μ := by
  exact Continuous.integrable_of_hasCompactSupport
    (((coordFun i).contMDiff.continuous).mul ((coordFun j).contMDiff.continuous))
    (HasCompactSupport.of_compactSpace _)

/-- `∫_{S²(1)} q_ij dV = 0`. -/
lemma integral_qFun (i j : Fin 3) :
    ∫ p, qFun i j p ∂μ = 0 := by
  have hq : (fun p : SS => qFun i j p) =
      fun p => coordFun i p * coordFun j p -
        (if i = j then (1 / 3 : ℝ) else 0) := by
    funext p
    exact qFun_apply i j p
  rw [hq]
  rw [integral_sub (integrable_coord_mul i j) (integrable_const _)]
  rw [integral_coord_mul, integral_const,
    riemannianVolumeMeasure_roundMetric_sphere_univ_real_eq]
  split_ifs <;> ring

/-- `∫_{S²(1)} q_ij x_k dV = 0`, by antipodal oddness. -/
lemma integral_qFun_mul_coord (i j k : Fin 3) :
    ∫ p, qFun i j p * coordFun k p ∂μ = 0 := by
  have h := integral_comp_sphereDiffeo (LinearIsometryEquiv.neg ℝ)
    (fun p => qFun i j p * coordFun k p)
  simp only [sphereDiffeo_neg_apply, qFun_neg, coordFun_neg] at h
  rw [show (fun x : SS => qFun i j x * -(coordFun k) x) =
      fun x => -(qFun i j x * coordFun k x) from by funext x; ring] at h
  rw [integral_neg] at h
  linarith

/-- `∫_{S²(√2)} q_ij dV = 0`. -/
lemma integral_qFun_scaled (i j : Fin 3) :
    ∫ p, qFun i j p ∂μ2 = 0 := by
  rw [integral_scaled_eq_two_mul, integral_qFun]
  ring

/-- `∫_{S²(√2)} q_ij x_k dV = 0`. -/
lemma integral_qFun_mul_coord_scaled (i j k : Fin 3) :
    ∫ p, qFun i j p * coordFun k p ∂μ2 = 0 := by
  rw [integral_scaled_eq_two_mul, integral_qFun_mul_coord]
  ring


private lemma integral_sq_pos_of_ne_zero {f : SS → ℝ}
    (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f) (hne : f ≠ 0) :
    0 < ∫ x, f x * f x ∂μ := by
  let _ : (riemannianVolumeMeasure (I := 𝓡 2) (M := SS)
      (roundMetric (E := Amb) (n := 2))).IsOpenPosMeasure :=
    riemannianVolumeMeasure_isOpenPosMeasure (roundMetric (E := Amb) (n := 2))
  have hcont : Continuous (fun x : SS => f x * f x) :=
    hf.continuous.mul hf.continuous
  have hnonneg : ∀ x : SS, 0 ≤ f x * f x := fun x => mul_self_nonneg (f x)
  have hnz : ∃ x : SS, f x * f x ≠ 0 := by
    by_contra h
    apply hne
    funext x
    have hx : f x * f x = 0 := by
      by_contra hx
      exact h ⟨x, hx⟩
    exact (mul_self_eq_zero.mp hx)
  obtain ⟨x₀, hx₀⟩ := hnz
  exact Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    hcont (HasCompactSupport.of_compactSpace _) hnonneg hx₀

private lemma lichnerowicz_round_two_sphere {f : SS → ℝ}
    (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f) {lam : ℝ} (hlam : 0 < lam)
    (heig : ∀ x : SS, ΔG (I := 𝓡 2) (roundMetric (E := Amb) (n := 2))
      (⟨f, hf⟩ : C^∞⟮𝓡 2, SS; 𝓘(ℝ, ℝ), ℝ⟯) x = -lam * f x)
    (hpos : 0 < ∫ x, f x * f x ∂μ) :
    2 ≤ lam := by
  let g := roundMetric (E := Amb) (n := 2)
  have h := lichnerowicz_eigenvalue_ge_dim_mul_curvature_of_closed
    (I := 𝓡 2) (M := SS) (g := g) (K := 1)
    (by simp) (by norm_num) hf hlam heig ?_ hpos
  · simpa [g] using h
  · intro x X
    rw [show Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 from finrank_euclideanSpace_fin]
    rw [ricciTensor_roundSphere (E := Amb) (n := 2) x X X]
    norm_num
    change ((roundMetric (E := Amb) (n := 2)).inner x) X X ≤ ‖(dIncl (n := 2) x) X‖ ^ 2
    rw [roundMetric_inner, real_inner_self_eq_norm_sq]

private lemma lichnerowicz_round_two_sphere_scaled {f : SS → ℝ}
    (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f) {lam : ℝ} (hlam : 0 < lam)
    (heig : ∀ x : SS, ΔG (I := 𝓡 2)
      (scaleMetric (I := 𝓡 2) 2 two_pos (roundMetric (E := Amb) (n := 2)))
      (⟨f, hf⟩ : C^∞⟮𝓡 2, SS; 𝓘(ℝ, ℝ), ℝ⟯) x = -lam * f x)
    (hpos : 0 < ∫ x, f x * f x ∂μ2) :
    1 ≤ lam := by
  let g := scaleMetric (I := 𝓡 2) 2 two_pos (roundMetric (E := Amb) (n := 2))
  have h := lichnerowicz_eigenvalue_ge_dim_mul_curvature_of_closed
    (I := 𝓡 2) (M := SS) (g := g) (K := 1 / 2)
    (by simp) (by norm_num) hf hlam heig ?_ hpos
  · have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 :=
      finrank_euclideanSpace_fin
    rw [hdim] at h
    norm_num at h
    exact h
  · intro x X
    rw [show Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 from finrank_euclideanSpace_fin]
    rw [ricciTensor_scaledRoundSphere (E := Amb) (n := 2) 2 two_pos x X X]
    rw [scaleMetric_inner]
    norm_num


/-- The coordinate `x_i` has eigenvalue `2` on `S²(1)`. -/
lemma coordFun_eigenvalue (i : Fin 3) (x : SS) :
    ΔG (I := 𝓡 2) (roundMetric (E := Amb) (n := 2)) (coordFun i) x =
      -2 * coordFun i x := by
  simpa only [coordFun] using
    laplacian_innerCoordFun (EuclideanSpace.single i (1 : ℝ)) x

/-- The coordinate `x_i` has eigenvalue `1` on `S²(√2)`. -/
lemma coordFun_eigenvalue_scaled (i : Fin 3) (x : SS) :
    ΔG (I := 𝓡 2) (scaleMetric (I := 𝓡 2) 2 two_pos
      (roundMetric (E := Amb) (n := 2))) (coordFun i) x =
      -1 * coordFun i x := by
  simpa only [coordFun, neg_one_mul] using
    laplacian_innerCoordFun_scaled (EuclideanSpace.single i (1 : ℝ)) x

private lemma integral_sq_pos_of_ne_zero_scaled {f : SS → ℝ}
    (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f) (hne : f ≠ 0) :
    0 < ∫ x, f x * f x ∂μ2 := by
  rw [integral_scaled_eq_two_mul]
  have h := integral_sq_pos_of_ne_zero hf hne
  linarith

/-- Every nonzero smooth eigenfunction on `S²(1)` has eigenvalue at least `2`. -/
theorem spectral_gap_round_two_sphere {f : SS → ℝ}
    (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f) {lam : ℝ} (hlam : 0 < lam)
    (heig : ∀ x : SS, ΔG (I := 𝓡 2) (roundMetric (E := Amb) (n := 2))
      (⟨f, hf⟩ : C^∞⟮𝓡 2, SS; 𝓘(ℝ, ℝ), ℝ⟯) x = -lam * f x)
    (hne : f ≠ 0) :
    2 ≤ lam :=
  lichnerowicz_round_two_sphere hf hlam heig (integral_sq_pos_of_ne_zero hf hne)

/-- Every nonzero smooth eigenfunction on `S²(√2)` has eigenvalue at least `1`. -/
theorem spectral_gap_round_two_sphere_scaled {f : SS → ℝ}
    (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f) {lam : ℝ} (hlam : 0 < lam)
    (heig : ∀ x : SS, ΔG (I := 𝓡 2)
      (scaleMetric (I := 𝓡 2) 2 two_pos (roundMetric (E := Amb) (n := 2)))
      (⟨f, hf⟩ : C^∞⟮𝓡 2, SS; 𝓘(ℝ, ℝ), ℝ⟯) x = -lam * f x)
    (hne : f ≠ 0) :
    1 ≤ lam :=
  lichnerowicz_round_two_sphere_scaled hf hlam heig
    (integral_sq_pos_of_ne_zero_scaled hf hne)

/-- Green's first identity for an eigenfunction on `S²(1)`: `∫ |∇f|² = λ ∫ f²`. -/
theorem integral_grad_sq_eq_lambda_mul_integral_sq
    (f : C^∞⟮𝓡 2, SS; 𝓘(ℝ, ℝ), ℝ⟯) {lam : ℝ}
    (heig : ∀ x : SS, ΔG (I := 𝓡 2) (roundMetric (E := Amb) (n := 2)) f x =
      -lam * f x) :
    ∫ x, (roundMetric (E := Amb) (n := 2)).inner x
        (gradG (I := 𝓡 2) (roundMetric (E := Amb) (n := 2)) f x)
        (gradG (I := 𝓡 2) (roundMetric (E := Amb) (n := 2)) f x)
        ∂(riemannianVolumeMeasure (I := 𝓡 2) (M := SS)
          (roundMetric (E := Amb) (n := 2))) =
      lam * ∫ x, f x * f x
        ∂(riemannianVolumeMeasure (I := 𝓡 2) (M := SS)
          (roundMetric (E := Amb) (n := 2))) := by
  let g := roundMetric (E := Amb) (n := 2)
  let nu := riemannianVolumeMeasure (I := 𝓡 2) (M := SS) g
  change (∫ x, g.inner x (gradG (I := 𝓡 2) g f x) (gradG (I := 𝓡 2) g f x) ∂nu) =
    lam * ∫ x, f x * f x ∂nu
  have hgreen : (∫ x, g.inner x (gradG (I := 𝓡 2) g f x)
      (gradG (I := 𝓡 2) g f x) ∂nu) =
      -∫ x, f x * ΔG (I := 𝓡 2) g f x ∂nu := by
    exact green_first_integral_inner_grad_eq_neg_integral_smul_laplacian
      (I := 𝓡 2) (M := SS) (g := g) f.contMDiff f.contMDiff
      (HasCompactSupport.of_compactSpace _)
  calc
    (∫ x, g.inner x (gradG (I := 𝓡 2) g f x)
        (gradG (I := 𝓡 2) g f x) ∂nu) =
        -∫ x, f x * ΔG (I := 𝓡 2) g f x ∂nu := hgreen
    _ = -∫ x, f x * (-lam * f x) ∂nu := by
      congr 1
      apply integral_congr_ae
      filter_upwards with x
      rw [heig x]
    _ = lam * ∫ x, f x * f x ∂nu := by
      rw [show (fun x : SS => f x * (-lam * f x)) =
          fun x => -lam * (f x * f x) from by funext x; ring]
      rw [integral_const_mul]
      ring

/-- For an eigenfunction on `S²(1)`, `∫ |Δf|² = λ ∫ |∇f|²`. -/
theorem integral_laplacian_sq_eq_lambda_mul_integral_grad_sq
    (f : C^∞⟮𝓡 2, SS; 𝓘(ℝ, ℝ), ℝ⟯) {lam : ℝ}
    (heig : ∀ x : SS, ΔG (I := 𝓡 2) (roundMetric (E := Amb) (n := 2)) f x =
      -lam * f x) :
    ∫ x, (ΔG (I := 𝓡 2) (roundMetric (E := Amb) (n := 2)) f x) ^ 2
        ∂(riemannianVolumeMeasure (I := 𝓡 2) (M := SS)
          (roundMetric (E := Amb) (n := 2))) =
      lam * ∫ x, (roundMetric (E := Amb) (n := 2)).inner x
        (gradG (I := 𝓡 2) (roundMetric (E := Amb) (n := 2)) f x)
        (gradG (I := 𝓡 2) (roundMetric (E := Amb) (n := 2)) f x)
        ∂(riemannianVolumeMeasure (I := 𝓡 2) (M := SS)
          (roundMetric (E := Amb) (n := 2))) := by
  let g := roundMetric (E := Amb) (n := 2)
  let nu := riemannianVolumeMeasure (I := 𝓡 2) (M := SS) g
  change (∫ x, (ΔG (I := 𝓡 2) g f x) ^ 2 ∂nu) =
    lam * ∫ x, g.inner x (gradG (I := 𝓡 2) g f x) (gradG (I := 𝓡 2) g f x) ∂nu
  have hgrad := integral_grad_sq_eq_lambda_mul_integral_sq (f := f) heig
  have hpoint : (fun x : SS => (ΔG (I := 𝓡 2) g f x) ^ 2) =
      fun x => lam * lam * (f x * f x) := by
    funext x
    rw [heig x]
    ring
  rw [hpoint, integral_const_mul]
  change lam * lam * (∫ x, f x * f x ∂nu) = lam * _
  rw [hgrad]
  ring

/-- The integrated Bochner fallback on `S²(1)`: `∫ |Δf|² ≥ 2 ∫ |∇f|²`. -/
theorem integral_laplacian_sq_ge_two_mul_integral_grad_sq
    (f : C^∞⟮𝓡 2, SS; 𝓘(ℝ, ℝ), ℝ⟯) {lam : ℝ} (hlam : 0 < lam)
    (heig : ∀ x : SS, ΔG (I := 𝓡 2) (roundMetric (E := Amb) (n := 2)) f x =
      -lam * f x)
    (hne : (⇑f : SS → ℝ) ≠ 0) :
    2 * (∫ x, (roundMetric (E := Amb) (n := 2)).inner x
        (gradG (I := 𝓡 2) (roundMetric (E := Amb) (n := 2)) f x)
        (gradG (I := 𝓡 2) (roundMetric (E := Amb) (n := 2)) f x)
        ∂(riemannianVolumeMeasure (I := 𝓡 2) (M := SS)
          (roundMetric (E := Amb) (n := 2)))) ≤
      ∫ x, (ΔG (I := 𝓡 2) (roundMetric (E := Amb) (n := 2)) f x) ^ 2
        ∂(riemannianVolumeMeasure (I := 𝓡 2) (M := SS)
          (roundMetric (E := Amb) (n := 2))) := by
  let g := roundMetric (E := Amb) (n := 2)
  let nu := riemannianVolumeMeasure (I := 𝓡 2) (M := SS) g
  change 2 * (∫ x, g.inner x (gradG (I := 𝓡 2) g f x)
      (gradG (I := 𝓡 2) g f x) ∂nu) ≤ ∫ x, (ΔG (I := 𝓡 2) g f x) ^ 2 ∂nu
  have hlam2 : 2 ≤ lam :=
    spectral_gap_round_two_sphere (f := ⇑f) f.contMDiff hlam heig hne
  have hgrad_eq := integral_grad_sq_eq_lambda_mul_integral_sq (f := f) heig
  have hlap_eq := integral_laplacian_sq_eq_lambda_mul_integral_grad_sq (f := f) heig
  have hgrad_nonneg : 0 ≤ ∫ x, g.inner x (gradG (I := 𝓡 2) g f x)
      (gradG (I := 𝓡 2) g f x) ∂nu := by
    apply integral_nonneg
    intro x
    exact metric_inner_self_nonneg g x _
  calc
    2 * (∫ x, g.inner x (gradG (I := 𝓡 2) g f x)
        (gradG (I := 𝓡 2) g f x) ∂nu) ≤
        lam * (∫ x, g.inner x (gradG (I := 𝓡 2) g f x)
          (gradG (I := 𝓡 2) g f x) ∂nu) :=
      mul_le_mul_of_nonneg_right hlam2 hgrad_nonneg
    _ = ∫ x, (ΔG (I := 𝓡 2) g f x) ^ 2 ∂nu := hlap_eq.symm


local notation "g2" => scaleMetric (I := 𝓡 2) 2 two_pos
  (roundMetric (E := Amb) (n := 2))
local notation "μg2" => riemannianVolumeMeasure (I := 𝓡 2) (M := SS) g2

/-- Green's first identity for an eigenfunction on `S²(√2)`: `∫ |∇f|² = λ ∫ f²`. -/
theorem integral_grad_sq_eq_lambda_mul_integral_sq_scaled
    (f : C^∞⟮𝓡 2, SS; 𝓘(ℝ, ℝ), ℝ⟯) {lam : ℝ}
    (heig : ∀ x : SS, ΔG (I := 𝓡 2) g2 f x = -lam * f x) :
    ∫ x, (g2).inner x (gradG (I := 𝓡 2) g2 f x)
        (gradG (I := 𝓡 2) g2 f x) ∂μg2 =
      lam * ∫ x, f x * f x ∂μg2 := by
  let g := g2
  let nu := μg2
  change (∫ x, g.inner x (gradG (I := 𝓡 2) g f x) (gradG (I := 𝓡 2) g f x) ∂nu) =
    lam * ∫ x, f x * f x ∂nu
  have hgreen : (∫ x, g.inner x (gradG (I := 𝓡 2) g f x)
      (gradG (I := 𝓡 2) g f x) ∂nu) =
      -∫ x, f x * ΔG (I := 𝓡 2) g f x ∂nu := by
    exact green_first_integral_inner_grad_eq_neg_integral_smul_laplacian
      (I := 𝓡 2) (M := SS) (g := g) f.contMDiff f.contMDiff
      (HasCompactSupport.of_compactSpace _)
  calc
    (∫ x, g.inner x (gradG (I := 𝓡 2) g f x)
        (gradG (I := 𝓡 2) g f x) ∂nu) =
        -∫ x, f x * ΔG (I := 𝓡 2) g f x ∂nu := hgreen
    _ = -∫ x, f x * (-lam * f x) ∂nu := by
      congr 1
      apply integral_congr_ae
      filter_upwards with x
      rw [heig x]
    _ = lam * ∫ x, f x * f x ∂nu := by
      rw [show (fun x : SS => f x * (-lam * f x)) =
          fun x => -lam * (f x * f x) from by funext x; ring]
      rw [integral_const_mul]
      ring

/-- For an eigenfunction on `S²(√2)`, `∫ |Δf|² = λ ∫ |∇f|²`. -/
theorem integral_laplacian_sq_eq_lambda_mul_integral_grad_sq_scaled
    (f : C^∞⟮𝓡 2, SS; 𝓘(ℝ, ℝ), ℝ⟯) {lam : ℝ}
    (heig : ∀ x : SS, ΔG (I := 𝓡 2) g2 f x = -lam * f x) :
    ∫ x, (ΔG (I := 𝓡 2) g2 f x) ^ 2 ∂μg2 =
      lam * ∫ x, (g2).inner x (gradG (I := 𝓡 2) g2 f x)
        (gradG (I := 𝓡 2) g2 f x) ∂μg2 := by
  let g := g2
  let nu := μg2
  change (∫ x, (ΔG (I := 𝓡 2) g f x) ^ 2 ∂nu) =
    lam * ∫ x, g.inner x (gradG (I := 𝓡 2) g f x) (gradG (I := 𝓡 2) g f x) ∂nu
  have hgrad := integral_grad_sq_eq_lambda_mul_integral_sq_scaled (f := f) heig
  have hpoint : (fun x : SS => (ΔG (I := 𝓡 2) g f x) ^ 2) =
      fun x => lam * lam * (f x * f x) := by
    funext x
    rw [heig x]
    ring
  rw [hpoint, integral_const_mul]
  change lam * lam * (∫ x, f x * f x ∂nu) = lam * _
  rw [hgrad]
  ring

/-- The integrated Bochner fallback on `S²(√2)`: `∫ |Δf|² ≥ 1 · ∫ |∇f|²`. -/
theorem integral_laplacian_sq_ge_mul_integral_grad_sq_scaled
    (f : C^∞⟮𝓡 2, SS; 𝓘(ℝ, ℝ), ℝ⟯) {lam : ℝ} (hlam : 0 < lam)
    (heig : ∀ x : SS, ΔG (I := 𝓡 2) g2 f x = -lam * f x)
    (hne : (⇑f : SS → ℝ) ≠ 0) :
    1 * (∫ x, (g2).inner x (gradG (I := 𝓡 2) g2 f x)
        (gradG (I := 𝓡 2) g2 f x) ∂μg2) ≤
      ∫ x, (ΔG (I := 𝓡 2) g2 f x) ^ 2 ∂μg2 := by
  let g := g2
  let nu := μg2
  change 1 * (∫ x, g.inner x (gradG (I := 𝓡 2) g f x)
      (gradG (I := 𝓡 2) g f x) ∂nu) ≤ ∫ x, (ΔG (I := 𝓡 2) g f x) ^ 2 ∂nu
  have hlam1 : 1 ≤ lam :=
    spectral_gap_round_two_sphere_scaled (f := ⇑f) f.contMDiff hlam heig hne
  have hgrad_eq := integral_grad_sq_eq_lambda_mul_integral_sq_scaled (f := f) heig
  have hlap_eq := integral_laplacian_sq_eq_lambda_mul_integral_grad_sq_scaled (f := f) heig
  have hgrad_nonneg : 0 ≤ ∫ x, g.inner x (gradG (I := 𝓡 2) g f x)
      (gradG (I := 𝓡 2) g f x) ∂nu := by
    apply integral_nonneg
    intro x
    exact metric_inner_self_nonneg g x _
  calc
    1 * (∫ x, g.inner x (gradG (I := 𝓡 2) g f x)
        (gradG (I := 𝓡 2) g f x) ∂nu) ≤
        lam * (∫ x, g.inner x (gradG (I := 𝓡 2) g f x)
          (gradG (I := 𝓡 2) g f x) ∂nu) :=
      mul_le_mul_of_nonneg_right hlam1 hgrad_nonneg
    _ = ∫ x, (ΔG (I := 𝓡 2) g f x) ^ 2 ∂nu := hlap_eq.symm

end DifferentialGeometry.Geometry.Sphere
