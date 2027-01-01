module

public import GenericTypeI.Statements.Section06
public import DifferentialGeometry.Geometry.Exponential.Defs

/-!
# Section 6: collar, drift, Karcher smoothing and the divergence gauge

This file audits the five Section 6 statements of
`paper/generic-type-i.tex` (lines 2131--2566) against
`GenericTypeI/Statements/Section06.lean`, records the encoding defects that
matter for a proof, and proves the algebraic and order-theoretic cores that
are available without new infinite-dimensional elliptic or
geodesic-convexity theory.  The analytic inputs that are absent from
Mathlib and DGprod are isolated as explicit `Prop` hypotheses; no proof
placeholders or new assumptions are used.

The main unconditional contents are:

* the potential reconstruction `f = c + b^2/4` from `b = 2 sqrt (f-c)` on a
  band with `b > 0` (the first conclusion of `lem:level-collar-metric`);
* nonnegativity of the energy, gradient, divergence and weighted norms used
  in the five statements;
* the identity case of the pulled-back metric defect.

The conditional reductions are named `..._of_core` and state exactly which
missing analytic theorem is assumed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped ENNReal Topology BigOperators Manifold ContDiff

namespace GenericTypeI

universe u

/-! ## Elementary consequences of the cylinder parametrization -/

/-- If `b = 2 sqrt (f-c)` and `b` is positive at a point, then the potential
is reconstructed from `b`: `f = c + b^2/4`.  This is the pointwise algebraic
content of the potential identity in `lem:level-collar-metric`. -/
lemma potential_eq_of_b_eq_sqrt {M : Type*} {f b : M → ℝ} {c : ℝ} {x : M}
    (h : b x = 2 * Real.sqrt (f x - c)) (hb : 0 < b x) :
    f x = c + b x ^ 2 / 4 := by
  have hsqrt : Real.sqrt (f x - c) = b x / 2 := by linarith
  have hpos : 0 < f x - c := by
    rw [← Real.sqrt_pos]
    rw [hsqrt]
    linarith
  have hsq : b x ^ 2 = 4 * (f x - c) := by
    calc
      b x ^ 2 = (2 * Real.sqrt (f x - c)) ^ 2 := by rw [h]
      _ = 4 * (Real.sqrt (f x - c)) ^ 2 := by ring
      _ = 4 * (f x - c) := by rw [Real.sq_sqrt (le_of_lt hpos)]
  linarith

/-- The potential identity on a band parametrized by `Phi`, assuming only the
band-local relation `b = 2 sqrt (f-c)` and positivity of `b` on the band. -/
lemma potential_eq_on_band {M : Type*} {f b : M → ℝ} {c L D d : ℝ}
    (hbf : ∀ x : M, b x = 2 * Real.sqrt (f x - c))
    (Phi : CylinderCover → M)
    (hPhi : ∀ z : CylinderCover, L ≤ z.2 → z.2 ≤ L + D - d → b (Phi z) = z.2)
    (hL : 0 < L) :
    ∀ z : CylinderCover, L ≤ z.2 → z.2 ≤ L + D - d →
      f (Phi z) = c + z.2 ^ 2 / 4 := by
  intro z hz1 hz2
  have hb : 0 < b (Phi z) := by
    rw [hPhi z hz1 hz2]
    linarith
  have hres := potential_eq_of_b_eq_sqrt (hbf (Phi z)) hb
  rw [hPhi z hz1 hz2] at hres
  exact hres

/-! ## Nonnegativity of the geometric quantities -/

lemma normGrad_nonneg {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold Sec05RestI3 ∞ M] (g : SmoothRiemannianMetric Sec05RestI3 M)
    (b : M → ℝ) (x : M) : 0 ≤ normGrad g b x :=
  Real.sqrt_nonneg _

lemma normNablaRic_nonneg {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold Sec05RestI3 ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric Sec05RestI3 M)
    (x : M) : 0 ≤ normNablaRic g x :=
  Real.sqrt_nonneg _

lemma normRm_nonneg {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold Sec05RestI3 ∞ M] (g : SmoothRiemannianMetric Sec05RestI3 M)
    (x : M) : 0 ≤ normRm g x :=
  Real.sqrt_nonneg _

lemma scalarJetNormAtM_nonneg {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold Sec05RestI3 ∞ M] (k : ℕ) (f : M → ℝ) (x : M) :
    0 ≤ scalarJetNormAtM k f x := by
  unfold scalarJetNormAtM
  exact Real.sSup_nonneg (by
    rintro _ ⟨r, _, rfl⟩
    exact norm_nonneg _)

lemma tensor02JetNorm_nonneg {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold Sec05RestI3 ∞ M]
    (A : ∀ x : M, Tensor0SBundle.Tensor0SSpace 2 Sec05RestI3 x)
    (j : ℕ) (x : M) : 0 ≤ tensor02JetNorm A j x := by
  unfold tensor02JetNorm
  exact Real.sSup_nonneg (by
    rintro _ ⟨i, j', rfl⟩
    exact scalarJetNormAtM_nonneg j _ x)

lemma normSolitonDefectJet_nonneg {M : Type*} [TopologicalSpace M]
    [ChartedSpace E3 M] [IsManifold Sec05RestI3 ∞ M]
    (g : SmoothRiemannianMetric Sec05RestI3 M) (f : M → ℝ) (j : ℕ) (x : M) :
    0 ≤ normSolitonDefectJet g f j x := by
  unfold normSolitonDefectJet
  exact tensor02JetNorm_nonneg _ j x

lemma boundaryNablaRic_nonneg {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold Sec05RestI3 ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric Sec05RestI3 M) (b : M → ℝ) (L : ℝ) :
    0 ≤ boundaryNablaRic g b L := by
  unfold boundaryNablaRic
  exact Real.sSup_nonneg (by
    rintro _ ⟨x, _, rfl⟩
    exact normNablaRic_nonneg g x)

lemma karcherEnergy_nonneg (G : SmoothRiemannianMetric CylinderI CylinderCover)
    (k : CylinderCover → CylinderCover → ℝ) (x q : CylinderCover)
    (hk : ∀ x y : CylinderCover, 0 ≤ k x y) :
    0 ≤ karcherEnergy G k x q := by
  unfold karcherEnergy
  exact integral_nonneg (fun y => mul_nonneg (sq_nonneg _) (hk x y))

lemma weightedL2Norm_nonneg (c : ℝ) (u : CylinderCover → ℝ) :
    0 ≤ weightedL2Norm c u :=
  Real.sqrt_nonneg _

lemma weightedH1Norm_nonneg (c : ℝ) (u : CylinderCover → ℝ) :
    0 ≤ weightedH1Norm c u :=
  add_nonneg (weightedL2Norm_nonneg c u) (weightedL2Norm_nonneg c _)

lemma weightedDivergence02Cyl_nonneg
    (g : SmoothRiemannianMetric CylinderI CylinderCover) (f : CylinderCover → ℝ)
    (h : Tensor0SBundle.Tensor0SField (𝕜 := ℝ)
      (E := EuclideanSpace ℝ (Fin 2) × ℝ)
      (H := ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ) (I := CylinderI)
      (M := CylinderCover) ∞ 2) (x : CylinderCover) :
    0 ≤ weightedDivergence02Cyl g f h x :=
  Real.sqrt_nonneg _

lemma pullbackMetricDefect_id
    (G : SmoothRiemannianMetric CylinderI CylinderCover) (z : CylinderCover)
    (v w : TangentSpace CylinderI z) :
    pullbackMetricDefect G id z v w =
      G.inner z v w - cylinderCoverMetric.inner z v w := by
  simp [pullbackMetricDefect]

lemma axialCentering_zero (c : ℝ) :
    axialCentering c (fun _ : CylinderCover => 0) (fun _ : CylinderCover => 0) = 0 := by
  simp [axialCentering]

lemma weightedL2Norm_zero (c : ℝ) :
    weightedL2Norm c (fun _ : CylinderCover => 0) = 0 := by
  simp [weightedL2Norm]

lemma normGradSqFun_zero_apply (g : SmoothRiemannianMetric CylinderI CylinderCover)
    (z : CylinderCover) :
    normGradSqFun (I := CylinderI) g (fun _ : CylinderCover => 0) z = 0 := by
  rw [normGradSqFun_eq_zero_iff]
  simp

lemma weightedH1Norm_zero (c : ℝ) :
    weightedH1Norm c (fun _ : CylinderCover => 0) = 0 := by
  have h1 : weightedL2Norm c (fun _ : CylinderCover => 0) = 0 :=
    weightedL2Norm_zero c
  have h2 : weightedL2Norm c
      (fun z : CylinderCover => Real.sqrt (normGradSqFun (I := CylinderI)
        cylinderCoverMetric (fun _ : CylinderCover => 0) z)) = 0 := by
    have hfun : (fun z : CylinderCover => Real.sqrt (normGradSqFun (I := CylinderI)
        cylinderCoverMetric (fun _ : CylinderCover => 0) z)) =
        (fun _ : CylinderCover => 0) := by
      funext z
      rw [normGradSqFun_zero_apply]
      simp
    rw [hfun, weightedL2Norm_zero]
  unfold weightedH1Norm
  rw [h1, h2, add_zero]


/-! ## The potential half of the level-collar lemma -/

/-- The potential identity in `lem:level-collar-metric`, proved from the
band parametrization and `b = 2 sqrt (f-c)`; this half of the lemma is
unconditional. -/
theorem levelCollar_potential
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold Sec05RestI3 ∞ M] [T2Space M]
    {f b : M → ℝ} {c L D d : ℝ}
    (hbf : ∀ x : M, b x = 2 * Real.sqrt (f x - c))
    (Phi : PartialDiffeomorph CylinderI Sec05RestI3 CylinderCover M ∞)
    (hb : ∀ z : CylinderCover, L ≤ z.2 → z.2 ≤ L + D - d → b (Phi z) = z.2)
    (hL : 0 < L) :
    ∀ z : CylinderCover, L ≤ z.2 → z.2 ≤ L + D - d →
      f (Phi z) = c + z.2 ^ 2 / 4 :=
  potential_eq_on_band hbf (fun z => Phi z) hb hL

/-! ## Zero-data fields -/

lemma sec05RestScalarJetNormAt_zero (k : ℕ) (x : CylinderCover) :
    sec05RestScalarJetNormAt k (fun _ : CylinderCover => 0) x = 0 := by
  unfold sec05RestScalarJetNormAt
  simp only [iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
  have hset : {y : ℝ | ∃ r : ℕ, ∃ (_ : r ≤ k), 0 = y} = {0} := by
    ext y
    constructor
    · rintro ⟨r, hr, hy⟩
      simpa using hy.symm
    · intro hy
      rw [Set.mem_singleton_iff] at hy
      subst y
      exact ⟨0, Nat.zero_le k, rfl⟩
  rw [hset]
  simp

lemma CkBetaSmall_zero (K : Set CylinderCover) (k : ℕ) (β : NNReal) :
    CkBetaSmall K k β 0 (fun _ : CylinderCover => 0) := by
  intro x _
  simp [sec05RestScalarJetNormAt_zero]

lemma Tensor02CkBetaSmall_zero (K : Set CylinderCover) (k : ℕ) (β : NNReal) :
    Tensor02CkBetaSmall K k β 0
      (fun _ : CylinderCover => 0) := by
  intro x _ i j
  have hcomp : tensor02ComponentCyl
      (fun _ : CylinderCover => (0 : Tensor0SBundle.Tensor0SSpace 2 CylinderI _))
      x i j = (fun _ : CylinderCover => 0) := by
    funext y
    simp [tensor02ComponentCyl]
  rw [hcomp]
  exact CkBetaSmall_zero K k β

lemma covDiv0SField_zero (g : SmoothRiemannianMetric CylinderI CylinderCover) :
    covDiv0SField (I := CylinderI) g
      (0 : Tensor0SBundle.Tensor0SField (𝕜 := ℝ)
        (E := EuclideanSpace ℝ (Fin 2) × ℝ)
        (H := ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ) (I := CylinderI)
        (M := CylinderCover) ∞ 2) = 0 := by
  have h := covDiv0SField_sub (I := CylinderI) g
    (0 : Tensor0SBundle.Tensor0SField (𝕜 := ℝ)
      (E := EuclideanSpace ℝ (Fin 2) × ℝ)
      (H := ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ) (I := CylinderI)
      (M := CylinderCover) ∞ 2)
    (0 : Tensor0SBundle.Tensor0SField (𝕜 := ℝ)
      (E := EuclideanSpace ℝ (Fin 2) × ℝ)
      (H := ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ) (I := CylinderI)
      (M := CylinderCover) ∞ 2)
  simpa using h

lemma weightedDivergence02Cyl_zero
    (g : SmoothRiemannianMetric CylinderI CylinderCover) (f : CylinderCover → ℝ) :
    weightedDivergence02Cyl g f 0 = 0 := by
  funext x
  simp [weightedDivergence02Cyl, covDiv0SField_zero]


/-! ## Karcher part (a): separating convexity from the definitional gap -/

/-- Strict minimality of the round-cylinder squared-distance energy at the
centre `x`, for a radial probability kernel.  This is the measure-valued
strict convexity statement missing from DGprod. -/
def RoundCylinderEnergyStrict (k : CylinderCover → CylinderCover → ℝ) (ρ : ℝ) : Prop :=
  ∀ x q : CylinderCover, q ∈ barBall x (3 * ρ) → q ≠ x →
    karcherEnergy cylinderCoverMetric k x x <
      karcherEnergy cylinderCoverMetric k x q

/-- A Karcher centre in the comparison ball is the identity, assuming strict
minimality of the energy. -/
theorem karcherFlat_of_energyStrict
    {k : CylinderCover → CylinderCover → ℝ} {ρ : ℝ}
    (hk : IsKarcherKernel k ρ) (hstrict : RoundCylinderEnergyStrict k ρ)
    {P : CylinderCover → CylinderCover} (_hP : ContMDiff CylinderI CylinderI ∞ P)
    (hcenter : IsKarcherCenter cylinderCoverMetric k ρ P)
    (hball : ∀ x : CylinderCover, P x ∈ barBall x (3 * ρ)) :
    ∀ x : CylinderCover, P x = x := by
  intro x
  by_contra hne
  have hxball : x ∈ barBall x (3 * ρ) := by
    rw [barBall, Set.mem_ofPred_eq, riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (by linarith [hk.1])
  have hle : karcherEnergy cylinderCoverMetric k x (P x) ≤
      karcherEnergy cylinderCoverMetric k x x :=
    hcenter x x hxball
  have hlt : karcherEnergy cylinderCoverMetric k x x <
      karcherEnergy cylinderCoverMetric k x (P x) :=
    hstrict x (P x) (hball x) hne
  exact (not_lt_of_ge hle) hlt

def sliceDomain (c R : ℝ) : Set CylinderCover :=
  {z | 2 * Real.sqrt (z.2 ^ 2 / 4 + c) ≤ R}

lemma pullbackMetric_refl_eq :
    Diffeomorph.pullbackMetric cylinderCoverMetric
      (Diffeomorph.refl CylinderI CylinderCover ∞) = cylinderCoverMetric :=
  Diffeomorph.pullbackMetric_refl cylinderCoverMetric

lemma model_hStar_zero :
    (Tensor0SBundle.metricTensorField (I := CylinderI)
        (Diffeomorph.pullbackMetric cylinderCoverMetric
          (Diffeomorph.refl CylinderI CylinderCover ∞)) -
      Tensor0SBundle.metricTensorField (I := CylinderI) cylinderCoverMetric) = 0 := by
  rw [pullbackMetric_refl_eq, sub_self]

lemma model_chiStar_zero (c : ℝ) :
    (fun z : CylinderCover => cylinderPotentialWith c
      ((Diffeomorph.refl CylinderI CylinderCover ∞) z) + 0 -
        cylinderPotentialWith c z) = 0 := by
  funext z
  simp [cylinderPotentialWith]

lemma model_trace_zero (z : CylinderCover) :
    traceAtBase (fun _ : CylinderCover =>
      (0 : Tensor0SBundle.Tensor0SSpace 2 CylinderI z)) z = 0 := by
  simp [traceAtBase]

theorem nonlinearSlice_modelData_estimates
    (c : ℝ) (k : ℕ) (β : NNReal) (R : ℝ) :
    Tensor02CkBetaSmall (sliceDomain c R) k β 0
        (fun _ : CylinderCover => 0) ∧
      CkBetaSmall (sliceDomain c R) k β 0 (fun _ : CylinderCover => 0) ∧
      axialCentering c
        (fun z => traceAtBase (fun _ : CylinderCover =>
          (0 : Tensor0SBundle.Tensor0SSpace 2 CylinderI z)) z)
        (fun _ : CylinderCover => 0) = 0 ∧
      (∀ z : CylinderCover, z ∈ sliceDomain c (R - 1) →
        weightedDivergence02Cyl cylinderCoverMetric (cylinderPotentialWith c)
          (0 : Tensor0SBundle.Tensor0SField (𝕜 := ℝ)
            (E := EuclideanSpace ℝ (Fin 2) × ℝ)
            (H := ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ) (I := CylinderI)
            (M := CylinderCover) ∞ 2) z = 0) ∧
      weightedH1Norm c (weightedDivergence02Cyl cylinderCoverMetric
        (cylinderPotentialWith c)
        (0 : Tensor0SBundle.Tensor0SField (𝕜 := ℝ)
          (E := EuclideanSpace ℝ (Fin 2) × ℝ)
          (H := ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ) (I := CylinderI)
          (M := CylinderCover) ∞ 2)) ≤ 0 := by
  refine ⟨Tensor02CkBetaSmall_zero _ _ _, CkBetaSmall_zero _ _ _, ?_, ?_, ?_⟩
  · simp [axialCentering, model_trace_zero]
  · intro z _
    exact congrFun (weightedDivergence02Cyl_zero cylinderCoverMetric
      (cylinderPotentialWith c)) z
  · rw [weightedDivergence02Cyl_zero]
    change weightedH1Norm c (fun _ : CylinderCover => 0) ≤ 0
    rw [weightedH1Norm_zero]



theorem nonlinearSlice_modelData
    (c : ℝ) (k : ℕ) (β : NNReal) (R : ℝ) :
    let phi : Diffeomorph CylinderI CylinderI CylinderCover CylinderCover ∞ :=
      Diffeomorph.refl CylinderI CylinderCover ∞
    let gStar := Diffeomorph.pullbackMetric cylinderCoverMetric phi
    let hStar : Tensor0SBundle.Tensor0SField (𝕜 := ℝ)
        (E := EuclideanSpace ℝ (Fin 2) × ℝ)
        (H := ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ) (I := CylinderI)
        (M := CylinderCover) ∞ 2 :=
      Tensor0SBundle.metricTensorField (I := CylinderI) gStar -
        Tensor0SBundle.metricTensorField (I := CylinderI) cylinderCoverMetric
    let chiStar : CylinderCover → ℝ := fun z =>
      cylinderPotentialWith c (phi z) + 0 - cylinderPotentialWith c z
    (∀ z : CylinderCover, ¬ sliceDomain c (R - 1 / 2) z → phi z = z) ∧
      (∀ z : CylinderCover, sliceDomain c R z → sliceDomain c R (phi z)) ∧
      Tensor02CkBetaSmall (sliceDomain c R) k β 0 (fun z => hStar z) ∧
      CkBetaSmall (sliceDomain c R) k β 0 chiStar ∧
      axialCentering c (fun z => traceAtBase (fun y => hStar y) z) chiStar = 0 ∧
      (∀ z : CylinderCover, sliceDomain c (R - 1) z →
        weightedDivergence02Cyl cylinderCoverMetric (cylinderPotentialWith c) hStar z = 0) ∧
      weightedH1Norm c (weightedDivergence02Cyl cylinderCoverMetric
        (cylinderPotentialWith c) hStar) ≤ 0 := by
  dsimp only
  have hg : Diffeomorph.pullbackMetric cylinderCoverMetric
      (Diffeomorph.refl CylinderI CylinderCover ∞) = cylinderCoverMetric :=
    pullbackMetric_refl_eq
  have hh : (Tensor0SBundle.metricTensorField (I := CylinderI)
        (Diffeomorph.pullbackMetric cylinderCoverMetric
          (Diffeomorph.refl CylinderI CylinderCover ∞)) -
      Tensor0SBundle.metricTensorField (I := CylinderI) cylinderCoverMetric) = 0 :=
    model_hStar_zero
  have hc : (fun z : CylinderCover => cylinderPotentialWith c
      ((Diffeomorph.refl CylinderI CylinderCover ∞) z) + 0 -
        cylinderPotentialWith c z) = 0 :=
    model_chiStar_zero c
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z _
    rfl
  · intro z hz
    simpa using hz
  · rw [hh]
    exact Tensor02CkBetaSmall_zero _ _ _
  · rw [hc]
    exact CkBetaSmall_zero _ _ _
  · rw [hh, hc]
    simp [axialCentering, traceAtBase]
  · intro z _
    rw [hh]
    exact congrFun (weightedDivergence02Cyl_zero cylinderCoverMetric
      (cylinderPotentialWith c)) z
  · rw [hh, weightedDivergence02Cyl_zero]
    change weightedH1Norm c (fun _ : CylinderCover => 0) ≤ 0
    rw [weightedH1Norm_zero]



lemma sec05RestScalarJetNormAt_nonneg (k : ℕ) (f : CylinderCover → ℝ)
    (x : CylinderCover) : 0 ≤ sec05RestScalarJetNormAt k f x := by
  unfold sec05RestScalarJetNormAt
  exact Real.sSup_nonneg (by
    rintro _ ⟨r, _, rfl⟩
    exact norm_nonneg _)

lemma bddAbove_sec05RestScalarJetSet (k : ℕ) (f : CylinderCover → ℝ)
    (x : CylinderCover) :
    BddAbove {r : ℝ | ∃ n : ℕ, ∃ (_ : n ≤ k),
      ‖iteratedFDeriv ℝ n (fun z => f ((extChartAt CylinderI x).symm z))
        (extChartAt CylinderI x x)‖ = r} := by
  let G : ℕ → ℝ := fun n =>
    ‖iteratedFDeriv ℝ n (fun z => f ((extChartAt CylinderI x).symm z))
      (extChartAt CylinderI x x)‖
  have G_nonneg : ∀ i : ℕ, 0 ≤ G i := by
    intro i
    dsimp [G]
    exact norm_nonneg _
  have h : BddAbove (G '' {n : ℕ | n ≤ k}) := by
    refine ⟨Finset.sum (Finset.range (k + 1)) G, ?_⟩
    rintro _ ⟨n, hn, rfl⟩
    exact Finset.single_le_sum (f := G) (fun i _ => G_nonneg i)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  convert h using 1
  ext r
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact ⟨n, hn, rfl⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨n, hn, rfl⟩

lemma eq_zero_of_CkBetaSmall_zero {K : Set CylinderCover} {k : ℕ}
    {β : NNReal} {f : CylinderCover → ℝ} (h : CkBetaSmall K k β 0 f) :
    ∀ x ∈ K, f x = 0 := by
  intro x hx
  have hle := h x hx
  have hsum : ENNReal.ofReal (sec05RestScalarJetNormAt k f x) +
      eHolderNorm β (iteratedFDeriv ℝ k
        (fun z => f ((extChartAt CylinderI x).symm z))) = 0 :=
    le_antisymm (by simpa using hle) (by simp)
  have hof_le : ENNReal.ofReal (sec05RestScalarJetNormAt k f x) ≤ 0 := by
    calc
      ENNReal.ofReal (sec05RestScalarJetNormAt k f x) ≤
          ENNReal.ofReal (sec05RestScalarJetNormAt k f x) +
            eHolderNorm β (iteratedFDeriv ℝ k
              (fun z => f ((extChartAt CylinderI x).symm z))) := le_add_right le_rfl
      _ = 0 := hsum
  have hof : ENNReal.ofReal (sec05RestScalarJetNormAt k f x) = 0 :=
    le_antisymm hof_le (by simp)
  have hjet : sec05RestScalarJetNormAt k f x = 0 :=
    le_antisymm (ENNReal.ofReal_eq_zero.mp hof)
      (sec05RestScalarJetNormAt_nonneg k f x)
  have h0 : ‖iteratedFDeriv ℝ 0
      (fun z => f ((extChartAt CylinderI x).symm z))
      (extChartAt CylinderI x x)‖ = ‖f x‖ := by
    rw [norm_iteratedFDeriv_zero]
    exact congrArg (fun z => ‖f z‖) (extChartAt_to_inv x)
  have hmem : ‖f x‖ ≤ sec05RestScalarJetNormAt k f x := by
    rw [← h0]
    exact le_csSup (bddAbove_sec05RestScalarJetSet k f x)
      ⟨0, Nat.zero_le k, rfl⟩
  have hnorm : ‖f x‖ = 0 :=
    le_antisymm (by simpa [hjet] using hmem) (norm_nonneg _)
  exact norm_eq_zero.mp hnorm



/-- A field that is `C^{k,β}`-small of size zero on `K` and vanishes off `K`
is identically zero. -/
lemma eq_zero_of_CkBetaSmall_zero_of_eq_zero_off
    {K : Set CylinderCover} {k : ℕ} {β : NNReal} {f : CylinderCover → ℝ}
    (h : CkBetaSmall K k β 0 f) (hout : ∀ x : CylinderCover, x ∉ K → f x = 0) :
    ∀ x : CylinderCover, f x = 0 := by
  intro x
  by_cases hx : x ∈ K
  · exact eq_zero_of_CkBetaSmall_zero h x hx
  · exact hout x hx


/-! ## Outward-drift local maximum principle and barrier data -/

noncomputable def driftLap {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold Sec05RestI3 ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric Sec05RestI3 M) (f u : M → ℝ) (x : M) : ℝ :=
  laplacian (I := Sec05RestI3) (leviCivitaConnection (I := Sec05RestI3) g) g u x -
    g.inner x (gradFun (I := Sec05RestI3) g f x)
      (gradFun (I := Sec05RestI3) g u x)

/-- A Karcher minimizer lies in the comparison ball. -/
def KarcherCenterMemBall : Prop :=
  ∀ (k : CylinderCover → CylinderCover → ℝ) (ρ : ℝ), IsKarcherKernel k ρ →
    ∀ (P : CylinderCover → CylinderCover), ContMDiff CylinderI CylinderI ∞ P →
      IsKarcherCenter cylinderCoverMetric k ρ P →
      ∀ x : CylinderCover, P x ∈ barBall x (3 * ρ)

/-- The first-variation (critical-point) equation for the Karcher energy. -/
def KarcherCenterEquation (G : SmoothRiemannianMetric CylinderI CylinderCover)
    (k : CylinderCover → CylinderCover → ℝ) (P : CylinderCover → CylinderCover) : Prop :=
  ∀ (x : CylinderCover) (v : TangentSpace CylinderI (P x)),
    HasDerivAt (fun t : ℝ =>
      karcherEnergy G k x (expMap (I := CylinderI) G (P x) (t • v))) 0 0

/-- First variation: a Karcher minimizer is a critical point. -/
def KarcherCenterCritical : Prop :=
  ∀ (G : SmoothRiemannianMetric CylinderI CylinderCover)
    (k : CylinderCover → CylinderCover → ℝ) (ρ : ℝ), IsKarcherKernel k ρ →
    ∀ (P : CylinderCover → CylinderCover), ContMDiff CylinderI CylinderI ∞ P →
      IsKarcherCenter G k ρ P → KarcherCenterEquation G k P

/-- Quantitative implicit-function estimate for the Karcher centre equation. -/
def KarcherIFTEstimate : Prop :=
  ∀ (G : SmoothRiemannianMetric CylinderI CylinderCover)
    (k : CylinderCover → CylinderCover → ℝ) (ρ : ℝ), IsKarcherKernel k ρ →
    ∀ j : ℕ, ∃ εj Cj : ℝ, 0 < εj ∧ 0 ≤ Cj ∧
      ∀ (P : CylinderCover → CylinderCover), ContMDiff CylinderI CylinderI ∞ P →
      KarcherCenterEquation G k P → ∀ x : CylinderCover,
        CheegerGromovCompactness.metricDerivNormSupOn (I := CylinderI)
          (barBall x (3 * ρ)) (j + 2) G cylinderCoverMetric cylinderCoverMetric ≤ εj →
        mapDiffJetNormOn (barBall x (ρ / 4)) (j + 1) P ≤ Cj *
          CheegerGromovCompactness.metricDerivNormSupOn (I := CylinderI)
            (barBall x (3 * ρ)) (j + 2) G cylinderCoverMetric cylinderCoverMetric

/-- Bounded-geometry estimates for solutions of the Karcher centre equation. -/
def KarcherBoundedEstimate : Prop :=
  ∀ (G : SmoothRiemannianMetric CylinderI CylinderCover)
    (k : CylinderCover → CylinderCover → ℝ) (ρ : ℝ), IsKarcherKernel k ρ →
    ∀ m : ℕ, ∃ m' : ℕ, BoundedGeometryThroughOrder G m' →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : CylinderCover → CylinderCover),
        ContMDiff CylinderI CylinderI ∞ P → KarcherCenterEquation G k P →
        (∀ x : CylinderCover, mapDiffJetNormOn (barBall x (ρ / 4)) m P ≤ C) ∧
        (∀ x : CylinderCover, ∀ a : ℕ, a ≤ m →
          CheegerGromovCompactness.metricDerivNorm (I := CylinderI) a G
            cylinderCoverMetric cylinderCoverMetric x ≤ C) ∧
        (∀ z : CylinderCover, ∀ v w : TangentSpace CylinderI z,
          G.inner z v v ≤ 1 → G.inner z w w ≤ 1 →
            |pullbackMetricDefect G P z v w| ≤ C) ∧
        (∀ (x0 : CylinderCover) (i j : Fin (Module.finrank ℝ
            (EuclideanSpace ℝ (Fin 2) × ℝ))),
          scalarCkNormOn (barBall x0 (ρ / 4)) m
            (fun z => pullbackMetricDefect G P z
              (frameVec (I := CylinderI) x0 i z)
              (frameVec (I := CylinderI) x0 j z)) ≤ C)

theorem lemKarcherSmoothing_of_localCores
    (hstrict : ∀ (k : CylinderCover → CylinderCover → ℝ) (ρ : ℝ),
      IsKarcherKernel k ρ → RoundCylinderEnergyStrict k ρ)
    (hball : KarcherCenterMemBall)
    (hcrit : KarcherCenterCritical)
    (hift : KarcherIFTEstimate) (hbdd : KarcherBoundedEstimate) :
    LemKarcherSmoothingStatement := by
  intro G k ρ hk
  refine ⟨?_, ?_, ?_⟩
  · intro j
    obtain ⟨εj, Cj, hε, hC, hbound⟩ := hift G k ρ hk j
    refine ⟨εj, Cj, hε, hC, ?_⟩
    intro P hP hcenter x hE
    exact hbound P hP (hcrit G k ρ hk P hP hcenter) x hE
  · intro m
    obtain ⟨m', hm'⟩ := hbdd G k ρ hk m
    refine ⟨m', ?_⟩
    intro hBG
    obtain ⟨C, hC, hbound⟩ := hm' hBG
    refine ⟨C, hC, ?_⟩
    intro P hP hcenter
    exact hbound P hP (hcrit G k ρ hk P hP hcenter)
  · intro P hP hcenter hG x
    subst hG
    exact karcherFlat_of_energyStrict hk (hstrict k ρ hk) hP hcenter
      (hball k ρ hk P hP hcenter) x


/-- Elliptic maximum principle for the drift Laplacian on a compact band. -/
def DriftMaximumPrinciple : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold Sec05RestI3 ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric Sec05RestI3 M) (f b : M → ℝ) (L D C1 : ℝ),
    IsRiemannianBand (M := M) g b L D →
    ∀ (v U : M → ℝ), ContMDiff Sec05RestI3 𝓘(ℝ, ℝ) ∞ v →
      ContMDiff Sec05RestI3 𝓘(ℝ, ℝ) ∞ U →
      (∀ x : M, L ≤ b x → b x ≤ L + D → 0 < U x) →
      (∀ x : M, L ≤ b x → b x ≤ L + D →
        0 ≤ driftLap g f v x + C1 * v x) →
      (∀ x : M, L ≤ b x → b x ≤ L + D →
        driftLap g f U x + C1 * U x ≤ 0) →
      (∀ x : M, b x = L ∨ b x = L + D → v x ≤ U x) →
      ∀ x : M, L ≤ b x → b x ≤ L + D → v x ≤ U x

/-- The barrier construction of `prop:outward-drift`: the functions `v` and
`U` of the paper, with the pointwise differential inequalities and the
boundary and upper bounds.  This is the ODE/Riccati/curvature part, separated
from the maximum principle. -/
def OutwardDriftBarrierConstruction (M : Type u) [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold Sec05RestI3 ∞ M] [T2Space M] : Prop :=
  ∀ (D K m : ℝ), 0 < D → 1 ≤ K → 0 < m → m < 1 →
    ∀ κ : ℝ, 0 < κ → κ < 1 / 4 →
      ∃ C L0 : ℝ, 0 ≤ C ∧ 0 < L0 ∧
      ∀ (ε : ℝ), 0 ≤ ε → ε ≤ 1 →
      ∀ (c L : ℝ) (g : SmoothRiemannianMetric Sec05RestI3 M)
        (f b : M → ℝ),
        IsRiemannianBand (M := M) g b L D →
        (∀ x : M, b x = 2 * Real.sqrt (f x - c)) →
        (∀ x : M, L ≤ b x → b x ≤ L + D →
          m ≤ normGrad g b x ∧ normGrad g b x ≤ m⁻¹) →
        (∀ x : M, L ≤ b x → b x ≤ L + D →
          normRm g x + normNablaRic g x ≤ K) →
        (∀ x : M, L ≤ b x → b x ≤ L + D →
          (Finset.range 4).sum (fun j => normSolitonDefectJet g f j x) ≤ ε) →
        ∃ C1 : ℝ, 0 ≤ C1 ∧ ∃ v U : M → ℝ,
          ContMDiff Sec05RestI3 𝓘(ℝ, ℝ) ∞ v ∧
          ContMDiff Sec05RestI3 𝓘(ℝ, ℝ) ∞ U ∧
          (∀ x : M, L ≤ b x → b x ≤ L + D → 0 < U x) ∧
          (∀ x : M, L ≤ b x → b x ≤ L + D → normNablaRic g x ≤ v x) ∧
          (∀ x : M, L ≤ b x → b x ≤ L + D →
            0 ≤ driftLap g f v x + C1 * v x) ∧
          (∀ x : M, L ≤ b x → b x ≤ L + D →
            driftLap g f U x + C1 * U x ≤ 0) ∧
          (∀ x : M, b x = L ∨ b x = L + D → v x ≤ U x) ∧
          (∀ x : M, L ≤ b x → b x ≤ L + D →
            U x ≤ C * (boundaryNablaRic g b L + ε) +
              C * Real.exp (κ * (b x ^ 2 - (L + D) ^ 2)))

theorem propOutwardDrift_of_localCores
    (hMP : DriftMaximumPrinciple.{u})
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold Sec05RestI3 ∞ M] [T2Space M]
    (hbar : OutwardDriftBarrierConstruction.{u} M) :
    PropOutwardDriftStatement (M := M) := by
  intro D K m hD hK hm hm1 κ hκ hκ1
  obtain ⟨C, L0, hC, hL0, hbar'⟩ := hbar D K m hD hK hm hm1 κ hκ hκ1
  refine ⟨C, L0, hC, ?_⟩
  intro ε hε hε1 c L g f b hband hbf hgrad hRm hPhi hL x hx1 hx2
  obtain ⟨C1, hC1, v, U, hv, hU, hUpos, hdom, hsub, hsup, hbnd, hUbound⟩ :=
    hbar' ε hε hε1 c L g f b hband hbf hgrad hRm hPhi
  have hle : v x ≤ U x :=
    hMP (M := M) g f b L D C1 hband v U hv hU hUpos hsub hsup hbnd x hx1 hx2
  exact (hdom x hx1 hx2).trans (hle.trans (hUbound x hx1 hx2))



/-! ## Level-collar Gauss/ODE data and the metric comparison -/

theorem collarGaussLemma {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold Sec05RestI3 ∞ M] (g : SmoothRiemannianMetric Sec05RestI3 M)
    (b : M → ℝ) (x : M) (v w : TangentSpace Sec05RestI3 x)
    (hNpos : 0 < normGrad g b x) :
    g.inner x v w =
      (g.inner x (gradFun (I := Sec05RestI3) g b x) v *
        g.inner x (gradFun (I := Sec05RestI3) g b x) w) /
        normGrad g b x ^ 2 +
      g.inner x
        (v - ((g.inner x (gradFun (I := Sec05RestI3) g b x) v) /
          normGrad g b x ^ 2) • gradFun (I := Sec05RestI3) g b x)
        (w - ((g.inner x (gradFun (I := Sec05RestI3) g b x) w) /
          normGrad g b x ^ 2) • gradFun (I := Sec05RestI3) g b x) := by
  set G : TangentSpace Sec05RestI3 x := gradFun (I := Sec05RestI3) g b x
  set N : ℝ := normGrad g b x
  have hN : N ^ 2 = g.inner x G G := by
    rw [show N = Real.sqrt (normGradSqFun (I := Sec05RestI3) g b x) from rfl,
      Real.sq_sqrt (normGradSqFun_nonneg g b x)]
    rfl
  have hNne : N ≠ 0 := ne_of_gt hNpos
  rw [map_sub, map_sub, map_smul, map_smul]
  simp only [sub_apply, smul_apply]
  rw [← hN]
  have hsym : ((g.inner x) v) G = ((g.inner x) G) v := g.symm x v G
  rw [hsym]
  simp only [div_eq_mul_inv]
  ring_nf
  have h2 : N ^ 2 * N⁻¹ ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hNne, one_pow]
  have h4 : N ^ 4 * N⁻¹ ^ 4 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hNne, one_pow]
  have h3 : N ^ 2 * N⁻¹ ^ 4 = N⁻¹ ^ 2 := by
    calc
      N ^ 2 * N⁻¹ ^ 4 = (N ^ 2 * N⁻¹ ^ 2) * N⁻¹ ^ 2 := by ring
      _ = 1 * N⁻¹ ^ 2 := by rw [h2]
      _ = N⁻¹ ^ 2 := by ring
  have h5 : ((g.inner x) G) v * ((g.inner x) G) w * N ^ 2 * N⁻¹ ^ 4 =
      ((g.inner x) G) v * ((g.inner x) G) w * N⁻¹ ^ 2 := by
    rw [mul_assoc (((g.inner x) G) v * ((g.inner x) G) w) (N ^ 2) (N⁻¹ ^ 4), h3]
  rw [h5]
  ring


theorem collarGronwallComparison
    (D d C a : ℝ) (hd : 0 < d) (hdD : d < D) (ha : 0 < a) (hC : 0 < C) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∃ a' : ℝ, 0 < a' ∧
      ∀ (err : ℝ → ℝ) (L : ℝ), 0 < L →
        DifferentiableOn ℝ err (Icc L (L + D - d)) →
        (∀ x : ℝ, x ∈ Ico L (L + D - d) →
          ‖derivWithin err (Icc L (L + D - d)) x‖ ≤ C * Real.exp (-a * L)) →
        |err L| ≤ C * Real.exp (-a * L) →
        ∀ t : ℝ, L ≤ t → t ≤ L + D - d →
          |err t| ≤ C' * Real.exp (-a' * L) := by
  refine ⟨C * (1 + D), by nlinarith [hC, hd, hdD], a, ha, ?_⟩
  intro err L hL hdiff hder hLbound t ht1 ht2
  have hMVT := norm_image_sub_le_of_norm_deriv_le_segment (f := err) (a := L)
    (b := L + D - d) (C := C * Real.exp (-a * L)) hdiff hder t ⟨ht1, ht2⟩
  have hMVT' : |err t - err L| ≤ C * Real.exp (-a * L) * (t - L) := by
    simpa [Real.norm_eq_abs] using hMVT
  have htL : 0 ≤ t - L := by linarith
  have htD : t - L ≤ D := by linarith
  have hstep : C * Real.exp (-a * L) * (t - L) ≤
      C * Real.exp (-a * L) * D := by
    exact mul_le_mul_of_nonneg_left htD (by positivity)
  have htri : |err t| ≤ |err L| + |err t - err L| := by
    have hEq : err t = err L + (err t - err L) := by ring
    calc
      |err t| = |err L + (err t - err L)| := congrArg abs hEq
      _ ≤ |err L| + |err t - err L| := abs_add_le _ _
  calc
    |err t| ≤ |err L| + |err t - err L| := htri
    _ ≤ C * Real.exp (-a * L) + C * Real.exp (-a * L) * D :=
      add_le_add hLbound (hMVT'.trans hstep)
    _ = C * (1 + D) * Real.exp (-a * L) := by ring


/-- The Gauss/ODE input to `lem:level-collar-metric`: the metric error along
the level parametrization has an exponentially small derivative and initial
value.  This is the scalar form of the Gauss-lemma calculation, not the final
`C^k` comparison. -/
def CollarMetricODE : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold Sec05RestI3 ∞ M] [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric Sec05RestI3 M) (f b : M → ℝ)
    (c D d a C : ℝ) (_ha : 0 < d) (_hd : d < D)
    (_haPos : 0 < a) (_hCPos : 0 < C) (k : ℕ),
    ∀ L : ℝ, 0 < L →
    IsRiemannianBand (M := M) g b L D →
    (∀ x : M, b x = 2 * Real.sqrt (f x - c)) →
    (∀ x : M, L ≤ b x → b x ≤ L + D →
      (Finset.range 4).sum (fun j => normSolitonDefectJet g f j x) ≤
        C * Real.exp (-a * L)) →
    InnerLevelTensorSmall (M := M) g b L C a →
    (∀ x : M, L ≤ b x → b x ≤ L + D →
      ∀ j : ℕ, j ≤ k + 3 → normRm g x + normSolitonDefectJet g f j x ≤ C) →
    ∀ (Phi : PartialDiffeomorph CylinderI Sec05RestI3 CylinderCover M ∞),
      (∀ p : SphereTwo, ∀ x : ℝ, L ≤ x → x ≤ L + D - d →
        mfderiv 𝓘(ℝ, ℝ) Sec05RestI3 (fun t : ℝ => Phi (p, t)) x
          (1 : TangentSpace 𝓘(ℝ, ℝ) x) =
          (1 / normGrad g b (Phi (p, x)) ^ 2) •
            DifferentialGeometry.Geometry.Operator.gradFun
              (I := Sec05RestI3) g b (Phi (p, x))) →
      (∀ k' : ℕ, ∃ Ck : ℝ, 0 ≤ Ck ∧
        metricChartError (M := M) g Phi 1 (k' + 2)
          {z : CylinderCover | z.2 = L} ≤ Ck) →
      (∀ z : CylinderCover, L ≤ z.2 → z.2 ≤ L + D - d →
        z ∈ Phi.source ∧ b (Phi z) = z.2) →
      (∀ z w : CylinderCover, L ≤ z.2 → z.2 ≤ L + D - d →
        L ≤ w.2 → w.2 ≤ L + D - d → Phi z = Phi w → z = w) →
      (∀ p : SphereTwo,
        metricChartError (M := M) g Phi 1 0 ({(p, L)} : Set CylinderCover) ≤
          C * Real.exp (-a * L)) →
      ∃ err : ℝ → ℝ,
        (∀ z : CylinderCover, L ≤ z.2 → z.2 ≤ L + D - d →
          metricChartError (M := M) g Phi 1 k
            {z : CylinderCover | L ≤ z.2 ∧ z.2 ≤ L + D - d} ≤ err z.2) ∧
        DifferentiableOn ℝ err (Icc L (L + D - d)) ∧
        (∀ x : ℝ, x ∈ Ico L (L + D - d) →
          ‖derivWithin err (Icc L (L + D - d)) x‖ ≤ C * Real.exp (-a * L)) ∧
        |err L| ≤ C * Real.exp (-a * L)

/-- `lem:level-collar-metric` from the Gauss/ODE input and the scalar
comparison estimate.  The potential half is unconditional
(`levelCollar_potential`). -/
theorem lemLevelCollarMetric_of_localCores
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold Sec05RestI3 ∞ M] [T2Space M] [CompactSpace M]
    (hODE : CollarMetricODE.{u}) :
    LemLevelCollarMetricStatement (M := M) := by
  intro g f b c D d a C ha hd haPos hCPos k
  obtain ⟨C', hC', a', ha', hbound⟩ :=
    collarGronwallComparison D d C a ha hd haPos hCPos
  refine ⟨C', hC', a', ha', 1, by norm_num, ?_⟩
  intro L hL hband hbf hInner hInnerSmall hRm Phi hflow hInitial hsource hb hinj
  have hLpos : 0 < L := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hL
  obtain ⟨err, herr, hdiff, hderiv, herrL⟩ :=
    hODE g f b c D d a C ha hd haPos hCPos k L hLpos hband hbf hInner
      hInnerSmall hRm Phi hflow hInitial hsource hb hinj
  have hDL : L ≤ L + D - d := by linarith
  refine ⟨?_, ?_⟩
  · exact levelCollar_potential hbf Phi
      (fun z hz1 hz2 => (hsource z hz1 hz2).2) hLpos
  · have hmetric_le : metricChartError (M := M) g Phi 1 k
        {z : CylinderCover | L ≤ z.2 ∧ z.2 ≤ L + D - d} ≤ err L :=
      herr (spherePole, L) le_rfl hDL
    have herr_bound : err L ≤ C' * Real.exp (-a' * L) := by
      have h := hbound err L hLpos hdiff hderiv herrL L le_rfl hDL
      exact (abs_le.mp h).2
    exact hmetric_le.trans herr_bound


noncomputable def sliceHStar (g : SmoothRiemannianMetric CylinderI CylinderCover)
    (phi : Diffeomorph CylinderI CylinderI CylinderCover CylinderCover ∞) :
    Tensor0SBundle.Tensor0SField (𝕜 := ℝ)
      (E := EuclideanSpace ℝ (Fin 2) × ℝ)
      (H := ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ) (I := CylinderI)
      (M := CylinderCover) ∞ 2 :=
  Tensor0SBundle.metricTensorField (I := CylinderI)
      (Diffeomorph.pullbackMetric g phi) -
    Tensor0SBundle.metricTensorField (I := CylinderI) cylinderCoverMetric

noncomputable def sliceChiStar (c : ℝ) (chi : CylinderCover → ℝ)
    (phi : Diffeomorph CylinderI CylinderI CylinderCover CylinderCover ∞) :
    CylinderCover → ℝ :=
  fun z => cylinderPotentialWith c (phi z) + chi (phi z) - cylinderPotentialWith c z

structure SliceGaugeSetup (c R : ℝ) (g : SmoothRiemannianMetric CylinderI CylinderCover)
    (chi : CylinderCover → ℝ)
    (phi : Diffeomorph CylinderI CylinderI CylinderCover CylinderCover ∞) : Prop where
  idOff : ∀ z : CylinderCover, ¬ sliceDomain c (R - 1 / 2) z → phi z = z
  maps : ∀ z : CylinderCover, sliceDomain c R z → sliceDomain c R (phi z)
  equivariant : ∀ kind : CylinderKind, IsDeckInvolutionKind kind →
    DataInvariantUnder kind g chi →
    ∀ z : CylinderCover, phi (CylinderKind.deckMap kind z) =
      CylinderKind.deckMap kind (phi z)
  centering : axialCentering c
    (fun z => traceAtBase (fun y => sliceHStar g phi y) z) (sliceChiStar c chi phi) = 0
  divergence : ∀ z : CylinderCover, sliceDomain c (R - 1) z →
    weightedDivergence02Cyl cylinderCoverMetric (cylinderPotentialWith c)
      (sliceHStar g phi) z = 0

structure SliceGaugeEstimates (c : ℝ) (k : ℕ) (β : NNReal) (A C R δ : ℝ)
    (g : SmoothRiemannianMetric CylinderI CylinderCover) (chi : CylinderCover → ℝ)
    (phi : Diffeomorph CylinderI CylinderI CylinderCover CylinderCover ∞) : Prop where
  metricBound : Tensor02CkBetaSmall (sliceDomain c R) k β (C * R ^ A * δ)
    (fun z => sliceHStar g phi z)
  potentialBound : CkBetaSmall (sliceDomain c R) k β (C * R ^ A * δ)
    (sliceChiStar c chi phi)
  centering : axialCentering c
    (fun z => traceAtBase (fun y => sliceHStar g phi y) z) (sliceChiStar c chi phi) = 0
  divergence : ∀ z : CylinderCover, sliceDomain c (R - 1) z →
    weightedDivergence02Cyl cylinderCoverMetric (cylinderPotentialWith c)
      (sliceHStar g phi) z = 0
  h1Bound : weightedH1Norm c
    (weightedDivergence02Cyl cylinderCoverMetric (cylinderPotentialWith c)
      (sliceHStar g phi)) ≤
      C * R ^ A * δ * Real.exp (-(R - 1) ^ 2 / 8)

/-- Existence of the contraction gauge: the paper's Banach fixed point,
without the linear estimate. -/
def NonlinearSliceExistenceCore : Prop :=
  ∀ (c : ℝ) (_hc : 0 < c) (k : ℕ) (_hk : 4 ≤ k) (β : NNReal)
    (_hβ0 : 0 < β) (_hβ : β < 1),
    ∃ A C R0 : ℝ, 0 < C ∧ 0 < A ∧ 2 * Real.sqrt c + 2 < R0 ∧
      ∀ (δ : ℝ), 0 ≤ δ → ∀ (R : ℝ), R0 ≤ R → δ ≤ C⁻¹ * R ^ (-A) →
        ∀ (g : SmoothRiemannianMetric CylinderI CylinderCover)
          (chi : CylinderCover → ℝ),
          (∀ z : CylinderCover, R < 2 * Real.sqrt (z.2 ^ 2 / 4 + c) →
            g.inner z = cylinderCoverMetric.inner z ∧ chi z = 0) →
          Tensor02CkBetaSmall (sliceDomain c R) (k + 3) β δ
            (fun z => Tensor0SBundle.metricTensorField (I := CylinderI) g z -
              Tensor0SBundle.metricTensorField (I := CylinderI) cylinderCoverMetric z) →
          CkBetaSmall (sliceDomain c R) (k + 3) β δ chi →
          ∃ phi : Diffeomorph CylinderI CylinderI CylinderCover CylinderCover ∞,
            SliceGaugeSetup c R g chi phi

/-- The linear weighted-divergence inverse and its polynomial `C^{k,β}` and
`H^1` estimates, applied to any gauge satisfying the fixed-point properties. -/
def WeightedDivergenceInverseCore : Prop :=
  ∀ (c : ℝ) (_hc : 0 < c) (k : ℕ) (_hk : 4 ≤ k) (β : NNReal)
    (_hβ0 : 0 < β) (_hβ : β < 1) (A C : ℝ), 0 < C → 0 < A →
    ∀ (δ : ℝ), 0 ≤ δ → ∀ (R : ℝ),
      ∀ (g : SmoothRiemannianMetric CylinderI CylinderCover)
        (chi : CylinderCover → ℝ)
        (phi : Diffeomorph CylinderI CylinderI CylinderCover CylinderCover ∞),
        (∀ z : CylinderCover, R < 2 * Real.sqrt (z.2 ^ 2 / 4 + c) →
          g.inner z = cylinderCoverMetric.inner z ∧ chi z = 0) →
        Tensor02CkBetaSmall (sliceDomain c R) (k + 3) β δ
          (fun z => Tensor0SBundle.metricTensorField (I := CylinderI) g z -
            Tensor0SBundle.metricTensorField (I := CylinderI) cylinderCoverMetric z) →
        CkBetaSmall (sliceDomain c R) (k + 3) β δ chi →
        SliceGaugeSetup c R g chi phi →
        SliceGaugeEstimates c k β A C R δ g chi phi

theorem propNonlinearInteriorSlice_of_localCores
    (hex : NonlinearSliceExistenceCore) (hinv : WeightedDivergenceInverseCore) :
    PropNonlinearInteriorSliceStatement := by
  intro c hc k hk β hβ0 hβ
  obtain ⟨A, C, R0, hC, hA, hR0, hex'⟩ := hex c hc k hk β hβ0 hβ
  refine ⟨A, C, R0, hC, hA, hR0, ?_⟩
  intro δ hδ R hR hsmall g chi hout hsmallG hsmallChi
  obtain ⟨phi, hsetup⟩ := hex' δ hδ R hR hsmall g chi hout hsmallG hsmallChi
  obtain ⟨hm, hp, hc, hd, hh1⟩ := hinv c hc k hk β hβ0 hβ A C hC hA
    δ hδ R g chi phi hout hsmallG hsmallChi hsetup
  exact ⟨phi, hsetup.idOff, hsetup.maps, hm, hp, hc, hd, hh1, hsetup.equivariant⟩



structure GaugeFamilySetup (c : ℝ) (R : ℝ → ℝ)
    (g : ℝ → SmoothRiemannianMetric CylinderI CylinderCover)
    (w : ℝ → CylinderCover → CylinderCover)
    (φ : ℝ → Diffeomorph CylinderI CylinderI CylinderCover CylinderCover ∞) : Prop where
  graph : ∀ s z, w s z = φ s z
  idOff : ∀ (s : ℝ) (z : CylinderCover), ¬ sliceDomain c (R s - 1 / 2) z → φ s z = z
  maps : ∀ (s : ℝ) (z : CylinderCover), sliceDomain c (R s) z → sliceDomain c (R s) (w s z)
  divergence : ∀ (s : ℝ) (z : CylinderCover), sliceDomain c (R s - 1) z →
    weightedDivergence02Cyl cylinderCoverMetric (cylinderPotentialWith c)
      (sliceHStar (g s) (φ s)) z = 0
  pointwiseSmooth : ∀ z : CylinderCover, ContMDiff 𝓘(ℝ, ℝ) CylinderI ∞ (fun s => w s z)

def GaugeFamilyBounds (c : ℝ) (k : ℕ) (β : NNReal) (A : ℝ) (Rstar : ℝ)
    (R : ℝ → ℝ) (g : ℝ → SmoothRiemannianMetric CylinderI CylinderCover)
    (w : ℝ → CylinderCover → CylinderCover) (δ : ℝ) : Prop :=
  ∃ C' : ℝ, 0 ≤ C' ∧
    (∀ s : ℝ,
      CkBetaSmall (sliceDomain c (R s)) (k + 2) β
        (C' * Rstar ^ A * (1 + |deriv R s|) * δ)
        (fun z => (riemannianEDistOf (I := CylinderI) cylinderCoverMetric (w s z) z).toReal)) ∧
    (∀ s : ℝ,
      CkBetaSmall (sliceDomain c (R s)) (k + 2) β
        (C' * Rstar ^ A * (1 + |deriv R s|) * δ)
        (fun z => deriv (fun t => (riemannianEDistOf (I := CylinderI)
          cylinderCoverMetric (w t z) z).toReal) s)) ∧
    (∀ s : ℝ, Tensor02CkBetaSmall
      (sliceDomain c (R s)) (k + 2) β
      (C' * Rstar ^ A * (1 + |deriv R s|) * δ)
      (fun z => Tensor0SBundle.metricTensorField (I := CylinderI) (g s) z -
        Tensor0SBundle.metricTensorField (I := CylinderI) cylinderCoverMetric z))

/-- Existence of a family of divergence gauges, one slice at a time. -/
def GaugeFamilyExistenceCore : Prop :=
  ∀ (c : ℝ) (_hc : 0 < c) (k : ℕ) (_hk : 4 ≤ k) (β : NNReal)
    (_hβ0 : 0 < β) (_hβ : β < 1) (Rstar : ℝ) (_hR : 0 < Rstar)
    (R : ℝ → ℝ) (_hR1 : ∀ s, |R s - Rstar| ≤ 1 / 4)
    (_hRdiff : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 R)
    (A C : ℝ) (_hC : 0 < C) (_hA : 0 < A)
    (g : ℝ → SmoothRiemannianMetric CylinderI CylinderCover)
    (chi : ℝ → CylinderCover → ℝ) (δ : ℝ) (_hδ : 0 ≤ δ)
    (_hsmall : δ ≤ C⁻¹ * Rstar ^ (-A))
    (_hsmallG : ∀ s, Tensor02CkBetaSmall
      (sliceDomain c (R s)) (k + 4) β δ
      (fun z => Tensor0SBundle.metricTensorField (I := CylinderI) (g s) z -
        Tensor0SBundle.metricTensorField (I := CylinderI) cylinderCoverMetric z))
    (_hsmallChi : ∀ s, CkBetaSmall (sliceDomain c (R s)) (k + 4) β δ
      (fun z => chi s z))
    (_hdata : ∀ s, ContMDiff CylinderI 𝓘(ℝ, ℝ) ∞ (chi s))
    (_hC1chi : ∀ s z, DifferentiableAt ℝ (fun t => chi t z) s)
    (_hC1g : ∀ s z (v w : TangentSpace CylinderI z),
      DifferentiableAt ℝ (fun t => (g t).inner z v w) s),
    ∃ (w : ℝ → CylinderCover → CylinderCover)
      (φ : ℝ → Diffeomorph CylinderI CylinderI CylinderCover CylinderCover ∞),
      GaugeFamilySetup c R g w φ

/-- Differentiability in the family parameter, with the polynomial derivative
bound, separated from the slice-by-slice existence. -/
def GaugeFamilyIFTCore : Prop :=
  ∀ (c : ℝ) (_hc : 0 < c) (k : ℕ) (_hk : 4 ≤ k) (β : NNReal)
    (_hβ0 : 0 < β) (_hβ : β < 1) (Rstar : ℝ) (_hR : 0 < Rstar)
    (R : ℝ → ℝ) (_hR1 : ∀ s, |R s - Rstar| ≤ 1 / 4)
    (_hRdiff : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 R)
    (A C : ℝ) (_hC : 0 < C) (_hA : 0 < A)
    (g : ℝ → SmoothRiemannianMetric CylinderI CylinderCover)
    (chi : ℝ → CylinderCover → ℝ) (δ : ℝ) (_hδ : 0 ≤ δ)
    (_hsmall : δ ≤ C⁻¹ * Rstar ^ (-A))
    (_hsmallG : ∀ s, Tensor02CkBetaSmall
      (sliceDomain c (R s)) (k + 4) β δ
      (fun z => Tensor0SBundle.metricTensorField (I := CylinderI) (g s) z -
        Tensor0SBundle.metricTensorField (I := CylinderI) cylinderCoverMetric z))
    (_hsmallChi : ∀ s, CkBetaSmall (sliceDomain c (R s)) (k + 4) β δ
      (fun z => chi s z))
    (_hdata : ∀ s, ContMDiff CylinderI 𝓘(ℝ, ℝ) ∞ (chi s))
    (_hC1chi : ∀ s z, DifferentiableAt ℝ (fun t => chi t z) s)
    (_hC1g : ∀ s z (v w : TangentSpace CylinderI z),
      DifferentiableAt ℝ (fun t => (g t).inner z v w) s)
    (w : ℝ → CylinderCover → CylinderCover)
    (φ : ℝ → Diffeomorph CylinderI CylinderI CylinderCover CylinderCover ∞),
    GaugeFamilySetup c R g w φ → GaugeFamilyBounds c k β A Rstar R g w δ

theorem sec06DivergenceGaugeFamily_of_localCores
    (hex : GaugeFamilyExistenceCore) (hift : GaugeFamilyIFTCore) :
    Sec06DivergenceGaugeFamilyStatement := by
  intro c hc k hk β hβ0 hβ Rstar hRstar R hR1 hRdiff A C hC hA g chi δ hδ
    hsmall hsmallG hsmallChi hdata hC1chi hC1g
  obtain ⟨w, φ, hsetup⟩ := hex c hc k hk β hβ0 hβ Rstar hRstar R hR1 hRdiff
    A C hC hA g chi δ hδ hsmall hsmallG hsmallChi hdata hC1chi hC1g
  obtain ⟨C', hC', hdist, hderiv, hmetric⟩ := hift c hc k hk β hβ0 hβ
    Rstar hRstar R hR1 hRdiff A C hC hA g chi δ hδ hsmall hsmallG hsmallChi
    hdata hC1chi hC1g w φ hsetup
  have hidOff : ∀ (s : ℝ) (z : CylinderCover),
      ¬ sliceDomain c (R s - 1 / 2) z → w s z = z := by
    intro s z h
    rw [hsetup.graph s z]
    exact hsetup.idOff s z h
  exact ⟨C', hC', w, ⟨φ, hsetup.graph, hsetup.idOff, hsetup.divergence⟩,
    hsetup.pointwiseSmooth, hidOff, hsetup.maps, hdist, hderiv, hmetric⟩



/-- The global equation `b = 2 sqrt (f-c)` is strictly stronger than the
band-local equation used in the paper.  Take the natural extension
`f = c + b^2/4`, `b x = x_0`; on a band with `b > 0` the equation holds,
while at a point with `b < 0` it fails. -/
theorem global_b_equation_too_strong :
    ∃ (b f : E3 → ℝ) (c L D : ℝ), 0 < L ∧ 0 < D ∧
      (∀ x : E3, L ≤ b x → b x ≤ L + D →
        b x = 2 * Real.sqrt (f x - c)) ∧
      ¬ (∀ x : E3, b x = 2 * Real.sqrt (f x - c)) := by
  let b : E3 → ℝ := fun x => x 0
  let f : E3 → ℝ := fun x => (b x) ^ 2 / 4
  refine ⟨b, f, 0, 1, 1, by norm_num, by norm_num, ?_, ?_⟩
  · intro x hx1 hx2
    have hb : 0 ≤ b x := by linarith
    have hsq : (b x) ^ 2 / 4 = (b x / 2) ^ 2 := by ring
    dsimp [f]
    rw [sub_zero, hsq, Real.sqrt_sq_eq_abs,
      abs_of_nonneg (by linarith : 0 ≤ b x / 2)]
    ring
  · intro h
    let p : E3 := EuclideanSpace.single 0 (-1)
    have hp : b p = -1 := by
      dsimp [b, p]
      simp
    have hcontra := h p
    rw [hp] at hcontra
    dsimp [f] at hcontra
    rw [hp] at hcontra
    norm_num at hcontra



/-- Faithful band-local repair of `PropOutwardDriftStatement`: the potential
equation is required only on the band, as in the manuscript. -/
def PropOutwardDriftFixedStatement (M : Type u) [TopologicalSpace M]
    [ChartedSpace E3 M] [IsManifold Sec05RestI3 ∞ M] [T2Space M] : Prop :=
  ∀ (D K m : ℝ), 0 < D → 1 ≤ K → 0 < m → m < 1 →
    ∀ κ : ℝ, 0 < κ → κ < 1 / 4 →
      ∃ C L0 : ℝ, 0 ≤ C ∧ ∀ (ε : ℝ), 0 ≤ ε → ε ≤ 1 →
      ∀ (c L : ℝ) (g : SmoothRiemannianMetric Sec05RestI3 M) (f b : M → ℝ),
        IsRiemannianBand (M := M) g b L D →
        (∀ x : M, L ≤ b x → b x ≤ L + D →
          b x = 2 * Real.sqrt (f x - c)) →
        (∀ x : M, L ≤ b x → b x ≤ L + D →
          m ≤ normGrad g b x ∧ normGrad g b x ≤ m⁻¹) →
        (∀ x : M, L ≤ b x → b x ≤ L + D → normRm g x + normNablaRic g x ≤ K) →
        (∀ x : M, L ≤ b x → b x ≤ L + D →
          (Finset.range 4).sum (fun j => normSolitonDefectJet g f j x) ≤ ε) →
        L0 ≤ L → ∀ x : M, L ≤ b x → b x ≤ L + D →
          normNablaRic g x ≤ C * (boundaryNablaRic g b L + ε) +
            C * Real.exp (κ * (b x ^ 2 - (L + D) ^ 2))

/-- The faithful band-local repair implies the original global encoding. -/
theorem propOutwardDrift_of_fixed
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold Sec05RestI3 ∞ M] [T2Space M]
    (h : PropOutwardDriftFixedStatement M) :
    PropOutwardDriftStatement (M := M) := by
  intro D K m hD hK hm hm1 κ hκ hκ1
  obtain ⟨C, L0, hC, hrest⟩ := h D K m hD hK hm hm1 κ hκ hκ1
  refine ⟨C, L0, hC, ?_⟩
  intro ε hε hε1 c L g f b hband hbf hgrad hRm hPhi hL x hx1 hx2
  exact hrest ε hε hε1 c L g f b hband
    (fun y _ _ => hbf y) hgrad hRm hPhi hL x hx1 hx2

def LemLevelCollarMetricFixedStatement {M : Type u} [TopologicalSpace M]
    [ChartedSpace E3 M] [IsManifold Sec05RestI3 ∞ M] [T2Space M] [CompactSpace M] : Prop :=
  ∀ (g : SmoothRiemannianMetric Sec05RestI3 M) (f b : M → ℝ)
    (c D d a C : ℝ) (_ha : 0 < d) (_hd : d < D)
    (_haPos : 0 < a) (_hCPos : 0 < C),
    ∀ k : ℕ, ∃ C' : ℝ, 0 ≤ C' ∧ ∃ a' : ℝ, 0 < a' ∧ ∃ L0 : ℝ, 0 < L0 ∧
    ∀ L : ℝ, L0 ≤ L →
    IsRiemannianBand (M := M) g b L D →
    (∀ x : M, L ≤ b x → b x ≤ L + D → b x = 2 * Real.sqrt (f x - c)) →
    (∀ x : M, L ≤ b x → b x ≤ L + D →
      (Finset.range 4).sum (fun j => normSolitonDefectJet g f j x) ≤ C * Real.exp (-a * L)) →
    InnerLevelTensorSmall (M := M) g b L C a →
    (∀ x : M, L ≤ b x → b x ≤ L + D →
      ∀ j : ℕ, j ≤ k + 3 → normRm g x + normSolitonDefectJet g f j x ≤ C) →
    ∀ (Phi : PartialDiffeomorph CylinderI Sec05RestI3 CylinderCover M ∞),
      (∀ p : SphereTwo, ∀ x : ℝ, L ≤ x → x ≤ L + D - d →
        mfderiv 𝓘(ℝ, ℝ) Sec05RestI3 (fun t : ℝ => Phi (p, t)) x (1 : TangentSpace 𝓘(ℝ, ℝ) x) =
          (1 / normGrad g b (Phi (p, x)) ^ 2) •
            DifferentialGeometry.Geometry.Operator.gradFun (I := Sec05RestI3) g b (Phi (p, x))) →
      (∀ k' : ℕ, ∃ Ck : ℝ, 0 ≤ Ck ∧
        metricChartError (M := M) g Phi 1 (k' + 2) {z : CylinderCover | z.2 = L} ≤ Ck) →
      (∀ z : CylinderCover, L ≤ z.2 → z.2 ≤ L + D - d →
        z ∈ Phi.source ∧ b (Phi z) = z.2) →
      (∀ z w : CylinderCover, L ≤ z.2 → z.2 ≤ L + D - d →
        L ≤ w.2 → w.2 ≤ L + D - d → Phi z = Phi w → z = w) →
      (∀ p : SphereTwo,
        metricChartError (M := M) g Phi 1 0 ({(p, L)} : Set CylinderCover) ≤
          C * Real.exp (-a * L)) →
      (∀ (z : CylinderCover), L ≤ z.2 → z.2 ≤ L + D - d →
        f (Phi z) = c + z.2 ^ 2 / 4) ∧
      metricChartError (M := M) g Phi 1 k
        {z : CylinderCover | L ≤ z.2 ∧ z.2 ≤ L + D - d} ≤ C' * Real.exp (-a' * L)

/-- The fixed band-local level-collar statement implies the global encoding
in `Section06.lean`. -/
theorem lemLevelCollarMetric_of_fixed
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M]
    [IsManifold Sec05RestI3 ∞ M] [T2Space M] [CompactSpace M]
    (h : LemLevelCollarMetricFixedStatement (M := M)) :
    LemLevelCollarMetricStatement (M := M) := by
  intro g f b c D d a C ha hd haPos hCPos k
  obtain ⟨C', hC', a', ha', L0, hL0, hrest⟩ :=
    h g f b c D d a C ha hd haPos hCPos k
  refine ⟨C', hC', a', ha', L0, hL0, ?_⟩
  intro L hL hband hbf hInner hInnerSmall hRm Phi hflow hInitial hsource hb hinj
  exact hrest L hL hband (fun y _ _ => hbf y) hInner hInnerSmall hRm Phi
    hflow hInitial hsource hb hinj

end GenericTypeI
