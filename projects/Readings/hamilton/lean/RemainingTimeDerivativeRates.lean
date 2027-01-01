/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.TensorDerivativeAlong
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction.Endpoint
import DifferentialGeometry.Geometry.Exponential.MinimizingGeodesic
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Algebra
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
import Mathlib.Analysis.Calculus.MeanValue
import DifferentialGeometry.Geometry.Curvature.Metric.Defs
import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Product
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Scaling
import DifferentialGeometry.Geometry.Connection.MetricTrace.Iterated
import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.Curvature.Trace
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.MetricShift
import DifferentialGeometry.Geometry.Metric.Tensor.Scaling
import DifferentialGeometry.Geometry.Curvature.DimensionThree.RicciReaction
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
import DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature
import DifferentialGeometry.Geometry.Curvature.SectionalOrthonormalization
import Mathlib.Algebra.QuadraticDiscriminant
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
import DifferentialGeometry.Geometry.Metric.Scaling
import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.Metric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
import DifferentialGeometry.Geometry.Flow.RicciFlow.Scaling.Parabolic
import DifferentialGeometry.Geometry.Coordinates.Frame.ChangeOfBasis
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.EndpointRiemannNorm
import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.PositiveRicci.Blowup
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.CompleteGlobal
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.Trace
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

section
/-! # Interpolation of covariant derivatives along geodesics -/

open Set Filter Bundle DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open scoped Manifold ContDiff Topology

namespace RicciFlow.TensorInterpolation

/-- A derivative at the left endpoint is bounded by the size of a function at
both endpoints and a bound for its second derivative along the segment. -/
theorem norm_derivative_le_of_second_derivative_bound
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f df ddf : ℝ → V}
    {r A B : ℝ} (hr : 0 < r)
    (hf : ∀ t ∈ Icc 0 r, HasDerivAt f (df t) t)
    (hdf : ∀ t ∈ Icc 0 r, HasDerivAt df (ddf t) t)
    (h₂ : ∀ t ∈ Icc 0 r, ‖ddf t‖ ≤ B) (h₀ : ‖f 0‖ ≤ A) (hrf : ‖f r‖ ≤ A) :
    ‖df 0‖ ≤ 2 * A / r + B * r / 2 := by
  have hchange (t : ℝ) (ht : t ∈ Icc 0 r) : ‖df t - df 0‖ ≤ B * t := by
    simpa only [sub_zero] using norm_image_sub_le_of_norm_deriv_le_segment'
      (fun s hs => (hdf s hs).hasDerivWithinAt) (fun s hs => h₂ s (Ico_subset_Icc_self hs)) t ht
  let rem := fun t => f t - f 0 - t • df 0
  have hdrem (t : ℝ) (ht : t ∈ Icc 0 r) : HasDerivAt rem (df t - df 0) t := by
    simpa [rem, Pi.sub_def, id_def] using
      ((hf t ht).sub_const (f 0)).sub ((hasDerivAt_id t).smul_const (df 0))
  have hrem : ‖rem r‖ ≤ B * r ^ 2 / 2 := by
    apply image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := r)
      (fun t ht => (hdrem t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hdrem t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (B := fun t => B * t ^ 2 / 2) (B' := fun t => B * t)
    · simp [rem]
    · intro t
      have hpow := (((hasDerivAt_id t).pow 2).const_mul B).div_const 2
      convert hpow using 1
      · rfl
      · simp only [id_eq]
        ring
    · intro t ht
      exact hchange t (Ico_subset_Icc_self ht)
    · exact right_mem_Icc.mpr hr.le
  have hnorm : r * ‖df 0‖ ≤ 2 * A + B * r ^ 2 / 2 := by
    calc
      r * ‖df 0‖ = ‖r • df 0‖ := by rw [norm_smul, Real.norm_of_nonneg hr.le]
      _ = ‖(f r - f 0) - rem r‖ := by congr 1; dsimp [rem]; abel
      _ ≤ ‖f r - f 0‖ + ‖rem r‖ := norm_sub_le _ _
      _ ≤ ‖f r‖ + ‖f 0‖ + B * r ^ 2 / 2 := add_le_add (norm_sub_le _ _) hrem
      _ ≤ 2 * A + B * r ^ 2 / 2 := by linarith
  calc
    ‖df 0‖ ≤ (2 * A + B * r ^ 2 / 2) / r := (le_div_iff₀ hr).mpr (by rwa [mul_comm])
    _ = 2 * A / r + B * r / 2 := by field_simp
-- End of norm_derivative_le_of_second_derivative_bound

section AlongCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- Differentiating the evaluation of a smooth tensor on parallel fields along
a curve inserts its velocity in the first slot of the true covariant derivative. -/
theorem hasDerivAt_eval_parallel {s : ℕ} (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s)
    (γ : ℝ → M) (V : Fin s → (t : ℝ) → TangentSpace I (γ t)) (t : ℝ)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t)
    (hV : ∀ i, DifferentiableAt ℝ (chartRepAt (I := I) γ (V i) t) t)
    (hpar : ∀ i, covDerivAlong g γ (V i) t = 0) :
    HasDerivAt (fun u => A (γ u) (fun i => V i u))
      (covStep g s A (γ t) (Fin.cons (mfderiv 𝓘(ℝ, ℝ) I γ t 1) (fun i => V i t))) t := by
  have h := tensor_eval_deriv g A γ V t hγ hV
  have hz (i : Fin s) : A (γ t) (Function.update (fun a => V a t) i
      (covDerivAlong g γ (V i) t)) = 0 := by
    apply (A (γ t)).map_coord_zero (i := i)
    rw [Function.update_self, hpar]
  rw [covStep_apply]
  simpa only [hz, Finset.sum_const_zero, add_zero,
    Connection.LeviCivita_eq_leviCivitaConnectionOfMetric] using! h


variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def components {s : ℕ} {x : M}
    (e : ι → TangentSpace I x) (T : Tensor0SSpace s I x) :
    EuclideanSpace ℝ (Fin s → ι) :=
  (EuclideanSpace.equiv (Fin s → ι) ℝ).symm (fun a => T (fun j => e (a j)))

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] in
private theorem components_norm {s : ℕ} (g : SmoothRiemannianMetric I M) {x : M}
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (T : Tensor0SSpace s I x) :
    ‖components (I := I) b T‖ = √(normSq0S g x s T) := by
  rw [EuclideanSpace.norm_eq, normSq0S_identity_eq_sum_sq g x s b
    (metricInverseInBasis_of_orthonormal g b hb)]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] [Fintype ι] in
private theorem normSq_curry_basis_le [Finite ι] {s : ℕ} (g : SmoothRiemannianMetric I M) {x : M}
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (T : Tensor0SSpace (s + 1) I x) (i : ι) :
    normSq0S g x s (tensor0SCurry s x T (b i)) ≤ normSq0S g x (s + 1) T := by
  let := Fintype.ofFinite ι
  rw [← normSq0S_curry_sum g x s b (metricInverseInBasis_of_orthonormal g b hb) T]
  apply Finset.single_le_sum (f := fun j : ι => normSq0S g x s (tensor0SCurry s x T (b j)))
    (fun j _ => ?_) (Finset.mem_univ i)
  rw [normSq0S_identity_eq_sum_sq g x s b (metricInverseInBasis_of_orthonormal g b hb)]
  positivity

private theorem hasDerivAt_euclidean {κ : Type*} [Finite κ]
    {f : ℝ → κ → ℝ} {v : κ → ℝ} {t : ℝ} (h : ∀ i, HasDerivAt (fun u => f u i) (v i) t) :
    letI := Fintype.ofFinite κ
    HasDerivAt (fun u => (EuclideanSpace.equiv κ ℝ).symm (f u))
      ((EuclideanSpace.equiv κ ℝ).symm v) t := by
  let := Fintype.ofFinite κ
  exact (EuclideanSpace.equiv κ ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pi.mpr h)

open Variation

omit [CompleteSpace E] [T2Space M] [Fintype ι] in
private theorem exists_parallel_basis_at {r t : ℝ} (hr : 0 < r) (ht : t ∈ Icc 0 r)
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I 2 γ)
    (b : Module.Basis ι ℝ (TangentSpace I (γ 0)))
    (hb : ∀ i j, g.inner (γ 0) (b i) (b j) = if i = j then 1 else 0) :
    ∃ c : Module.Basis ι ℝ (TangentSpace I (γ t)),
      (∀ i, c i = parallelTransportSectionOnIcc g γ hγ hr (b i) t) ∧
      (∀ i j, g.inner (γ t) (c i) (c j) = if i = j then 1 else 0) := by
  rcases ht.1.eq_or_lt with heq | hpos
  · subst t
    exact ⟨b, fun _ => (parallelTransportSectionOnIcc_initial ..).symm, hb⟩
  · let P := parallelTransportLinearEquivOnIcc g γ hγ hpos
    refine ⟨b.map P, ?_, ?_⟩
    · intro i
      exact parallelTransportSectionOnIcc_eq_of_mem g γ hγ hpos hr (b i)
        ⟨hpos.le, le_rfl⟩ ht
    · intro i j
      exact (parallelTransportLinearEquivOnIcc_inner g γ hγ hpos (b i) (b j)).trans (hb i j)


omit [Fintype ι] in
/-- Along a geodesic whose initial velocity is a member of an orthonormal
basis, Taylor's estimate bounds the full Hilbert–Schmidt norm of the directional
covariant derivative. Only the tensor at the two endpoints and the covariant
Hessian along this one geodesic occur on the right. -/
theorem directional_norm_le_along_geodesic [Finite ι] {s : ℕ}
    (g : SmoothRiemannianMetric I M)
    (T : Tensor0SField (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s)
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I 2 γ) (hgeo : IsGeodesic g γ)
    (b : Module.Basis ι ℝ (TangentSpace I (γ 0)))
    (hb : ∀ i j, g.inner (γ 0) (b i) (b j) = if i = j then 1 else 0)
    (i : ι) (hv : mfderiv 𝓘(ℝ, ℝ) I γ 0 1 = b i)
    {r A B : ℝ} (hr : 0 < r)
    (h₀ : √(normSq0S g (γ 0) s (T (γ 0))) ≤ A)
    (h₁ : √(normSq0S g (γ r) s (T (γ r))) ≤ A)
    (h₂ : ∀ t ∈ Icc 0 r, √(normSq0S g (γ t) (s + 2)
      (covStep g (s + 1) (covStep g s T) (γ t))) ≤ B) :
    √(normSq0S g (γ 0) s (tensor0SCurry s (γ 0) (covStep g s T (γ 0)) (b i))) ≤
      2 * A / r + B * r / 2 := by
  let := Fintype.ofFinite ι
  let V := fun j : ι => parallelTransportSectionOnIcc g γ hγ hr (b j)
  let vel := fun t : ℝ => mfderiv 𝓘(ℝ, ℝ) I γ t 1
  have hVdiff (j : ι) (t : ℝ) (ht : t ∈ Icc 0 r) :
      DifferentiableAt ℝ (chartRepAt (I := I) γ (V j) t) t :=
    parallelTransportSectionOnIcc_differentiableAt g γ hγ hr (b j) ht
  have hVpar (j : ι) (t : ℝ) (ht : t ∈ Icc 0 r) : covDerivAlong g γ (V j) t = 0 :=
    parallelTransportSectionOnIcc_covDerivAlong g γ hγ hr (b j) ht
  have hveldiff (t : ℝ) : DifferentiableAt ℝ (chartRepAt (I := I) γ vel t) t :=
    MFDerivAlongCurve.velocity_coord_diff γ t (hγ t)
  have hvelpar (t : ℝ) : covDerivAlong g γ vel t = 0 :=
    covDerivAlong_velocity_eq_zero_of_hasGeodesicEquationAt_C2 g γ t (hγ t) (hgeo t)
  have hvel (t : ℝ) (ht : t ∈ Icc 0 r) : vel t = V i t :=
    parallel_transport_unique_of_eq_at_point g γ le_rfl hγ vel (V i)
      (fun u _ => hveldiff u) (hVdiff i) (fun u _ => hvelpar u) (hVpar i)
      (left_mem_Icc.mpr hr.le) (by simpa [V, vel] using hv) t ht
  let dT := covStep g s T
  let ddT := covStep g (s + 1) dT
  let D := fun t => tensor0SCurry s (γ t) (dT (γ t)) (vel t)
  let DD := fun t =>
    tensor0SCurry s (γ t) (tensor0SCurry (s + 1) (γ t) (ddT (γ t)) (vel t)) (vel t)
  let f := fun t => components (I := I) (fun j => V j t) (T (γ t))
  let df := fun t => components (I := I) (fun j => V j t) (D t)
  let ddf := fun t => components (I := I) (fun j => V j t) (DD t)
  have hf (t : ℝ) (ht : t ∈ Icc 0 r) : HasDerivAt f (df t) t := by
    apply hasDerivAt_euclidean
    intro a
    change HasDerivAt (fun u => T (γ u) (fun k => V (a k) u)) ((D t) (fun k => V (a k) t)) t
    dsimp only [D]
    rw [tensor0S_curry_apply_cons]
    exact hasDerivAt_eval_parallel g T γ (fun k => V (a k)) t
      ((hγ t).mdifferentiableAt (by decide)) (fun k => hVdiff (a k) t ht)
      (fun k => hVpar (a k) t ht)
  have hdf (t : ℝ) (ht : t ∈ Icc 0 r) : HasDerivAt df (ddf t) t := by
    apply hasDerivAt_euclidean
    intro a
    change HasDerivAt (fun u => (D u) (fun k => V (a k) u)) ((DD t) (fun k => V (a k) t)) t
    simp only [D, DD, tensor0S_curry_apply_cons]
    let W : Fin (s + 1) → (u : ℝ) → TangentSpace I (γ u) := Fin.cons vel (fun k => V (a k))
    have hWdiff (k : Fin (s + 1)) : DifferentiableAt ℝ (chartRepAt (I := I) γ (W k) t) t := by
      exact Fin.cases (hveldiff t) (fun j => hVdiff (a j) t ht) k
    have hWpar (k : Fin (s + 1)) : covDerivAlong g γ (W k) t = 0 := by
      exact Fin.cases (hvelpar t) (fun j => hVpar (a j) t ht) k
    have hW (u : ℝ) : (fun k => W k u) = Fin.cons (vel u) (fun k => V (a k) u) := by
      funext k
      exact Fin.cases rfl (fun j => rfl) k
    simpa only [hW] using! hasDerivAt_eval_parallel g dT γ W t
      ((hγ t).mdifferentiableAt (by decide)) hWdiff hWpar
  have hframe (t : ℝ) (ht : t ∈ Icc 0 r) :
      ∃ c : Module.Basis ι ℝ (TangentSpace I (γ t)), (⇑c = fun j => V j t) ∧
        ∀ j k, g.inner (γ t) (c j) (c k) = if j = k then 1 else 0 := by
    obtain ⟨c, hc, hon⟩ := exists_parallel_basis_at hr ht g γ hγ b hb
    exact ⟨c, funext hc, hon⟩
  have hf_norm (t : ℝ) (ht : t ∈ Icc 0 r) : ‖f t‖ = √(normSq0S g (γ t) s (T (γ t))) := by
    obtain ⟨c, hc, hon⟩ := hframe t ht
    simpa only [f, ← hc] using components_norm g c hon (T (γ t))
  have hddf (t : ℝ) (ht : t ∈ Icc 0 r) : ‖ddf t‖ ≤ B := by
    obtain ⟨c, hc, hon⟩ := hframe t ht
    have hv' : vel t = c i := (hvel t ht).trans (congrFun hc i).symm
    change ‖components (I := I) (fun j => V j t) (DD t)‖ ≤ B
    rw [← hc, components_norm g c hon]
    dsimp only [DD]
    rw [hv']
    refine (Real.sqrt_le_sqrt (le_trans (normSq_curry_basis_le g c hon _ i)
      (normSq_curry_basis_le g c hon _ i))).trans (h₂ t ht)
  have hmain := norm_derivative_le_of_second_derivative_bound hr hf hdf hddf
    ((hf_norm 0 (left_mem_Icc.mpr hr.le)).trans_le h₀)
    ((hf_norm r (right_mem_Icc.mpr hr.le)).trans_le h₁)
  have hV0 : (fun j => V j 0) = ⇑b := by funext j; exact parallelTransportSectionOnIcc_initial ..
  change ‖components (I := I) (fun j => V j 0) (D 0)‖ ≤ _ at hmain
  simpa only [hV0, components_norm g b hb, D, vel, hv, dT] using hmain
-- End of directional_norm_le_along_geodesic

variable [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [CompleteSpace E] in
private theorem smooth_geodesic_of_complete (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (x : M) (v : TangentSpace I x) :
    ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 2 γ ∧ IsGeodesic g γ ∧ γ 0 = x ∧
      (mfderiv 𝓘(ℝ, ℝ) I γ 0 1 : E) = (v : E) := by
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x u w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M := (EMetricSpace.ofRiemannianMetric I M).toPseudoEMetricSpace
  let : CompleteSpace M := hg.complete
  have hnorm : IsMetricNorm (I := I) g :=
    fun p w => tensor0SBundle_enorm_eq_riemannianBundle_enorm g p w
  obtain ⟨γ, hgeo, hstart, hv, hcont⟩ :=
    Exponential.exists_complete_geodesic_at_velocity g hnorm x v
  exact ⟨γ, (Exponential.isGeodesic_contMDiff g hgeo hcont).of_le (by decide), hgeo, hstart, hv⟩

/-- On a complete positive-dimensional Riemannian manifold, uniform bounds on a
tensor and its full second covariant derivative control its first derivative at
every point, for every positive trial length. All three norms are Hilbert–Schmidt. -/
theorem gradient_norm_le_of_complete {s : ℕ} (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g)
    (T : Tensor0SField (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s)
    {A B : ℝ} (hT : ∀ y, √(normSq0S g y s (T y)) ≤ A)
    (hH : ∀ y, √(normSq0S g y (s + 2) (covStep g (s + 1) (covStep g s T) y)) ≤ B)
    (x : M) {r : ℝ} (hr : 0 < r) :
    √(normSq0S g x (s + 1) (covStep g s T x)) ≤
      √(Module.finrank ℝ E : ℝ) * (2 * A / r + B * r / 2) := by
  classical
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  let d := 2 * A / r + B * r / 2
  have hd : 0 ≤ d := by
    have hA := (Real.sqrt_nonneg _).trans (hT x)
    have hB := (Real.sqrt_nonneg _).trans (hH x)
    dsimp only [d]
    positivity
  have hdir (i) : √(normSq0S g x s (tensor0SCurry s x (covStep g s T x) (b i))) ≤ d := by
    obtain ⟨γ, hγ, hgeo, hstart, hv⟩ := smooth_geodesic_of_complete g hg x (b i)
    subst x
    exact directional_norm_le_along_geodesic g T γ hγ hgeo b hb i hv hr
      (hT _) (hT _) (fun t _ => hH _)
  have hs : normSq0S g x (s + 1) (covStep g s T x) ≤ (Module.finrank ℝ E : ℝ) * d ^ 2 := by
    rw [← normSq0S_curry_sum g x s b (metricInverseInBasis_of_orthonormal g b hb)]
    calc
      _ ≤ ∑ i : Fin (Module.finrank ℝ (TangentSpace I x)), d ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have hsq := sq_le_sq' ((neg_nonpos.mpr hd).trans (Real.sqrt_nonneg _)) (hdir i)
        simpa only [Real.sq_sqrt (normSq0S_nonneg ..)] using hsq
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rfl
  simpa only [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hd] using Real.sqrt_le_sqrt hs
-- End of gradient_norm_le_of_complete

end AlongCurve

end RicciFlow.TensorInterpolation
end

section
/-! # Contracted Bianchi and the gradient of the trace-free Ricci tensor -/

open Bundle DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open Curvature Connection Operator
open scoped Manifold ContDiff

namespace RicciFlow.TraceFreeRicci

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- In an orthonormal basis, tracing the first two slots sums their diagonal. -/
theorem trace_eq_sum_diagonal {s : ℕ} (g : SmoothRiemannianMetric I M)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {x : M}
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (S : Tensor0SSpace (s + 2) I x) (v : Fin s → TangentSpace I x) :
    metricTraceFirstTwo0SAt g S v = ∑ i, S (metricTraceInput (b i) (b i) v) := by
  rw [metricTraceFirstTwo0SAt_eq_sum_basis g b _ (metricInverseInBasis_of_orthonormal g b hb)]
  unfold metricTrace0S2InBasis
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i, identityInvMetric_apply_self, one_mul]
  · intro j _ hji
    rw [identityInvMetric, diagonalInvMetric_eq_zero_of_ne hji.symm, zero_mul]
  · simp

/-- The Hilbert–Schmidt norm squared of a trace costs at most the dimension,
independently of the rank of the remaining tensor. -/
theorem normSq_trace_le_finrank_mul {s : ℕ} (g : SmoothRiemannianMetric I M) (x : M)
    (S : Tensor0SSpace (s + 2) I x) :
    normSq0S g x s (metricTraceFirstTwo0STensor g S) ≤
      (Module.finrank ℝ E : ℝ) * normSq0S g x (s + 2) S := by
  classical
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  let ι := Fin (Module.finrank ℝ (TangentSpace I x))
  let d : ℝ := Module.finrank ℝ E
  let c := fun (i j : ι) (a : Fin s → ι) => S (metricTraceInput (b i) (b j) (fun k => b (a k)))
  have hs : normSq0S g x (s + 2) S = ∑ i : ι, ∑ j : ι, ∑ a : Fin s → ι, c i j a ^ 2 := by
    rw [normSq0S_identity_eq_sum_sq g x _ b (metricInverseInBasis_of_orthonormal g b hb),
      sum_fin_succ_fun (s + 1)]
    apply Finset.sum_congr rfl
    intro i _
    rw [sum_fin_succ_fun s]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro a _
    congr 2
    rw [component0S_apply]
    dsimp only [c]
    congr 1
    funext k
    exact Fin.cases rfl (fun m => Fin.cases rfl (fun _ => rfl) m) k
  have hcs (a : Fin s → ι) : (∑ i : ι, c i i a) ^ 2 ≤ d * ∑ i : ι, c i i a ^ 2 := by
    have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1 : ℝ)) (fun i => c i i a)
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, d, ι] using! hh
  rw [hs, normSq0S_identity_eq_sum_sq g x s b (metricInverseInBasis_of_orthonormal g b hb)]
  calc
    _ = ∑ a : Fin s → ι, (∑ i : ι, c i i a) ^ 2 := by
      apply Finset.sum_congr rfl
      intro a _
      rw [component0S_apply, metricTraceFirstTwo0STensor_apply, trace_eq_sum_diagonal g b hb]
    _ ≤ ∑ a : Fin s → ι, d * ∑ i : ι, c i i a ^ 2 := Finset.sum_le_sum fun a _ => hcs a
    _ = d * ∑ i : ι, ∑ a : Fin s → ι, c i i a ^ 2 := by rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply Finset.sum_le_sum
      intro i _
      exact Finset.single_le_sum (f := fun j : ι => ∑ a : Fin s → ι, c i j a ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
-- End of normSq_trace_le_finrank_mul

variable [CompleteSpace E] [T2Space M]

/-- The trace-free Ricci tensor in dimension three as a smooth covariant
two-tensor field. The factor is fixed at one third. -/
noncomputable def field (g : SmoothRiemannianMetric I M) :
    Tensor0SField (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2 :=
  metricRicci g - (1 / 3 : ℝ) •
    tensor0SFieldSmulByFun (n := (∞ : WithTop ℕ∞)) (s := 2) (metricScalarAt g)
      (metricScalar_smooth g) (metricTensorField g)

theorem field_apply (g : SmoothRiemannianMetric I M) (x : M) :
    field g x = metricRicciAt g x - (metricScalarAt g x / 3) • metricTensorField g x := by
  simp only [field, ContMDiffSection.coe_sub, Pi.sub_apply, ContMDiffSection.coe_smul,
    Pi.smul_apply, metricRicci_apply, tensor0SField_smulByFun_apply, smul_smul]
  ring_nf

private theorem derivative_scalar_metric (g : SmoothRiemannianMetric I M) :
    covStep g 2 (tensor0SFieldSmulByFun (n := (∞ : WithTop ℕ∞)) (s := 2) (metricScalarAt g)
      (metricScalar_smooth g) (metricTensorField g)) =
      MultilinearSection.product (n := (∞ : WithTop ℕ∞)) (s := 1) (q := 2)
        (duSec (metricScalarAt g) (metricScalar_smooth g)) (metricTensorField g) := by
  apply Tensor0SBundle.totalNabla0SRealizes_unique
    (PDE.RicciFlow.iterCov_realizes g _ 0)
  apply nabla_smul_metric (leviCivitaConnectionOfMetric g) g
    (leviCivitaConnectionOfMetric_isMetricCompatible g) (metricScalarAt g) (metricScalar_smooth g)
  intro p v
  rw [duSec_apply, differential1FormFun_apply_eq_mvfderiv]

private theorem derivative_scalar_metric_component (g : SmoothRiemannianMetric I M) (x : M)
    (u v w : TangentSpace I x) :
    covStep g 2 (tensor0SFieldSmulByFun (n := (∞ : WithTop ℕ∞)) (s := 2) (metricScalarAt g)
      (metricScalar_smooth g) (metricTensorField g))
      x (vec3 u v w) =
    differential1FormFun (I := I) (metricScalarAt g) x (fun _ : Fin 1 => u) * g.inner x v w := by
  rw [derivative_scalar_metric]
  change Bundle.continuousMultilinearMap.productFun
    (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 1 x
      ((duSec (metricScalarAt g) (metricScalar_smooth g)) x))
    (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x (metricTensorField g x)) (vec3 u v w) = _
  rw [Bundle.continuousMultilinearMap.product_fun_apply]
  congr 1

/-- Contracted Bianchi in the trace-free form used on a three-dimensional
record slice. The Ricci differential and metric compatibility are derived for
the given metric. The formula with the fixed one-third coefficient in fact
holds independently of its dimension. -/
theorem differential_eq_six_trace (g : SmoothRiemannianMetric I M) (x : M) :
    differential1FormFun (I := I) (metricScalarAt g) x =
      (6 : ℝ) • metricTraceFirstTwo0STensor g (covStep g 2 (field g) x) := by
  classical
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  apply ContinuousMultilinearMap.ext
  intro v
  let dR := differential1FormFun (I := I) (metricScalarAt g) x
  have hals (i) : metricTraceFirstTwo0SAt g (covStep g 2 (field g) x) (fun _ : Fin 1 => b i) =
      (1 / 6 : ℝ) * dR (fun _ : Fin 1 => b i) := by
    have hRic := metricRicci_divergence g x (b i)
    rw [trace_eq_sum_diagonal g b hb] at hRic
    rw [field, covStep_sub, covStep_smul, ContMDiffSection.coe_sub, Pi.sub_apply,
      ContMDiffSection.coe_smul, Pi.smul_apply, trace_eq_sum_diagonal g b hb]
    simp only [Tensor.RicciIdentity.metricTraceInput_one_eq_vec3] at hRic ⊢
    simp only [_root_.sub_apply, _root_.smul_apply,
      smul_eq_mul, derivative_scalar_metric_component g, hb, Finset.sum_sub_distrib]
    have hdiag : (∑ j, (1 / 3 : ℝ) *
        (dR (fun _ : Fin 1 => b j) * (if j = i then 1 else 0))) =
        (1 / 3 : ℝ) * dR (fun _ : Fin 1 => b i) := by simp
    change (∑ j, metricNablaRic g x (vec3 (b j) (b j) (b i))) - _ = _
    rw [hdiag, hRic]
    dsimp only [dR]
    ring
  have hlin (w : TangentSpace I x) :
      metricTraceFirstTwo0SAt g (covStep g 2 (field g) x) (fun _ : Fin 1 => w) =
        (1 / 6 : ℝ) * dR (fun _ : Fin 1 => w) := by
    let e := continuousMultilinearCurryFin1 ℝ (TangentSpace I x) ℝ
    have he := b.ext (f₂ := ((1 / 6 : ℝ) • e dR).toLinearMap)
      (f₁ := (e (metricTraceFirstTwo0STensor g (covStep g 2 (field g) x))).toLinearMap)
      (fun i => by
        change metricTraceFirstTwo0STensor _ _ _ = (1 / 6 : ℝ) * dR _
        rw [metricTraceFirstTwo0STensor_apply]
        exact hals i)
    rw [← metricTraceFirstTwo0STensor_apply]
    exact LinearMap.congr_fun he w
  have hv : v = fun _ : Fin 1 => v 0 := by funext i; fin_cases i; rfl
  rw [hv]
  change dR (fun _ : Fin 1 => v 0) =
    6 * metricTraceFirstTwo0STensor g (covStep g 2 (field g) x) (fun _ : Fin 1 => v 0)
  rw [metricTraceFirstTwo0STensor_apply, hlin]
  ring
-- End of differential_eq_six_trace

/-- The pointwise scalar-gradient estimate obtained by tracing the first two
slots of the derivative of the trace-free Ricci tensor. -/
theorem differential_norm_le (g : SmoothRiemannianMetric I M) (x : M) :
    √(normSq0S g x 1 (differential1FormFun (I := I) (metricScalarAt g) x)) ≤
      6 * √(Module.finrank ℝ E : ℝ) * √(normSq0S g x 3 (covStep g 2 (field g) x)) := by
  rw [differential_eq_six_trace, normSq0S_smul]
  have hh := Real.sqrt_le_sqrt (normSq_trace_le_finrank_mul g x (covStep g 2 (field g) x))
  rw [Real.sqrt_mul (Nat.cast_nonneg _)] at hh
  rw [Real.sqrt_mul (by norm_num)]
  rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6), mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (by norm_num)
-- End of differential_norm_le

end RicciFlow.TraceFreeRicci
end

section
/-! # Tracing the curvature Hessian on a three-dimensional slice -/

open Bundle DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor
open Curvature Connection Operator
open scoped Manifold ContDiff

noncomputable section

namespace RicciFlow.TraceFreeRicci

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompleteSpace E] [T2Space M]

/-- The sharp trace bound persists after covariant differentiation to any order. -/
theorem normSq_iterCov_trace_le {s : ℕ} (g : SmoothRiemannianMetric I M)
    (S : Tensor0SField (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (s + 2)) (k : ℕ) (x : M) :
    normSq0S g x (s + k) (iterCov g s (metricTraceFirstTwoField g S) k x) ≤
      (Module.finrank ℝ E : ℝ) * normSq0S g x (s + 2 + k) (iterCov g (s + 2) S k x) := by
  obtain ⟨e, he⟩ := PDE.RicciFlow.Perelman.CanonicalNeighborhood.exists_iterCov_metricTrace g S k
  rw [he, metricTraceFirstTwoField_apply, Tensor0SField.domDomCongr_apply]
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  have h := normSq_trace_le_finrank_mul g x ((iterCov g (s + 2) S k x).domDomCongr e)
  rw [normSq0S_domDomCongr g x b (metricInverseInBasis_of_orthonormal g b hb)] at h
  exact h
-- End of normSq_iterCov_trace_le

/-- Ricci is one contraction of the four-covariant curvature tensor. With all
derivative indices included in the Hilbert–Schmidt norm, this costs at most
the square root of the dimension at every order. -/
theorem normSq_iterCov_ricci_le {k : ℕ} (g : SmoothRiemannianMetric I M) (x : M) :
    normSq0S g x (2 + k) (iterCov g 2 (metricRicci g) k x) ≤
      (Module.finrank ℝ E : ℝ) * normSq0S g x (4 + k) (iterCov g 4 (metricRm04 g) k x) := by
  classical
  let S := Tensor0SField.domDomCongr (∞ : WithTop ℕ∞)
    PDE.RicciFlow.rm04TraceSlots (metricRm04 g)
  have heq : metricRicci g = metricTraceFirstTwoField g S := by
    apply DFunLike.ext
    intro y
    rw [metricRicci_apply, metricTraceFirstTwoField_apply]
    exact PDE.RicciFlow.metricRicci_eq_trace g y
  rw [heq]
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  have h := normSq_iterCov_trace_le g S k x
  rw [show normSq0S g x (4 + k) (iterCov g 4 S k x) = _ from
    normSq0S_iterCov_domDomCongr g PDE.RicciFlow.rm04TraceSlots (metricRm04 g) k x b
      (metricInverseInBasis_of_orthonormal g b hb)] at h
  exact h
-- End of normSq_iterCov_ricci_le

private theorem covStep_trace {s : ℕ} (g : SmoothRiemannianMetric I M)
    (S : Tensor0SField (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (s + 2)) :
    covStep g s (metricTraceFirstTwoField g S) =
      metricTraceFirstTwoField g (Tensor0SField.domDomCongr (∞ : WithTop ℕ∞)
        (traceNablaShuffle s) (covStep g (s + 2) S)) := by
  apply Tensor0SBundle.totalNabla0SRealizes_unique (PDE.RicciFlow.iterCov_realizes g _ 0)
  exact nablaRealizes_metricTraceFirstTwo _ g (leviCivitaConnectionOfMetric_isMetricCompatible g)
    S _ (PDE.RicciFlow.iterCov_realizes g S 0)

private theorem covStep_product_metric {s : ℕ} (g : SmoothRiemannianMetric I M)
    (S : Tensor0SField (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s) :
    covStep g (s + 2) (tensor0SFieldProduct ∞ S (metricTensorField g)) =
      Tensor0SField.domDomCongr ∞ (leibnizLeftEquiv s 2)
        (tensor0SFieldProduct ∞ (covStep g s S) (metricTensorField g)) := by
  have h := iterCov_product_one g S (metricTensorField g)
  rw [iterCov_metric_zero g 0] at h
  simpa only [tensor0SField_product_zero, Tensor0SField.domDomCongr_zero, add_zero] using! h

private abbrev scalarTrace (g : SmoothRiemannianMetric I M) :=
  metricTraceFirstTwoField (s := 0) g (metricRicci g)

private theorem scalarTrace_apply (g : SmoothRiemannianMetric I M) (x : M)
    (v : Fin 0 → TangentSpace I x) : scalarTrace g x v = metricScalarAt g x := by
  have hv : v = Fin.elim0 := Subsingleton.elim _ _
  rw [hv, scalarTrace, metricTraceFirstTwoField_apply,
    metricTraceFirstTwo0STensor_apply, traceFirstTwo_elim0, metricRicci_apply]
  rfl

private theorem scalar_metric_eq_product (g : SmoothRiemannianMetric I M) :
    tensor0SFieldSmulByFun (n := (∞ : WithTop ℕ∞)) (s := 2) (metricScalarAt g)
      (metricScalar_smooth g) (metricTensorField g) =
    tensor0SFieldProduct ∞ (scalarTrace g) (metricTensorField g) := by
  apply DFunLike.ext
  intro x
  apply ContinuousMultilinearMap.ext
  intro v
  rw [tensor0SField_smulByFun_apply]
  change (metricScalarAt g x) * metricTensorField g x v = _
  simpa only [scalarTrace_apply] using!
    (tensor0SField_product_apply (scalarTrace g) (metricTensorField g) x v).symm

private abbrev leftPair (x : M) (S : Tensor0SSpace 4 I x) (u v : TangentSpace I x) :=
  tensor0SCurry 2 x (tensor0SCurry 3 x S u) v

private theorem trace_hessian (g : SmoothRiemannianMetric I M) (x : M)
    (u v : TangentSpace I x) :
    covStep g 1 (covStep g 0 (scalarTrace g)) x (vec2 u v) =
      metricTracePair0SAt g (leftPair x (iterCov g 2 (metricRicci g) 2 x) u v) := by
  classical
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  rw [scalarTrace, covStep_trace, covStep_trace, covStep_domDomCongr,
    metricTraceFirstTwoField_apply, metricTraceFirstTwo0STensor_apply,
    trace_eq_sum_diagonal g b hb, ← traceFirstTwo_elim0,
    trace_eq_sum_diagonal g b hb]
  apply Finset.sum_congr rfl
  intro i _
  rw [Tensor0SField.domDomCongr_apply, Tensor0SField.domDomCongr_apply,
    Tensor0SSpace.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply]
  unfold leftPair
  rw [tensor0S_curry_apply_cons, tensor0S_curry_apply_cons]
  apply congrArg ((iterCov g 2 (metricRicci g) 2) x)
  funext j
  fin_cases j <;> rfl


private theorem scalar_metric_hessian (g : SmoothRiemannianMetric I M) :
    iterCov g 2 (tensor0SFieldProduct ∞ (scalarTrace g) (metricTensorField g)) 2 =
      tensor0SFieldProduct ∞ (covStep g 1 (covStep g 0 (scalarTrace g))) (metricTensorField g) := by
  change covStep g 3 (covStep g 2 _) = _
  have he0 : leibnizLeftEquiv 0 2 = Equiv.refl _ := rfl
  have he1 : leibnizLeftEquiv 1 2 = Equiv.refl _ := rfl
  rw [covStep_product_metric, he0, Tensor0SField.domDomCongr_refl,
    covStep_product_metric, he1, Tensor0SField.domDomCongr_refl]

/-- Fix the two derivative directions. The remaining two-tensor in the Hessian
of the trace-free Ricci tensor is the trace-free part of the Ricci Hessian. -/
private theorem hessian_component_trace_free (g : SmoothRiemannianMetric I M) (x : M)
    (u v : TangentSpace I x) :
    leftPair x (iterCov g 2 (field g) 2 x) u v =
      leftPair x (iterCov g 2 (metricRicci g) 2 x) u v -
        (metricTracePair0SAt g (leftPair x (iterCov g 2 (metricRicci g) 2 x) u v) / 3) •
          metricTensorField g x := by
  have hsplit : iterCov g 2 (field g) 2 = iterCov g 2 (metricRicci g) 2 -
      (1 / 3 : ℝ) • tensor0SFieldProduct ∞ (covStep g 1 (covStep g 0 (scalarTrace g)))
        (metricTensorField g) := by
    rw [field, scalar_metric_eq_product, iterCov_sub, Geometry.Tensor.iterCov_smul,
      scalar_metric_hessian]
  apply ContinuousMultilinearMap.ext
  intro w
  let slots : Fin 4 → TangentSpace I x := Fin.cons u (Fin.cons v w)
  let R := covStep g 1 (covStep g 0 (scalarTrace g))
  have hprod : tensor0SFieldProduct ∞ R (metricTensorField g) x slots =
      R x (vec2 u v) * metricTensorField g x w := by
    have hi : (slots ∘ Fin.castAdd 2) = vec2 u v := by funext a; fin_cases a <;> rfl
    have hj : (slots ∘ Fin.natAdd 2) = w := by funext a; fin_cases a <;> rfl
    simpa only [hi, hj] using! tensor0SField_product_apply R (metricTensorField g) x slots
  change (leftPair x (iterCov g 2 (field g) 2 x) u v) w =
    (leftPair x (iterCov g 2 (metricRicci g) 2 x) u v) w -
      (metricTracePair0SAt g (leftPair x (iterCov g 2 (metricRicci g) 2 x) u v) / 3) *
        (metricTensorField g x) w
  rw [hsplit]
  unfold leftPair
  rw [tensor0S_curry_apply_cons, tensor0S_curry_apply_cons,
    tensor0S_curry_apply_cons, tensor0S_curry_apply_cons]
  change (iterCov g 2 (metricRicci g) 2 x) slots -
    (1 / 3 : ℝ) * tensor0SFieldProduct ∞ R (metricTensorField g) x slots =
    (iterCov g 2 (metricRicci g) 2 x) slots -
      (metricTracePair0SAt g (leftPair x (iterCov g 2 (metricRicci g) 2 x) u v) / 3) *
        (metricTensorField g x) w
  rw [hprod, ← trace_hessian g x u v]
  dsimp only [R]
  ring

/-- In dimension three the orthogonal projection removing the metric trace can
only decrease the size of the covariant Hessian. -/
theorem normSq_hessian_le_ricci (g : SmoothRiemannianMetric I M)
    (hdim : Module.finrank ℝ E = 3) (x : M) :
    normSq0S g x 4 (iterCov g 2 (field g) 2 x) ≤
      normSq0S g x 4 (iterCov g 2 (metricRicci g) 2 x) := by
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  have hinv := metricInverseInBasis_of_orthonormal g b hb
  rw [← normSq0S_curry_sum g x 3 b hinv, ← normSq0S_curry_sum g x 3 b hinv]
  apply Finset.sum_le_sum
  intro i _
  rw [← normSq0S_curry_sum g x 2 b hinv, ← normSq0S_curry_sum g x 2 b hinv]
  apply Finset.sum_le_sum
  intro j _
  change normSq0S g x 2 (leftPair x (iterCov g 2 (field g) 2 x) (b i) (b j)) ≤ _
  rw [hessian_component_trace_free]
  change normSq0S g x 2 (_ - _ • metricTensor0S g x) ≤ _
  rw [normSq0S_sub_smul_metricTensor0S, hdim]
  push_cast
  nlinarith [sq_nonneg (metricTracePair0SAt g
    (leftPair x (iterCov g 2 (metricRicci g) 2 x) (b i) (b j)))]
-- End of normSq_hessian_le_ricci

/-- Shi measures derivatives of the full four-covariant Riemann tensor. The
squared norm of the Hessian of the trace-free Ricci tensor costs at most three
times that quantity on a three-dimensional slice. -/
theorem normSq_hessian_le_three_curvature (g : SmoothRiemannianMetric I M)
    (hdim : Module.finrank ℝ E = 3) (x : M) :
    normSq0S g x 4 (iterCov g 2 (field g) 2 x) ≤
      3 * normSq0S g x 6 (iterCov g 4 (metricRm04 g) 2 x) := by
  apply (normSq_hessian_le_ricci g hdim x).trans
  simpa only [hdim, Nat.cast_ofNat] using normSq_iterCov_ricci_le (k := 2) g x
-- End of normSq_hessian_le_three_curvature

end RicciFlow.TraceFreeRicci

end
end

section
/-! # Sectional curvature and trace-free Ricci in dimension three

An orthonormal three-frame specifies both the plane and its unit normal. All
quantities use the same metric at the same point.
-/

open Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Curvature.DimensionThree

open Riemannian Connection Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Removing the scalar part of Ricci subtracts one third of the squared scalar
curvature from its squared Hilbert–Schmidt norm in dimension three. -/
theorem normSq_traceFreeRicci_eq_in_dimension_three
    (g : SmoothRiemannianMetric I M) (x : M) (hdim : Module.finrank ℝ (TangentSpace I x) = 3) :
    normSq0S g x 2 (metricRicciAt g x - (metricScalarAt g x / 3) • metricTensorField g x) =
      normSq0S g x 2 (metricRicciAt g x) - (metricScalarAt g x) ^ 2 / 3 := by
  have hdim' : Module.finrank ℝ E = 3 := hdim
  change normSq0S g x 2
    (metricRicciAt g x - (metricScalarAt g x / 3) • Operator.metricTensor0S g x) = _
  rw [normSq0S_sub_smul_metricTensor0S, hdim', ← metricScalarAt_def]
  push_cast
  ring

variable [T2Space M]

/-- With the full covariant four-tensor norm, the three-dimensional identity is
|Rm|² = 4 |Ric|² − R². -/
theorem normSq_riemann_eq_four_mul_normSq_ricci_sub_scalar_sq
    (g : SmoothRiemannianMetric I M) (x : M) (hdim : Module.finrank ℝ (TangentSpace I x) = 3) :
    normSq0S g x 4 (metricRm04At g x) =
      4 * normSq0S g x 2 (metricRicciAt g x) - (metricScalarAt g x) ^ 2 := by
  obtain ⟨e, u, v, w, he, hdiag⟩ := exists_orthonormal_curvature_eigenframe g x hdim
  let a := (v + w) / 2
  let b := (u + w) / 2
  let c := (u + v) / 2
  change RicciDiagAt (metricRicciAt g x) (metricScalarAt g x) a b c e at hdiag
  have hneg : RicciDiagAt (-(metricRicciAt g x)) (-(metricScalarAt g x)) (-a) (-b) (-c) e := by
    constructor
    · rw [hdiag.1]
      unfold ricciEigenScalar3
      ring
    · intro i j
      change -ricciCompAt e (metricRicciAt g x) i j = ricciDiag3 (-a) (-b) (-c) i j
      rw [hdiag.2 i j]
      fin_cases i <;> fin_cases j <;> simp [ricciDiag3]
  have htrace := metricRiemannFromRicci3DTraceDataAt g x e he
  rw [normSq0S_four_eq_standardRmNormSq3 he, standardRmNormSq3_at htrace hneg,
    normSq0S_metricRicciAt_eq_ricciEigenNormSq3_of_ricciDiag g x e he a b c hdiag, hdiag.1]
  unfold rmSecNormSq3 sec12Ric3 sec13Ric3 sec23Ric3 ricciEigenNormSq3 ricciEigenScalar3
  ring

/-- Nonnegative Ricci curvature therefore bounds the full squared curvature
norm by three times the squared scalar curvature. -/
theorem normSq_riemann_le_three_mul_scalar_sq_of_ricci_nonneg
    (g : SmoothRiemannianMetric I M) (x : M) (hdim : Module.finrank ℝ (TangentSpace I x) = 3)
    (hRic : RicciNonnegAt (metricRicciAt g x)) :
    normSq0S g x 4 (metricRm04At g x) ≤ 3 * (metricScalarAt g x) ^ 2 := by
  obtain ⟨e, u, v, w, he, hdiag⟩ := exists_orthonormal_curvature_eigenframe g x hdim
  let a := (v + w) / 2
  let b := (u + w) / 2
  let c := (u + v) / 2
  change RicciDiagAt (metricRicciAt g x) (metricScalarAt g x) a b c e at hdiag
  have hpos (i : Fin 3) : 0 ≤ ricciDiag3 a b c i i := by
    rw [← hdiag.2 i i, ricciCompAt_apply]
    exact hRic (e i)
  have ha : 0 ≤ a := by simpa [ricciDiag3] using hpos 0
  have hb : 0 ≤ b := by simpa [ricciDiag3] using hpos 1
  have hc : 0 ≤ c := by simpa [ricciDiag3] using hpos 2
  rw [normSq_riemann_eq_four_mul_normSq_ricci_sub_scalar_sq g x hdim,
    normSq0S_metricRicciAt_eq_ricciEigenNormSq3_of_ricciDiag g x e he a b c hdiag, hdiag.1]
  linarith only [ricciEigenNormSq3_le_scalar_sq_of_nonnegative a b c ha hb hc]

variable [I.Boundaryless]

/-- Half the scalar curvature counts each coordinate plane once. Subtracting
Ricci curvature in the normal direction leaves the sectional curvature of the plane. -/
theorem sectionalCurvature_eq_half_scalar_sub_ricci_normal
    (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis (Fin 3) ℝ (TangentSpace I x)) (hb : OrthonormalBasisAt g x b) :
    sectionalCurvature g x (b 0) (b 1) = metricScalarAt g x / 2 - ricciTensor g x (b 2) (b 2) := by
  have hdim : Module.finrank ℝ (TangentSpace I x) = 3 := by
    simpa using Module.finrank_eq_card_basis b
  have htrace := metricScalarAt_eq_orthonormal_trace g x b hb
  rw [Fin.sum_univ_three] at htrace
  rw [sectionalCurvature_eq_metricRm04StandardAt_of_unit_orthogonal g x (b 0) (b 1)
    (hb 0 0) (hb 1 1) (hb 0 1), metricRm04StdAt_eq_ricci3 g x hdim]
  have inner_b (i j : Fin 3) : g.inner x (b i) (b j) = if i = j then 1 else 0 := hb i j
  norm_num [inner_b, metricRicciAt_apply_eq_ricciTensor]
  linarith

/-- Subtracting one sixth of the scalar curvature from the curvature of any
two-plane gives an error bounded by the Hilbert–Schmidt norm of trace-free Ricci. -/
theorem abs_sectionalCurvature_sub_sixth_scalar_le
    (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis (Fin 3) ℝ (TangentSpace I x)) (hb : OrthonormalBasisAt g x b) :
    |sectionalCurvature g x (b 0) (b 1) - metricScalarAt g x / 6| ≤
      Real.sqrt (normSq0S g x 2
        (metricRicciAt g x - (metricScalarAt g x / 3) • metricTensorField g x)) := by
  let v := b 2
  have hv : g.inner x v v = 1 := hb 2 2
  have hslots : vec2 v v = fun _ : Fin 2 => v := by
    funext j
    fin_cases j <;> rfl
  have h := abs_apply_le_sqrt_normSq0S g x 2 b hb
    (metricRicciAt g x - (metricScalarAt g x / 3) • metricTensorField g x) (vec2 v v)
  change |metricRicciAt g x (vec2 v v) -
    (metricScalarAt g x / 3) * metricTensorField g x (vec2 v v)| ≤ _ at h
  rw [metricRicciAt_apply_eq_ricciTensor, metricTensorField_apply, hslots] at h
  simp only [hv, Real.sqrt_one, Finset.prod_const_one, mul_one] at h
  rw [sectionalCurvature_eq_half_scalar_sub_ricci_normal g x b hb]
  convert h using 1
  rw [← abs_neg]
  congr 1
  dsimp [v]
  ring

/-- In a Ricci eigenframe the unit normal determines the curvature of any plane. -/
theorem sectionalCurvature_eq_half_scalar_sub_sum_normal_components
    (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis (Fin 3) ℝ (TangentSpace I x)) (hb : OrthonormalBasisAt g x b)
    (e : Module.Basis (Fin 3) ℝ (TangentSpace I x)) (eigenvalue : Fin 3 → ℝ)
    (hdiag : ∀ i j, ricciTensor g x (e i) (e j) = if i = j then eigenvalue i else 0) :
    sectionalCurvature g x (b 0) (b 1) =
      metricScalarAt g x / 2 - ∑ i, eigenvalue i * (e.repr (b 2) i) ^ 2 := by
  rw [sectionalCurvature_eq_half_scalar_sub_ricci_normal g x b hb]
  congr 1
  let v := b 2
  let a := e.repr v
  change ricciTensor g x v v = ∑ i, eigenvalue i * (a i) ^ 2
  have hv : ∑ i, a i • e i = v := e.sum_repr v
  calc
    ricciTensor g x v v =
        ricciTensor g x (∑ i, a i • e i) (∑ i, a i • e i) := by rw [hv]
    _ = ∑ i, eigenvalue i * (a i) ^ 2 := by
      simp only [map_sum, map_smul, _root_.sum_apply,
        _root_.smul_apply, smul_eq_mul, hdiag]
      apply Finset.sum_congr rfl
      intro i _
      simp [mul_ite, pow_two]
      ring

/-- Rotate the normal between the last two directions of a Ricci eigenframe. -/
theorem sectionalCurvature_eq_half_scalar_sub_tilted_normal
    (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis (Fin 3) ℝ (TangentSpace I x)) (hb : OrthonormalBasisAt g x b)
    (e : Module.Basis (Fin 3) ℝ (TangentSpace I x)) (eigenvalue : Fin 3 → ℝ)
    (hdiag : ∀ i j, ricciTensor g x (e i) (e j) = if i = j then eigenvalue i else 0)
    (θ : ℝ) (hnormal : b 2 = Real.sin θ • e 1 + Real.cos θ • e 2) :
    sectionalCurvature g x (b 0) (b 1) =
      metricScalarAt g x / 2 - (eigenvalue 1 * Real.sin θ ^ 2 + eigenvalue 2 * Real.cos θ ^ 2) := by
  rw [sectionalCurvature_eq_half_scalar_sub_sum_normal_components g x b hb e eigenvalue hdiag,
    Fin.sum_univ_three, hnormal]
  simp

end DifferentialGeometry.Geometry.Curvature.DimensionThree

namespace DifferentialGeometry.Geometry.Curvature.DimensionThree

open Riemannian Connection Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Complete an orthonormal pair for the given Riemannian metric to a tangent frame.
The last vector is a unit normal to the given plane. -/
theorem exists_orthonormal_three_frame_of_pair
    (g : SmoothRiemannianMetric I M) (x : M) (hdim : Module.finrank ℝ (TangentSpace I x) = 3)
    (v w : TangentSpace I x)
    (hv : g.inner x v v = 1) (hw : g.inner x w w = 1) (hvw : g.inner x v w = 0) :
    ∃ B : Module.Basis (Fin 3) ℝ (TangentSpace I x),
      B 0 = v ∧ B 1 = w ∧
        ∀ i j : Fin 3, g.inner x (B i) (B j) = if i = j then (1 : ℝ) else 0 := by
  let fiber := (tangentMetricData g x).metric
  let : InnerProductSpace.Core ℝ (TangentSpace I x) := fiber.toCore
  let : NormedAddCommGroup (TangentSpace I x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ _ _ _ _ fiber.toCore
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    @InnerProductSpace.ofCore ℝ _ _ _ _ fiber.toCore.toCore
  have inner_eq (a c : TangentSpace I x) : Inner.inner ℝ a c = g.inner x a c :=
    (MetricFiberData.toCore_inner fiber a c).trans ((tangentMetricData g x).inner_eq a c)
  let pair : Fin 3 → TangentSpace I x := ![v, w, 0]
  let slots : Set (Fin 3) := {0, 1}
  have orth : Orthonormal ℝ (slots.domRestrict pair) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    rw [inner_eq]
    rcases hi with h | h <;> rcases hj with h' | h' <;> subst i <;> subst j <;>
      norm_num [Set.domRestrict, pair, Subtype.ext_iff, hv, hw, hvw, g.symm x w v]
  obtain ⟨frame, hframe⟩ :=
    Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ)
      (by simpa using hdim) orth
  refine ⟨frame.toBasis, hframe 0 (by decide), hframe 1 (by decide), ?_⟩
  intro i j
  change g.inner x (frame i) (frame j) = _
  rw [← inner_eq, frame.inner_eq_ite]

variable [I.Boundaryless] [T2Space M]

/-- A lower quadratic-form bound on Ricci gives both sharp sectional bounds in
dimension three, for any linearly independent pair spanning the plane. -/
theorem sectionalCurvature_bounds_of_ricci_pinching
    (g : SmoothRiemannianMetric I M) (x : M) (hdim : Module.finrank ℝ (TangentSpace I x) = 3)
    {ε : ℝ} (hRic : ∀ z : TangentSpace I x,
      ε * metricScalarAt g x * g.inner x z z ≤ ricciTensor g x z z)
    (v w : TangentSpace I x) (hvw : LinearIndependent ℝ ![v, w]) :
    (2 * ε - 1 / 2) * metricScalarAt g x ≤ sectionalCurvature g x v w ∧
      sectionalCurvature g x v w ≤ (1 / 2 - ε) * metricScalarAt g x := by
  obtain ⟨u, q, hu, hq, huq, hcurv⟩ := exists_orthonormal_pair_sectional_quotient g x v w hvw
  obtain ⟨b, h₀, h₁, hb⟩ := exists_orthonormal_three_frame_of_pair g x hdim u q hu hq huq
  have hplane : sectionalCurvature g x v w = sectionalCurvature g x (b 0) (b 1) := by
    rw [h₀, h₁, sectionalCurvature_eq_metricRm04StandardAt_of_unit_orthogonal g x u q hu hq huq,
      sectionalCurvature_eq_metricRm04StandardAt_div]
    exact hcurv.symm
  have hdir (j : Fin 3) : ε * metricScalarAt g x ≤ ricciTensor g x (b j) (b j) := by
    simpa [hb j j] using hRic (b j)
  have htrace := metricScalarAt_eq_orthonormal_trace g x b hb
  rw [Fin.sum_univ_three] at htrace
  rw [hplane, sectionalCurvature_eq_half_scalar_sub_ricci_normal g x b hb]
  constructor
  · linarith only [htrace, hdir 0, hdir 1]
  · linarith only [hdir 2]

/-- If a plane is flat at the quarter Ricci bound, tilting its unit normal by θ
into a unit tangent direction gives sectional curvature (R/4) sin² θ. -/
theorem sectionalCurvature_tilt_from_flat_plane_of_quarter_pinching
    (g : SmoothRiemannianMetric I M) (x : M)
    (hRic : ∀ z : TangentSpace I x,
      metricScalarAt g x / 4 * g.inner x z z ≤ ricciTensor g x z z)
    (b : Module.Basis (Fin 3) ℝ (TangentSpace I x)) (hb : OrthonormalBasisAt g x b)
    (hflat : sectionalCurvature g x (b 0) (b 1) = 0)
    (c : Module.Basis (Fin 3) ℝ (TangentSpace I x)) (hc : OrthonormalBasisAt g x c)
    (θ : ℝ) (hnormal : c 2 = Real.sin θ • b 1 + Real.cos θ • b 2) :
    sectionalCurvature g x (c 0) (c 1) = metricScalarAt g x / 4 * Real.sin θ ^ 2 := by
  let R := metricScalarAt g x
  have htrace := metricScalarAt_eq_orthonormal_trace g x b hb
  rw [Fin.sum_univ_three] at htrace
  have h₂ : ricciTensor g x (b 2) (b 2) = R / 2 := by
    rw [sectionalCurvature_eq_half_scalar_sub_ricci_normal g x b hb] at hflat
    dsimp [R]
    linarith
  have hdir (i : Fin 3) : R / 4 ≤ ricciTensor g x (b i) (b i) := by
    simpa [R, hb i i, delta3] using hRic (b i)
  have h₁ : ricciTensor g x (b 1) (b 1) = R / 4 := by
    change R = _ at htrace
    linarith only [htrace, h₂, hdir 0, hdir 1]
  have symm := ricciTensor_symm g x (b 2) (b 1)
  have hpol (s : ℝ) :
      0 ≤ R / 4 * (s * s) + (2 * ricciTensor g x (b 1) (b 2)) * s + 0 := by
    have h := hRic (b 1 + s • b 2)
    change R / 4 * _ ≤ _ at h
    simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul] at h
    rw [show g.inner x (b 1) (b 1) = 1 from hb 1 1,
      show g.inner x (b 2) (b 2) = 1 from hb 2 2,
      show g.inner x (b 1) (b 2) = 0 from hb 1 2,
      show g.inner x (b 2) (b 1) = 0 from hb 2 1, h₁, h₂, symm] at h
    linarith only [h]
  have hmix : ricciTensor g x (b 1) (b 2) = 0 := by
    have hd := discrim_le_zero hpol
    simp only [discrim, mul_zero, sub_zero] at hd
    nlinarith only [hd, sq_nonneg (ricciTensor g x (b 1) (b 2))]
  rw [sectionalCurvature_eq_half_scalar_sub_ricci_normal g x c hc, hnormal]
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, symm, hmix, h₁, h₂]
  change R / 2 - _ = R / 4 * _
  linear_combination -(R / 2) * (Real.sin_sq_add_cos_sq θ)

end DifferentialGeometry.Geometry.Curvature.DimensionThree
end

section
/-! # The metric in units of the time remaining

When the remaining time falls by a factor of e, the new time advances by one.
We differentiate this actual family of smooth metrics on the fixed manifold.
-/

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.SolutionOn
open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {D : RealTimeInterval}

/-- The amount of original time left when the logarithmic clock reads σ. -/
def remainingDuration (b σ : ℝ) : ℝ := b * Real.exp (-σ)

theorem remainingDuration_pos {b : ℝ} (hb : 0 < b) (σ : ℝ) : 0 < remainingDuration b σ :=
  mul_pos hb (Real.exp_pos _)

private theorem duration_derivative (b σ : ℝ) :
    HasDerivAt (remainingDuration b) (-remainingDuration b σ) σ := by
  change HasDerivAt (fun y : ℝ => b * Real.exp (-y)) _ σ
  convert ((hasDerivAt_id σ).neg.exp.const_mul b) using 1 <;> simp [remainingDuration]

/-- The observation time in the original flow. -/
def logObservationTime (T b σ : ℝ) : ℝ := T - remainingDuration b σ

theorem logObservationTime_hasDerivAt (T b σ : ℝ) :
    HasDerivAt (logObservationTime T b) (remainingDuration b σ) σ := by
  change HasDerivAt (fun y : ℝ => T - remainingDuration b y) _ σ
  simpa only [neg_neg] using (duration_derivative b σ).const_sub T

/-- The original fixed-manifold metric divided by the remaining time. -/
def remainingTimeMetric (S : SolutionOn (I := I) (M := M) D) (T b : ℝ)
    (hb : 0 < b) (σ : ℝ) : SmoothRiemannianMetric I M :=
  scaleMetric (remainingDuration b σ)⁻¹ (inv_pos.mpr (remainingDuration_pos hb σ))
    (S.base.metric (logObservationTime T b σ))

/-- The covariant two-tensor giving the metric speed in the logarithmic clock. -/
def remainingTimeMetricSpeed (g : SmoothRiemannianMetric I M) :
    Tensor0SBundle.Tensor0SField (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2 :=
  Tensor0SBundle.metricTensorField g - (2 : ℝ) • metricRicci g

/-- The logarithmic metric speed on any fixed tangent vectors equals the metric
itself minus twice the covariant Ricci tensor of the original flow. -/
theorem remainingTimeMetric_hasDerivAt (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {T b σ : ℝ} (hb : 0 < b)
    (ht : logObservationTime T b σ ∈ D.regular) (x : M) (v w : TangentSpace I x) :
    HasDerivAt (fun s => (S.remainingTimeMetric T b hb s).inner x v w)
      ((S.remainingTimeMetric T b hb σ).inner x v w -
        2 * S.ricciAt (logObservationTime T b σ) x (vec2 v w)) σ := by
  let q := logObservationTime T b σ
  let u := remainingDuration b σ
  have hu : u ≠ 0 := (remainingDuration_pos hb σ).ne'
  have hflow : HasDerivAt (fun r => (S.base.metric r).inner x v w)
      (-2 * S.ricciAt q x (vec2 v w)) q :=
    (hS.equation ⟨q, ht⟩ x v w).hasDerivAt (D.regular_mem_nhds ht)
  have hscale := (duration_derivative b σ).inv hu
  have heval := hflow.comp σ (logObservationTime_hasDerivAt T b σ)
  convert hscale.mul heval using 1
  · funext s
    rfl
  change u⁻¹ * (S.base.metric q).inner x v w - 2 * S.ricciAt q x (vec2 v w) = _
  change _ = -(-u) / u ^ 2 * (S.base.metric q).inner x v w +
    u⁻¹ * (-2 * S.ricciAt q x (vec2 v w) * u)
  field_simp [hu]
  ring
-- End of remainingTimeMetric_hasDerivAt

end DifferentialGeometry.PDE.RicciFlow.SolutionOn
end

section
/-! # Joint regularity and velocity of the remaining-time metric -/

open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.SolutionOn

private theorem duration_contDiff (b : ℝ) : ContDiff ℝ ∞ (remainingDuration b) :=
  contDiff_const.mul (Real.contDiff_exp.comp contDiff_id.neg)

private theorem log_time_contDiff (T b : ℝ) : ContDiff ℝ ∞ (logObservationTime T b) :=
  contDiff_const.sub (duration_contDiff b)

/-- The open part of the logarithmic clock that maps to regular times of the
original solution. Its initial marked parameter is zero. -/
def logarithmicRegularInterval (D : RealTimeInterval) (T b : ℝ)
    (hzero : logObservationTime T b 0 ∈ D.regular) : RealTimeInterval where
  carrier := logObservationTime T b ⁻¹' D.regular
  regular := logObservationTime T b ⁻¹' D.regular
  initial := 0
  initial_mem := hzero
  regular_subset := Subset.rfl
  regular_isOpen := D.regular_isOpen.preimage (log_time_contDiff T b).continuous
  regular_mem_nhds := (D.regular_isOpen.preimage (log_time_contDiff T b).continuous).mem_nhds

theorem logarithmicRegularInterval_regular_mem_nhds (D : RealTimeInterval) (T b : ℝ)
    (hreg : ∀ σ ≥ 0, logObservationTime T b σ ∈ D.regular) (σ : ℝ) (hσ : 0 ≤ σ) :
    (logarithmicRegularInterval D T b (hreg 0 le_rfl)).regular ∈ 𝓝 σ :=
  (D.regular_isOpen.preimage (log_time_contDiff T b).continuous).mem_nhds (hreg σ hσ)
-- End of logarithmicRegularInterval_regular_mem_nhds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : RealTimeInterval}

omit [T2Space M] in
private theorem scaled_metric_tensor (c : ℝ) (hc : 0 < c) (g : SmoothRiemannianMetric I M)
    (x : M) : metricTensorField (scaleMetric c hc g) x = c • metricTensorField g x := by
  ext v
  simp only [metricTensorField_apply, scaleMetric_inner, Tensor0SSpace.smul_apply, smul_eq_mul]

/-- Joint smoothness of the actual remaining-time metric. Reparametrize the
original smooth family by the logarithmic clock and multiply its metric tensor
by the smooth positive reciprocal of the remaining time. -/
theorem remainingTimeMetric_family_smooth (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {T b : ℝ} (hb : 0 < b)
    (hzero : logObservationTime T b 0 ∈ D.regular) :
    MetricFamilySmoothOn (logarithmicRegularInterval D T b hzero)
      (S.remainingTimeMetric T b hb) := by
  let J := logarithmicRegularInterval D T b hzero
  let f := logObservationTime T b
  let a := fun σ => (remainingDuration b σ)⁻¹
  have hf : ContDiff ℝ ∞ f := log_time_contDiff T b
  have ha : ContDiff ℝ ∞ a := (duration_contDiff b).inv fun σ => (remainingDuration_pos hb σ).ne'
  have hm : MapsTo f J.regular D.regular := fun _ h => h
  have hm' : MapsTo f J.carrier D.carrier := fun _ h => D.regular_subset h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x u v
    exact ha.contDiffOn.mul ((hS.smoothMetric.coeff x u v).comp hf.contDiffOn hm)
  · intro x u v
    exact ha.continuous.continuousOn.mul
      ((hS.smoothMetric.coeff_cont x u v).comp hf.continuous.continuousOn hm')
  · have htime := tensor0SFamilyContinuousOnSet.comp_time
      hS.smoothMetric.metricTensor_cont hf.continuous hm'
    have hparam : Continuous (fun q : {σ : ℝ // σ ∈ J.carrier} × M => a q.1.1) :=
      ha.continuous.comp (continuous_subtype_val.comp continuous_fst)
    have h := tensor0SFamilyContinuousOnSet.smul (f := fun σ _ => a σ) hparam htime
    simpa only [remainingTimeMetric, scaled_metric_tensor] using! h
  · intro Idx _ frame u hframe i j
    have hf' := (contMDiff_iff_contDiff.mpr hf).comp
      (contMDiff_fst : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Prod.fst : ℝ × M → ℝ))
    have ha' := (contMDiff_iff_contDiff.mpr ha).comp
      (contMDiff_fst : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Prod.fst : ℝ × M → ℝ))
    have hm'' : MapsTo (fun p : ℝ × M => (f p.1, p.2)) (J.regular ×ˢ u) (D.regular ×ˢ u) :=
      fun _ h => ⟨hm h.1, h.2⟩
    have hcomp := (hS.smoothMetric.frameCompSmooth frame hframe i j).comp
      (hf'.prodMk contMDiff_snd).contMDiffOn hm''
    exact ha'.contMDiffOn.mul hcomp
-- End of remainingTimeMetric_family_smooth

/-- At any regular logarithmic time the derivative of the metric pairing is
the displayed speed tensor evaluated on the same two fixed tangent vectors. -/
theorem remainingTimeMetricSpeed_hasDerivAt (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {T b σ : ℝ} (hb : 0 < b)
    (ht : logObservationTime T b σ ∈ D.regular) (x : M) (u v : TangentSpace I x) :
    HasDerivAt (fun s => (S.remainingTimeMetric T b hb s).inner x u v)
      (remainingTimeMetricSpeed (S.remainingTimeMetric T b hb σ) x (vec2 u v)) σ := by
  have h := S.remainingTimeMetric_hasDerivAt hS hb ht x u v
  have he : remainingTimeMetricSpeed (S.remainingTimeMetric T b hb σ) x (vec2 u v) =
      (S.remainingTimeMetric T b hb σ).inner x u v -
        2 * S.ricciAt (logObservationTime T b σ) x (vec2 u v) := by
    change metricTensorField (S.remainingTimeMetric T b hb σ) x (vec2 u v) -
      2 * metricRicciAt (S.remainingTimeMetric T b hb σ) x (vec2 u v) = _
    rw [remainingTimeMetric, metricRicciAt_scaleMetric, metricTensorField_apply]
    rfl
  rwa [he]
-- End of remainingTimeMetricSpeed_hasDerivAt

end DifferentialGeometry.PDE.RicciFlow.SolutionOn

end
end

section
/-! # Spatial derivatives of Hamilton's remaining-time metric speed -/

open Bundle Filter Set MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology

noncomputable section

namespace RicciFlow.TensorInterpolation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]

/-- On complete moving metrics, a uniform exponential bound on a covariant
tensor and uniform bounds on all higher spatial derivatives give an exponential
bound on each derivative. At each step the trial geodesic length is the
square root of the previous exponential factor. -/
theorem iterCov_decay_of_bounded_higher (g : ℝ → SmoothRiemannianMetric I M)
    (hg : ∀ σ, RiemannianMetricComplete (g σ)) {s : ℕ}
    (W : ℝ → Tensor0SField (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s)
    {C β : ℝ} (hzero : ∀ᶠ σ in atTop, ∀ x : M,
      √(normSq0S (g σ) x s (W σ x)) ≤ C * Real.exp (-β * σ))
    (hhigher : ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ σ in atTop, ∀ x : M,
      √(normSq0S (g σ) x (s + (j + 2)) (iterCov (g σ) s (W σ) (j + 2) x)) ≤ B) (j : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ σ in atTop, ∀ x : M,
      √(normSq0S (g σ) x (s + j) (iterCov (g σ) s (W σ) j x)) ≤
        A * Real.exp (-(β / 2 ^ j) * σ) := by
  induction j with
  | zero =>
    refine ⟨max 0 C, le_max_left _ _, ?_⟩
    filter_upwards [hzero] with σ hσ
    intro x
    simpa only [pow_zero, div_one] using!
      (hσ x).trans (mul_le_mul_of_nonneg_right (le_max_right 0 C) (Real.exp_pos _).le)
  | succ j ih =>
    obtain ⟨A, hA, hfirst⟩ := ih
    obtain ⟨B, hB, hsecond⟩ := hhigher j
    let D := √(Module.finrank ℝ E : ℝ) * (2 * A + B / 2)
    refine ⟨D, by dsimp only [D]; positivity, ?_⟩
    filter_upwards [hfirst, hsecond] with σ hAσ hBσ
    let r := Real.exp (-(β / 2 ^ (j + 1)) * σ)
    have hr : 0 < r := Real.exp_pos _
    have hpow : Real.exp (-(β / 2 ^ j) * σ) = r ^ 2 := by
      dsimp only [r]
      rw [← Real.exp_nat_mul]
      congr 1
      rw [pow_succ]
      push_cast
      ring
    intro x
    have h := gradient_norm_le_of_complete (g σ) (hg σ) (iterCov (g σ) s (W σ) j)
      hAσ hBσ x hr
    change _ ≤ D * r
    apply h.trans_eq
    rw [hpow]
    have hfrac : 2 * (A * r ^ 2) / r = 2 * A * r := by field_simp
    rw [hfrac]
    dsimp only [D]
    ring
-- End of iterCov_decay_of_bounded_higher

end RicciFlow.TensorInterpolation

namespace DifferentialGeometry.PDE.RicciFlow.SolutionOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- All positive spatial derivatives of the metric vanish. For the logarithmic
metric speed their Hilbert–Schmidt norms therefore equal twice the Ricci
derivative norms. -/
theorem norm_iterCov_remainingTimeMetricSpeed (g : SmoothRiemannianMetric I M) (j : ℕ) (x : M) :
    √(normSq0S g x (2 + (j + 1)) (iterCov g 2 (remainingTimeMetricSpeed g) (j + 1) x)) =
      2 * √(normSq0S g x (2 + (j + 1)) (iterCov g 2 (metricRicci g) (j + 1) x)) := by
  rw [remainingTimeMetricSpeed, iterCov_sub, iterCov_metric_zero,
    Geometry.Tensor.iterCov_smul, zero_sub]
  change √(normSq0S g x _ (-((2 : ℝ) • (iterCov g 2 (metricRicci g) (j + 1) x)))) = _
  rw [← neg_smul, sqrt_normSq0S_smul]
  norm_num
-- End of norm_iterCov_remainingTimeMetricSpeed

end DifferentialGeometry.PDE.RicciFlow.SolutionOn

namespace DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

open SolutionOn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {T : ℝ} (hT : 0 < T) (hM : isClosedThreeManifold (I := I) (M := M))
  {g₀ : SmoothRiemannianMetric I M} (hpos : positiveRicciMetric g₀)
  (P : HamiltonFiniteTimeFlow (I := I) g₀) (hD : P.D = RealTimeInterval.closedOpen 0 T hT)

private theorem shifted_interval_sets {D : RealTimeInterval}
    (hD : D = RealTimeInterval.closedOpen 0 T hT) (τ k : ℝ) (hk : 0 < k)
    (ht : τ ∈ D.carrier) (hends : k * (0 - τ) < k * (T - τ)) :
    let D' := RealTimeInterval.closedOpen (k * (0 - τ)) (k * (T - τ)) hends
    (parabolicInterval D τ k ht).carrier = D'.carrier ∧
      (parabolicInterval D τ k ht).regular = D'.regular := by
  subst D
  exact ⟨parabolicInterval_closedOpen_carrier_eq hT hk ht,
    parabolicInterval_closedOpen_regular_eq hT hk ht⟩

omit [SigmaCompactSpace M] in
private theorem normSq_iterCovRm_of_solution {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : ℝ) (k : ℕ) (x : M) :
    let g := S.base.metric t
    nablaKRm04NormSqIntrinsic S k t x =
      normSq0S g x (4 + k) (iterCov g 4 (metricRm04 g) k x) := by
  dsimp only
  rw [nablaKRm04NormSqIntrinsic, nablaKRm_eq_iterCov]
  rfl

include hM hD hpos in
/-- A fixed terminal scalar bound in remaining-time units controls every order
of the actual curvature derivatives: apply Shi on the genuine backward slab
from rescaled time −2 to the interior time zero. -/
theorem remainingTimeMetric_curvature_derivatives_bounded {b K : ℝ} (hb : 0 < b)
    (hscalar : ∀ᶠ t in 𝓝[<] T, ∀ x : M, (T - t) * P.S.scalar t x ≤ K) (j : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ σ in atTop, ∀ x : M,
      let g := P.S.remainingTimeMetric T b hb σ
      √(normSq0S g x (4 + j) (iterCov g 4 (metricRm04 g) j x)) ≤ D := by
  let : I.Boundaryless := hM.2.2.1
  let : CompactSpace M := hM.1
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hM.2.2.2]; decide⟩
  obtain ⟨u, hu, hU⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hscalar
  let a := max u 0
  have haT : a < T := max_lt hu hT
  have ha0 : 0 ≤ a := le_max_right _ _
  let C := |K| + 1
  let F := √(3 : ℝ) * C
  have hC : 0 < C := by dsimp only [C]; positivity
  have hF : 0 < F := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hC
  let D := shiCompleteGlobalBound (Module.finrank ℝ E) j * F * (1 + √F)^j
  refine ⟨D, by
    exact mul_nonneg (mul_nonneg (shiCompleteGlobalBound_nonneg _ _) hF.le)
      (pow_nonneg (by positivity) _), ?_⟩
  have hlim : Tendsto (remainingDuration b) atTop (𝓝 0) := by
    change Tendsto (fun σ : ℝ => b * Real.exp (-σ)) atTop (𝓝 0)
    simpa only [mul_zero] using!
      (tendsto_const_nhds (x := b)).mul Real.tendsto_exp_neg_atTop_nhds_zero
  filter_upwards [hlim.eventually_lt_const (show 0 < (T - a) / 4 by linarith)] with σ hsmall
  intro x
  let d := remainingDuration b σ
  let τ := logObservationTime T b σ
  let k := d⁻¹
  have hd : 0 < d := remainingDuration_pos hb _
  have hk : 0 < k := inv_pos.mpr hd
  have hτeq : τ = T - d := rfl
  change d < _ at hsmall
  have hτ0 : 0 < τ := by linarith
  have hτT : τ < T := by linarith
  have hτ : τ ∈ P.D.carrier := by rw [hD]; exact ⟨hτ0.le, hτT⟩
  let S := parabolicSolution P.S τ k hk hτ
  have hends : k * (0 - τ) < k * (T - τ) := mul_lt_mul_of_pos_left (by linarith) hk
  let D' := RealTimeInterval.closedOpen (k * (0 - τ)) (k * (T - τ)) hends
  let S' := S.cast D'
  have hsets := shifted_interval_sets hT hD τ k hk hτ hends
  have hflow : IsSolutionOn S' := isSolutionOn_cast (parabolicSolution_isSolutionOn P.S
    P.isSmooth.isSolution τ k hk hτ) hsets.1 hsets.2
  have hcurv (s : ℝ) (hs : s ∈ Icc (-2) 0) (y : M) :
      nablaKRm04NormSqIntrinsic S' 0 s y ≤ F ^ 2 := by
    rw [show nablaKRm04NormSqIntrinsic S' 0 s y = _ from
      nablaKRm04NormSqIntrinsic_cast (D' := D') S 0 s y]
    let t := parabolicTime τ k s
    have hteq : t = τ + s * d := by simp only [t, parabolicTime, k, div_inv_eq_mul]
    have hslo := mul_le_mul_of_nonneg_right hs.1 hd.le
    have hshi := mul_nonpos_of_nonpos_of_nonneg hs.2 hd.le
    have htlate : a < t := by linarith
    have htτ : t ≤ τ := by linarith
    have ht0 : 0 ≤ t := ha0.trans htlate.le
    have htT : t < T := htτ.trans_lt hτT
    have htm : t ∈ P.D.carrier := by rw [hD]; exact ⟨ht0, htT⟩
    have hRold := hamilton_scalar_positive hT hM g₀ hpos P hD t htm y
    have hRbound := hU (show t ∈ Ioo u T from ⟨(le_max_left _ _).trans_lt htlate, htT⟩) y
    let g := S.base.metric s
    have hsR : metricScalarAt g y = d * P.S.scalar t y := by
      have eq := congrFun (congrFun (parabolicSolution_scalar P.S τ k hk hτ) s) y
      simpa only [k, inv_inv] using! eq
    have hr0 : 0 ≤ metricScalarAt g y := hsR ▸ mul_nonneg hd.le hRold.le
    have hrC : metricScalarAt g y ≤ C := by
      rw [hsR]
      apply (mul_le_mul_of_nonneg_right (show d ≤ T - t by linarith) hRold.le).trans
      exact hRbound.trans ((le_abs_self K).trans (by dsimp only [C]; linarith))
    have hRic := hamilton_ricci_nonnegative hT hM hpos P hD τ hτ0.le hτT t ⟨ht0, htτ⟩ y
    have hh := DimensionThree.normSq_riemann_le_three_mul_scalar_sq_of_ricci_nonneg g y hM.2.2.2
      (by
        intro v
        change 0 ≤ metricRicciAt (scaleMetric k hk (P.S.base.metric t)) y (vec2 v v)
        rw [metricRicciAt_scaleMetric]
        exact hRic v)
    change normSq0S g y 4 (metricRm04At g y) ≤ F ^ 2
    dsimp only [F]
    rw [mul_pow, Real.sq_sqrt (by norm_num : 0 ≤ (3 : ℝ))]
    exact hh.trans (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hrC) (by norm_num))
  have hstart : k * (0 - τ) < -2 := by
    dsimp only [k]
    rw [← div_eq_inv_mul, div_lt_iff₀ hd]
    linarith
  have hshi := shi_positive_slab_of_solution S' hflow (a₀ := -2) (a := -1) (b := 0)
    (K := F) hstart (by norm_num) (mul_pos hk (sub_pos.mpr hτT)) hF
    (RiemannianMetricComplete.of_compact _) hcurv j 0 (by constructor <;> norm_num) x
  rw [show nablaKRm04NormSqIntrinsic S' j 0 x = _ from
    nablaKRm04NormSqIntrinsic_cast (D' := D') S j 0 x] at hshi
  have hzero : S.base.metric 0 = P.S.remainingTimeMetric T b hb σ := by
    simp only [S, parabolicSolution_metric, parabolicTime_zero, remainingTimeMetric, k, d, τ]
  rw [normSq_iterCovRm_of_solution S 0 j x, hzero] at hshi
  simpa only [show (-1 : ℝ) - (-2) = 1 by norm_num, Real.sqrt_one, div_one] using hshi
-- End of remainingTimeMetric_curvature_derivatives_bounded

include hM hD hpos in
/-- The actual speed of the logarithmic metric has exponentially decaying
covariant derivatives of every order. An assumed zeroth-order speed rate and
the original scalar curvature bound are the only estimates supplied. -/
theorem remainingTimeMetric_speed_derivatives_decay {b K C β : ℝ} (hb : 0 < b)
    (hscalar : ∀ᶠ t in 𝓝[<] T, ∀ x : M, (T - t) * P.S.scalar t x ≤ K)
    (hspeed : ∀ᶠ σ in atTop, ∀ x : M,
      let g := P.S.remainingTimeMetric T b hb σ
      √(normSq0S g x 2 (remainingTimeMetricSpeed g x)) ≤ C * Real.exp (-β * σ)) (j : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ σ in atTop, ∀ x : M,
      let g := P.S.remainingTimeMetric T b hb σ
      √(normSq0S g x (2 + j) (iterCov g 2 (remainingTimeMetricSpeed g) j x)) ≤
        A * Real.exp (-(β / 2 ^ j) * σ) := by
  let : I.Boundaryless := hM.2.2.1
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hM.2.2.2]; decide⟩
  let : CompactSpace M := hM.1
  let G := P.S.remainingTimeMetric T b hb
  refine RicciFlow.TensorInterpolation.iterCov_decay_of_bounded_higher G
    (fun σ => RiemannianMetricComplete.of_compact _) (fun σ => remainingTimeMetricSpeed (G σ))
    hspeed ?_ j
  intro k
  obtain ⟨D, hD0, hbound⟩ := remainingTimeMetric_curvature_derivatives_bounded hT hM hpos P hD
    hb hscalar (k + 2)
  refine ⟨2 * (√(3 : ℝ) * D), by positivity, ?_⟩
  filter_upwards [hbound] with σ hσ
  intro x
  rw [norm_iterCov_remainingTimeMetricSpeed]
  have hh := Real.sqrt_le_sqrt (_root_.RicciFlow.TraceFreeRicci.normSq_iterCov_ricci_le
    (k := k + 2) (G σ) x)
  rw [hM.2.2.2, Nat.cast_ofNat, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)] at hh
  exact mul_le_mul_of_nonneg_left
    (hh.trans (mul_le_mul_of_nonneg_left (hσ x) (Real.sqrt_nonneg _))) (by norm_num)
-- End of remainingTimeMetric_speed_derivatives_decay

include hM hD hpos in
/-- The exponential bounds for each derivative have a finite, explicitly
evaluated tail integral, uniform in the spatial point. -/
theorem remainingTimeMetric_speed_integrable_majorant {b K C β : ℝ} (hb : 0 < b) (hβ : 0 < β)
    (hscalar : ∀ᶠ t in 𝓝[<] T, ∀ x : M, (T - t) * P.S.scalar t x ≤ K)
    (hspeed : ∀ᶠ σ in atTop, ∀ x : M,
      let g := P.S.remainingTimeMetric T b hb σ
      √(normSq0S g x 2 (remainingTimeMetricSpeed g x)) ≤ C * Real.exp (-β * σ)) (j : ℕ) :
    let γ := β / 2 ^ j
    ∃ A σ₀ : ℝ, 0 < γ ∧ 0 ≤ A ∧
      (∀ σ ≥ σ₀, ∀ x : M,
        let g := P.S.remainingTimeMetric T b hb σ
        √(normSq0S g x (2 + j) (iterCov g 2 (remainingTimeMetricSpeed g) j x)) ≤
          A * Real.exp (-γ * σ)) ∧
      ∀ a : ℝ, IntegrableOn (fun s : ℝ => A * Real.exp (-γ * s)) (Ioi a) ∧
        ∫ s in Ioi a, A * Real.exp (-γ * s) = A / γ * Real.exp (-γ * a) := by
  obtain ⟨A, hA, hdecay⟩ := remainingTimeMetric_speed_derivatives_decay hT hM hpos P hD
    hb hscalar hspeed j
  obtain ⟨σ₀, hσ₀⟩ := eventually_atTop.mp hdecay
  let γ := β / 2 ^ j
  have hγ : 0 < γ := by dsimp only [γ]; positivity
  refine ⟨A, σ₀, hγ, hA, hσ₀, ?_⟩
  intro a
  have hint := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hγ) a
  refine ⟨hint.const_mul A, ?_⟩
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hγ)]
  ring
-- End of remainingTimeMetric_speed_integrable_majorant

omit [SigmaCompactSpace M] in
include hM in
private theorem norm_curvature_derivative_on_window (g : ℝ → SmoothRiemannianMetric I M)
    {J : RealTimeInterval} (hg : MetricFamilySmoothOn J g) {a : ℝ} (ha : 0 < a)
    (hreg : Icc 0 a ⊆ J.regular) (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ σ ∈ Icc 0 a, ∀ x : M,
      √(normSq0S (g σ) x (4 + j) (iterCov (g σ) 4 (metricRm04 (g σ)) j x)) ≤ B := by
  let : I.Boundaryless := hM.2.2.1
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hM.2.2.2]; decide⟩
  have hgram (x₀ : M) (i j : Fin (Module.finrank ℝ E)) :
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix
          (g p.1) x₀ p.2 i j) (Icc 0 a ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) := by
    apply (hg.frameCompSmooth (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber x₀)
      (by
        rw [DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber_eq_localFrame]
        exact (trivializationAt E (TangentSpace I) x₀).isLocalFrameOn_localFrame_baseSet
          I ∞ (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E)) i j).mono
    exact Set.prod_mono hreg Subset.rfl
  have hc := (covariantRiemannNormSq_contMDiffOn g (Icc 0 a) (uniqueDiffOn_Icc ha)
    hgram j).continuousOn
  have hcont := Real.continuous_sqrt.comp_continuousOn hc
  have hcomp : IsCompact (Icc 0 a ×ˢ (univ : Set M)) := isCompact_Icc.prod hM.1.isCompact_univ
  obtain ⟨B, hB⟩ := (hcomp.image_of_continuousOn hcont).bddAbove
  refine ⟨max 0 B, le_max_left _ _, ?_⟩
  intro σ hσ x
  apply (hB (show _ ∈ _ from ⟨(σ, x), ⟨hσ, mem_univ _⟩, rfl⟩)).trans (le_max_right _ _)

include hM hD hpos in
/-- If the logarithmic clock starts at a regular time, each derivative has
one exponential upper bound for the whole half-line. The finite interval before
the late estimate starts is covered by joint smoothness and spatial compactness. -/
theorem remainingTimeMetric_speed_derivatives_on_halfLine {b K C β : ℝ} (hb : 0 < b)
    (hβ : 0 < β) (hreg : ∀ σ ≥ 0, logObservationTime T b σ ∈ P.D.regular)
    (hscalar : ∀ᶠ t in 𝓝[<] T, ∀ x : M, (T - t) * P.S.scalar t x ≤ K)
    (hspeed : ∀ σ ≥ 0, ∀ x : M,
      let g := P.S.remainingTimeMetric T b hb σ
      √(normSq0S g x 2 (remainingTimeMetricSpeed g x)) ≤ C * Real.exp (-β * σ)) (j : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ σ ≥ 0, ∀ x : M,
      let g := P.S.remainingTimeMetric T b hb σ
      √(normSq0S g x (2 + j) (iterCov g 2 (remainingTimeMetricSpeed g) j x)) ≤
        A * Real.exp (-(β / 2 ^ j) * σ) := by
  let G := P.S.remainingTimeMetric T b hb
  cases j with
  | zero =>
    refine ⟨max 0 C, le_max_left _ _, ?_⟩
    intro σ hσ x
    simpa only [pow_zero, div_one] using!
      (hspeed σ hσ x).trans (mul_le_mul_of_nonneg_right (le_max_right 0 C) (Real.exp_pos _).le)
  | succ j =>
    have hlh := ((eventually_ge_atTop (0 : ℝ))).mono hspeed
    obtain ⟨A, hA, hlate⟩ := remainingTimeMetric_speed_derivatives_decay hT hM hpos P hD
      hb hscalar hlh (j + 1)
    obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp hlate
    let a := max 1 t₀
    have ha : 0 < a := zero_lt_one.trans_le (le_max_left _ _)
    let γ := β / 2 ^ (j + 1)
    have hγ : 0 ≤ γ := by dsimp only [γ]; positivity
    let J := logarithmicRegularInterval P.D T b (hreg 0 le_rfl)
    have hg := remainingTimeMetric_family_smooth P.S P.isSmooth.isSolution hb (hreg 0 le_rfl)
    have hJ : Icc 0 a ⊆ J.regular := fun σ hσ => hreg σ hσ.1
    obtain ⟨B, hB, hearly⟩ := norm_curvature_derivative_on_window hM G hg ha hJ (j + 1)
    let D := 2 * (√(3 : ℝ) * B)
    have hD0 : 0 ≤ D := by dsimp only [D]; positivity
    let F := max A (D * Real.exp (γ * a))
    refine ⟨F, hA.trans (le_max_left _ _), ?_⟩
    intro σ hσ x
    by_cases hl : a ≤ σ
    · exact (ht₀ σ ((le_max_right _ _).trans hl) x).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    have hσa := le_of_not_ge hl
    have hh := Real.sqrt_le_sqrt (_root_.RicciFlow.TraceFreeRicci.normSq_iterCov_ricci_le
      (k := j + 1) (G σ) x)
    rw [hM.2.2.2, Nat.cast_ofNat, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)] at hh
    change √(normSq0S (G σ) x _ (iterCov (G σ) 2 (remainingTimeMetricSpeed (G σ)) (j + 1) x)) ≤ _
    rw [norm_iterCov_remainingTimeMetricSpeed]
    have hraw : _ ≤ D := mul_le_mul_of_nonneg_left
      (hh.trans (mul_le_mul_of_nonneg_left (hearly σ ⟨hσ, hσa⟩ x) (Real.sqrt_nonneg _)))
      (by norm_num)
    apply hraw.trans
    have he := Real.one_le_exp (mul_nonneg hγ (sub_nonneg.mpr hσa))
    calc
      D ≤ D * Real.exp (γ * (a - σ)) := le_mul_of_one_le_right hD0 he
      _ = (D * Real.exp (γ * a)) * Real.exp (-γ * σ) := by
        rw [show γ * (a - σ) = γ * a + -γ * σ by ring, Real.exp_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
-- End of remainingTimeMetric_speed_derivatives_on_halfLine

end DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci

end
end
