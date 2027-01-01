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
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
import DifferentialGeometry.Geometry.Metric.Comparison.CurveLength
import DifferentialGeometry.Geometry.Metric.Distance.Finiteness
import DifferentialGeometry.Geometry.Comparison.Distance.Continuity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.Measure.DensityRegularity
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

section
/-! # Interpolation of covariant derivatives along geodesics -/

open Set Filter Bundle DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open scoped _root_.Manifold ContDiff _root_.Topology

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
/-! # Tensor interpolation from bounds on a geodesic ball -/

open Bundle Filter Set Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open scoped _root_.Manifold ContDiff _root_.Topology

noncomputable section
namespace RicciFlow.TensorInterpolation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [NeZero (Module.finrank ℝ E)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [CompleteSpace E] in
private theorem complete_geodesic_for_ball (g : SmoothRiemannianMetric I M)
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

/-- Only the tensor and Hessian bounds on the closed radius-r ball around
the evaluation point are needed in the geodesic interpolation estimate. -/
theorem gradient_norm_le_on_ball {s : ℕ} (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g)
    (T : Tensor0SField (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s)
    (x : M) {r A B : ℝ} (hr : 0 < r)
    (hT : ∀ y, riemannianEDistOf g x y ≤ ENNReal.ofReal r → √(normSq0S g y s (T y)) ≤ A)
    (hH : ∀ y, riemannianEDistOf g x y ≤ ENNReal.ofReal r →
      √(normSq0S g y (s + 2) (iterCov g s T 2 y)) ≤ B) :
    √(normSq0S g x (s + 1) (covStep g s T x)) ≤
      √(Module.finrank ℝ E : ℝ) * (2 * A / r + B * r / 2) := by
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  let d := 2 * A / r + B * r / 2
  have hd : 0 ≤ d := by
    have hA := (Real.sqrt_nonneg _).trans (hT x (by simp [riemannianEDistOf_self]))
    have hB := (Real.sqrt_nonneg _).trans (hH x (by simp [riemannianEDistOf_self]))
    dsimp only [d]
    positivity
  have hdir (i) : √(normSq0S g x s (tensor0SCurry s x (covStep g s T x) (b i))) ≤ d := by
    obtain ⟨γ, hγ, hgeo, hstart, hv⟩ := complete_geodesic_for_ball g hg x (b i)
    subst x
    have hcont : ContMDiff 𝓘(ℝ, ℝ) I 1 γ := hγ.of_le (by decide)
    have hu (t : ℝ) :
        g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) = 1 := by
      rw [HopfRinow.geodesic_speed_constant g hgeo hcont t 0, hv]
      simpa using hb i i
    have hball (t : ℝ) (ht : t ∈ Icc 0 r) :
        riemannianEDistOf g (γ 0) (γ t) ≤ ENNReal.ofReal r := by
      apply (riemannianEDistOf_le_arcLength g ht.1 hcont.contMDiffOn).trans
      have hlen : Variation.arcLength g γ 0 t = t := by
        unfold Variation.arcLength
        calc
          _ = ∫ _ in (0 : ℝ)..t, (1 : ℝ) := by
            apply intervalIntegral.integral_congr
            exact fun u _ => (congrArg Real.sqrt (hu u)).trans Real.sqrt_one
          _ = t := by simp
      rw [hlen]
      exact ENNReal.ofReal_le_ofReal ht.2
    exact directional_norm_le_along_geodesic g T γ hγ hgeo b hb i hv hr
      (hT _ (hball 0 ⟨le_rfl, hr.le⟩)) (hT _ (hball r ⟨hr.le, le_rfl⟩))
      (fun t ht => hH _ (hball t ht))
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
-- End of gradient_norm_le_on_ball

end RicciFlow.TensorInterpolation

end
end

section
/-! # Supremum interpolation between two covariant derivative orders -/

open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open scoped _root_.Manifold ContDiff _root_.Topology

noncomputable section

namespace RicciFlow.TensorInterpolation

/-- Weights that turn each adjacent-order Taylor estimate into a bound by
the two neighboring weighted norms. -/
private def weight (h L : ℝ) (i : ℕ) := h ^ i * L ^ (i ^ 2)

private theorem weight_succ (h L : ℝ) (i : ℕ) :
    weight h L (i + 1) = weight h L i * (h * L ^ (2 * i + 1)) := by
  rw [weight, weight, show (i + 1) ^ 2 = i ^ 2 + (2 * i + 1) by ring, pow_add, pow_succ h]
  ring

private theorem weighted_three_terms {c h L : ℝ} (hh : 0 < h) (hL : 0 < L)
    (a : ℕ → ℝ) (i : ℕ)
    (hbound : ∀ r > 0, a (i + 1) ≤ c * (2 * a i / r + r * a (i + 2) / 2)) :
    L * (a (i + 1) * weight h L (i + 1)) ≤
      c * (a i * weight h L i + a (i + 2) * weight h L (i + 2)) := by
  let d := h * L ^ (2 * i + 1)
  have hd : 0 < d := by dsimp [d]; positivity
  have hnext : weight h L (i + 1) = weight h L i * d := weight_succ h L i
  have hlast : weight h L (i + 2) = weight h L (i + 1) * (d * L ^ 2) := by
    rw [weight_succ h L (i + 1), show 2 * (i + 1) + 1 = (2 * i + 1) + 2 by omega, pow_add]
    dsimp only [d]
    ring
  have hw : 0 ≤ weight h L (i + 1) := by dsimp [weight]; positivity
  have htrial := hbound (2 * L * d) (by positivity)
  calc
    L * (a (i + 1) * weight h L (i + 1)) ≤
        L * ((c * (2 * a i / (2 * L * d) + (2 * L * d) * a (i + 2) / 2)) *
          weight h L (i + 1)) := by gcongr
    _ = _ := by rw [hlast, hnext]; field_simp
-- End of weighted_three_terms

/-- With a strict barrier coefficient any positive maximum has to occur at
one of the two endpoints of the finite list. -/
private theorem max_le_of_neighbors {c L : ℝ} (hc : 0 ≤ c) (hL : 2 * c < L)
    {m : ℕ} (b : ℕ → ℝ) (hb0 : 0 ≤ b 0)
    (h : ∀ i, i + 2 ≤ m → L * b (i + 1) ≤ c * (b i + b (i + 2))) (j : ℕ) (hj : j ≤ m) :
    b j ≤ max (b 0) (b m) := by
  obtain ⟨i, hi, hmax⟩ := (Finset.range (m + 1)).exists_max_image b ⟨0, by simp⟩
  have him : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hji := hmax j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  by_cases he0 : i = 0
  · exact hji.trans (he0 ▸ le_max_left _ _)
  by_cases hem : i = m
  · exact hji.trans (hem ▸ le_max_right _ _)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he0
  by_contra! hf
  have hp : 0 < b (k + 1) := ((hb0.trans (le_max_left _ _)).trans_lt hf).trans_le hji
  have hk : k + 2 ≤ m := by omega
  have hl := hmax k (Finset.mem_range.mpr (by omega))
  have hr := hmax (k + 2) (Finset.mem_range.mpr (by omega))
  have h' := (h k hk).trans (mul_le_mul_of_nonneg_left (add_le_add hl hr) hc)
  nlinarith only [h', mul_pos (sub_pos.mpr hL) hp]
-- End of max_le_of_neighbors

private theorem weight_at_rescaled_length {h L : ℝ} (hL : 0 < L) (j m : ℕ) (hj : j ≤ m) :
    weight (h / L ^ m) L j = h ^ j / L ^ (j * (m - j)) := by
  have he : m * j = j ^ 2 + j * (m - j) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [Nat.add_sub_cancel_left]
    ring
  dsimp only [weight]
  rw [div_pow, ← pow_mul, he, pow_add]
  field_simp

/-- The scale-parametrized interpolation inequality for any nonnegative finite
string satisfying the adjacent Taylor inequalities. -/
private theorem norm_mul_length_pow_le {c L : ℝ} (hc : 0 ≤ c) (hL : 2 * c < L)
    (m : ℕ) (a : ℕ → ℝ)
    (ha0 : 0 ≤ a 0)
    (hstep : ∀ i, i + 2 ≤ m → ∀ r > 0, a (i + 1) ≤ c * (2 * a i / r + r * a (i + 2) / 2))
    (j : ℕ) (hj : j ≤ m) (h : ℝ) (hh : 0 < h) :
    a j * h ^ j ≤ L ^ (j * (m - j)) * max (a 0) (a m * h ^ m) := by
  have hp : 0 < L := (by positivity : 0 ≤ 2 * c).trans_lt hL
  let u := h / L ^ m
  have hu : 0 < u := div_pos hh (pow_pos hp _)
  let b := fun i => a i * weight u L i
  have h0 : b 0 = a 0 := by simp [b, weight]
  have hlast : b m = a m * h ^ m := by simp [b, u, weight_at_rescaled_length hp m m le_rfl]
  have hrec (i : ℕ) (hi : i + 2 ≤ m) : L * b (i + 1) ≤ c * (b i + b (i + 2)) :=
    weighted_three_terms hu hp a i (hstep i hi)
  have hmax := max_le_of_neighbors hc hL b (h0 ▸ ha0) hrec j hj
  rw [h0, hlast] at hmax
  change a j * weight (h / L ^ m) L j ≤ _ at hmax
  rw [weight_at_rescaled_length hp j m hj, ← mul_div_assoc] at hmax
  simpa only [mul_comm (max _ _) _] using (div_le_iff₀ (pow_pos hp _)).mp hmax
-- End of norm_mul_length_pow_le

private theorem optimize_positive_endpoints {L A B : ℝ} (hL : 0 < L)
    (hA : 0 < A) (hB : 0 < B) {m j : ℕ} (hm : 0 < m) {X : ℝ}
    (h : ∀ r > 0, X * r ^ j ≤ L ^ (j * (m - j)) * max A (B * r ^ m)) :
    X ≤ L ^ (j * (m - j)) * A ^ (1 - (j : ℝ) / m) * B ^ ((j : ℝ) / m) := by
  let r := (A / B) ^ ((m : ℝ)⁻¹)
  have hr : 0 < r := Real.rpow_pos_of_pos (div_pos hA hB) _
  have hrm : r ^ m = A / B := Real.rpow_inv_natCast_pow (div_pos hA hB).le hm.ne'
  have hrj : r ^ j = A ^ ((j : ℝ) / m) / B ^ ((j : ℝ) / m) := by
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hA hB).le,
      show (m : ℝ)⁻¹ * (j : ℝ) = (j : ℝ) / m by ring,
      Real.div_rpow hA.le hB.le]
  have hh := h r hr
  rw [hrm, show B * (A / B) = A by field_simp, max_self] at hh
  apply ((le_div_iff₀ (pow_pos hr j)).mpr hh).trans_eq
  rw [hrj, Real.rpow_sub hA, Real.rpow_one]
  field_simp

private theorem optimize_endpoints {L A B : ℝ} (hL : 0 < L) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {m j : ℕ} (hm : 0 < m) (hj : j ≤ m) {X : ℝ}
    (h : ∀ r > 0, X * r ^ j ≤ L ^ (j * (m - j)) * max A (B * r ^ m)) :
    X ≤ L ^ (j * (m - j)) * A ^ (1 - (j : ℝ) / m) * B ^ ((j : ℝ) / m) := by
  let q := (j : ℝ) / m
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hq0 : 0 ≤ q := by dsimp only [q]; positivity
  have hq1 : 0 ≤ 1 - q := sub_nonneg.mpr ((div_le_one hm').mpr (by exact_mod_cast hj))
  let F := fun ε : ℝ => L ^ (j * (m - j)) * (A + ε) ^ (1 - q) * (B + ε) ^ q
  have hc : Continuous F := (continuous_const.mul
    ((Real.continuous_rpow_const hq1).comp (continuous_const.add continuous_id))).mul
      ((Real.continuous_rpow_const hq0).comp (continuous_const.add continuous_id))
  have ht : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) := hc.continuousAt.continuousWithinAt
  have hnear : ∀ᶠ ε in 𝓝[>] (0 : ℝ), X ≤ F ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    change 0 < ε at hε
    refine optimize_positive_endpoints hL (by linarith : 0 < A + ε) (by linarith : 0 < B + ε) hm ?_
    intro r hr
    apply (h r hr).trans
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hL.le _)
    exact max_le_max (by linarith) (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hr.le _))
  simpa only [F, q, add_zero] using le_of_tendsto_of_tendsto tendsto_const_nhds ht hnear
-- End of optimize_endpoints

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Supremum of the Hilbert–Schmidt norm of the specified covariant derivative.
The estimates below supply boundedness of the range in this definition. -/
def covariantDerivativeSupNorm (g : SmoothRiemannianMetric I M) {s : ℕ}
    (W : Tensor0SField (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s) (j : ℕ) : ℝ :=
  ⨆ x : M, √(normSq0S g x (s + j) (iterCov g s W j x))

variable [I.Boundaryless] [Nonempty M] [NeZero (Module.finrank ℝ E)]
  [CompleteSpace E] [SigmaCompactSpace M]

/-- Supremum interpolation between the zeroth and the m-th covariant derivative
on a complete manifold. On a noncompact slice the derivatives through order m
are assumed bounded. The constant depends only on dimension and derivative orders. -/
theorem covariantDerivativeSupNorm_interpolation (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) {s : ℕ}
    (W : Tensor0SField (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s)
    {m : ℕ} (hm : 0 < m)
    (hbounded : ∀ k ≤ m, ∃ D : ℝ, ∀ x : M,
      √(normSq0S g x (s + k) (iterCov g s W k x)) ≤ D) (j : ℕ) (hj : j ≤ m) :
    covariantDerivativeSupNorm g W j ≤
      (2 * √(Module.finrank ℝ E : ℝ)) ^ (j * (m - j)) *
        (covariantDerivativeSupNorm g W 0) ^ (1 - (j : ℝ) / m) *
        (covariantDerivativeSupNorm g W m) ^ ((j : ℝ) / m) := by
  let a := covariantDerivativeSupNorm g W
  let c := √(Module.finrank ℝ E : ℝ)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hb (k : ℕ) (hk : k ≤ m) : BddAbove (range
      (fun x : M => √(normSq0S g x (s + k) (iterCov g s W k x)))) := by
    obtain ⟨D, hD⟩ := hbounded k hk
    exact ⟨D, by rintro _ ⟨y, rfl⟩; exact hD y⟩
  have hpt (k : ℕ) (hk : k ≤ m) (x : M) :
      √(normSq0S g x (s + k) (iterCov g s W k x)) ≤ a k := le_ciSup (hb k hk) x
  have ha (k : ℕ) (hk : k ≤ m) : 0 ≤ a k :=
    (Real.sqrt_nonneg _).trans (hpt k hk (Classical.arbitrary M))
  have hstep (i : ℕ) (hi : i + 2 ≤ m) (r : ℝ) (hr : 0 < r) :
      a (i + 1) ≤ c * (2 * a i / r + r * a (i + 2) / 2) := by
    apply ciSup_le
    intro x
    have h := gradient_norm_le_of_complete g hg (iterCov g s W i)
      (hpt i (by omega)) (hpt (i + 2) hi) x hr
    simpa only [mul_comm (a (i + 2)) r] using! h
  let F := fun L : ℝ => L ^ (j * (m - j)) * (a 0) ^ (1 - (j : ℝ) / m) * (a m) ^ ((j : ℝ) / m)
  have hf : Continuous F := ((continuous_id.pow _).mul continuous_const).mul continuous_const
  have ht : Tendsto F (𝓝[>] (2 * c)) (𝓝 (F (2 * c))) := hf.continuousAt.continuousWithinAt
  have hl : ∀ᶠ L in 𝓝[>] (2 * c), a j ≤ F L := by
    filter_upwards [self_mem_nhdsWithin] with L hL
    change 2 * c < L at hL
    exact optimize_endpoints ((by positivity : 0 ≤ 2 * c).trans_lt hL) (ha 0 (Nat.zero_le _))
      (ha m le_rfl) hm hj (norm_mul_length_pow_le hc hL m a (ha 0 (Nat.zero_le _)) hstep j hj)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds ht hl
-- End of covariantDerivativeSupNorm_interpolation

private theorem norm_iterCov_le_of_bounded (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) {s : ℕ}
    (W : Tensor0SField (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s)
    {m : ℕ} (hm : 0 < m)
    (hbounded : ∀ k ≤ m, ∃ D : ℝ, ∀ x : M,
      √(normSq0S g x (s + k) (iterCov g s W k x)) ≤ D) {A B : ℝ}
    (hA : ∀ x, √(normSq0S g x s (W x)) ≤ A)
    (hB : ∀ x, √(normSq0S g x (s + m) (iterCov g s W m x)) ≤ B)
    (j : ℕ) (hj : j ≤ m) (x : M) :
    √(normSq0S g x (s + j) (iterCov g s W j x)) ≤
      (2 * √(Module.finrank ℝ E : ℝ)) ^ (j * (m - j)) *
        A ^ (1 - (j : ℝ) / m) * B ^ ((j : ℝ) / m) := by
  have hb (k : ℕ) (hk : k ≤ m) : BddAbove (range
      (fun y : M => √(normSq0S g y (s + k) (iterCov g s W k y)))) := by
    obtain ⟨D, hD⟩ := hbounded k hk
    exact ⟨D, by rintro _ ⟨y, rfl⟩; exact hD y⟩
  have hi := covariantDerivativeSupNorm_interpolation g hg W hm hbounded j hj
  have h0 : covariantDerivativeSupNorm g W 0 ≤ A := ciSup_le hA
  have hmB : covariantDerivativeSupNorm g W m ≤ B := ciSup_le hB
  have hn (k : ℕ) (hk : k ≤ m) : 0 ≤ covariantDerivativeSupNorm g W k :=
    (Real.sqrt_nonneg _).trans (le_ciSup (hb k hk) x)
  have hz : 0 ≤ (j : ℝ) / m := by positivity
  have h1 : 0 ≤ 1 - (j : ℝ) / m := sub_nonneg.mpr
    ((div_le_one (by exact_mod_cast hm)).mpr (by exact_mod_cast hj))
  apply ((le_ciSup (hb j hj) x).trans hi).trans
  have hleft := Real.rpow_le_rpow (hn 0 (Nat.zero_le _)) h0 h1
  have hright := Real.rpow_le_rpow (hn m le_rfl) hmB hz
  exact mul_le_mul (mul_le_mul_of_nonneg_left hleft (by positivity)) hright
    (Real.rpow_nonneg (hn m le_rfl) _)
    (mul_nonneg (by positivity) (Real.rpow_nonneg ((hn 0 (Nat.zero_le _)).trans h0) _))

section CompleteSlices

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {J : ModelWithCorners ℝ F H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold J ∞ N] [T2Space N] [J.Boundaryless] [PreconnectedSpace N] [SigmaCompactSpace N]
  [NeZero (Module.finrank ℝ F)]

/-- If the step is at most half of the remaining radial room, the next
point stays in the ball and retains at least half of the original cutoff. -/
private theorem radial_cutoff_step {R u v a : ℝ} (hR : 0 < R)
    (hu : u ≤ R) (ha : a ≤ R / 2) (hv : v ≤ u + a * max 0 (1 - u / R)) :
    v ≤ R ∧ max 0 (1 - u / R) ≤ 2 * max 0 (1 - v / R) := by
  have hs : 0 ≤ 1 - u / R := sub_nonneg.mpr ((div_le_one hR).mpr hu)
  rw [max_eq_right hs] at hv ⊢
  have ht := hv.trans (add_le_add_right (mul_le_mul_of_nonneg_right ha hs) u)
  have ht' : v ≤ (u + R) / 2 := ht.trans_eq (by field_simp; ring)
  have hvR : v ≤ R := by linarith only [ht', hu]
  refine ⟨hvR, ?_⟩
  rw [max_eq_right (sub_nonneg.mpr ((div_le_one hR).mpr hvR))]
  field_simp
  linarith only [ht']

private theorem weight_cutoff_comparison {u v L : ℝ} (hv : 0 ≤ v) (hL : 0 < L)
    (hu : 0 ≤ u) (huv : u ≤ 2 * v) {k m : ℕ} (hk : k ≤ m) :
    weight u L k ≤ 2 ^ m * weight v L k := by
  dsimp only [weight]
  calc
    u ^ k * L ^ (k ^ 2) ≤ (2 * v) ^ k * L ^ (k ^ 2) := by gcongr
    _ ≤ 2 ^ m * (v ^ k * L ^ (k ^ 2)) := by
      rw [mul_pow, mul_assoc]
      gcongr
      norm_num

private theorem local_weighted_step {c u L b₀ b₂ a : ℝ} (hu : 0 < u)
    (hL : 0 < L) (i : ℕ)
    (h : a ≤ c * (2 * (b₀ / weight u L i) / (2 * L * (u * L ^ (2 * i + 1))) +
      (b₂ / weight u L (i + 2)) * (2 * L * (u * L ^ (2 * i + 1))) / 2)) :
    L * (a * weight u L (i + 1)) ≤ c * (b₀ + b₂) := by
  let d := u * L ^ (2 * i + 1)
  have hd : 0 < d := by dsimp only [d]; positivity
  have hw : 0 < weight u L i := by dsimp only [weight]; positivity
  have hnext : weight u L (i + 1) = weight u L i * d := weight_succ u L i
  have hlast : weight u L (i + 2) = weight u L (i + 1) * (d * L ^ 2) := by
    rw [weight_succ u L (i + 1), show 2 * (i + 1) + 1 = (2 * i + 1) + 2 by omega, pow_add]
    dsimp only [d]
    ring
  change a ≤ c * (2 * (b₀ / weight u L i) / (2 * L * d) +
    (b₂ / weight u L (i + 2)) * (2 * L * d) / 2) at h
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h (by rw [hnext]; positivity)) hL.le).trans_eq
  rw [hlast, hnext]
  field_simp

/-- On a complete connected slice the two endpoint bounds already bound
every intermediate derivative. A compact ball and a distance cutoff make
the finite order maximum argument valid without global intermediate bounds. -/
private theorem bounded_intermediate_on_complete (g : SmoothRiemannianMetric J N)
    (hg : RiemannianMetricComplete g) {s : ℕ}
    (W : Tensor0SField (I := J) (M := N) (n := (∞ : WithTop ℕ∞)) s)
    {m : ℕ} {A B : ℝ} (hA : ∀ y, √(normSq0S g y s (W y)) ≤ A)
    (hB : ∀ y, √(normSq0S g y (s + m) (iterCov g s W m y)) ≤ B) (j : ℕ) (hj : j ≤ m) :
    ∃ D : ℝ, ∀ p : N, √(normSq0S g p (s + j) (iterCov g s W j p)) ≤ D := by
  let c := √(Module.finrank ℝ F : ℝ)
  let L := 2 * (2 ^ m * c) + 1
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hd : 0 ≤ (2 : ℝ) ^ m * c := by positivity
  have hL1 : 1 ≤ L := by dsimp only [L]; linarith only [hd]
  have hL : 0 < L := zero_lt_one.trans_le hL1
  let R := 4 * L ^ (2 * m + 2)
  have hR : 0 < R := by dsimp only [R]; positivity
  let U := fun (k : ℕ) (y : N) => √(normSq0S g y (s + k) (iterCov g s W k y))
  have hU (k) : Continuous (U k) := Real.continuous_sqrt.comp
    (DifferentialGeometry.PDE.RicciFlow.normSq0S_continuous g (iterCov g s W k))
  refine ⟨max A (B * L ^ (m ^ 2)), ?_⟩
  intro p
  let d := fun (x y : N) => (riemannianEDistOf g x y).toReal
  have dtri (x y z : N) : d x z ≤ d x y + d y z := by
    rw [← ENNReal.toReal_add (riemannianEDistOf_ne_top g x y) (riemannianEDistOf_ne_top g y z)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨riemannianEDistOf_ne_top g x y, riemannianEDistOf_ne_top g y z⟩)
      (riemannianEDistOf_triangle g x y z)
  have dball (x y : N) {r : ℝ} (hr : 0 ≤ r) :
      riemannianEDistOf g x y ≤ ENNReal.ofReal r ↔ d x y ≤ r := by
    rw [← ENNReal.toReal_le_toReal (riemannianEDistOf_ne_top g x y) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hr]
  let K := {y : N | riemannianEDistOf g p y ≤ ENNReal.ofReal R}
  have hK : IsCompact K := hg.closedEBall_isCompact p R
  have hp : p ∈ K := by simp [K, riemannianEDistOf_self]
  let χ := fun y : N => max 0 (1 - d p y / R)
  have hχ (y : N) : 0 ≤ χ y := le_max_left _ _
  have hχ1 (y : N) : χ y ≤ 1 := max_le zero_le_one (by
    have hn : 0 ≤ d p y / R := div_nonneg ENNReal.toReal_nonneg hR.le
    linarith only [hn])
  have hχp : χ p = 1 := by simp [χ, d, riemannianEDistOf_self]
  have hdcont : Continuous (d p) :=
    continuous_iff_continuousAt.mpr fun y =>
      (ENNReal.continuousAt_toReal (riemannianEDistOf_ne_top g p y)).comp
        (Geometry.Riemannian.continuous_riemannianEDist g p).continuousAt
  have hχcont : Continuous χ :=
    continuous_const.max (continuous_const.sub (hdcont.div_const _))
  let f := fun (k : ℕ) (y : N) => U k y * weight (χ y) L k
  have hfc (k) : Continuous (f k) :=
    (hU k).mul ((hχcont.pow _).mul continuous_const)
  choose z hz hmax using fun k => hK.exists_isMaxOn ⟨p, hp⟩ (hfc k).continuousOn
  let b := fun k => f k (z k)
  have hb (k : ℕ) : 0 ≤ b k := by
    dsimp only [b, f, U, weight]
    exact mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (pow_nonneg (hχ _) _) (pow_nonneg hL.le _))
  have hpoint (k : ℕ) (y : N) (hy : y ∈ K) : f k y ≤ b k := (isMaxOn_iff.mp (hmax k)) y hy
  have hrec (i : ℕ) (hi : i + 2 ≤ m) : L * b (i + 1) ≤ (2 ^ m * c) * (b i + b (i + 2)) := by
    let x := z (i + 1)
    have hx : d p x ≤ R := (dball p x hR.le).mp (hz _)
    by_cases hu : χ x = 0
    · have hbx : b (i + 1) = 0 := by
        change U (i + 1) x * weight (χ x) L (i + 1) = 0
        simp [hu, weight]
      rw [hbx, mul_zero]
      exact mul_nonneg hd (add_nonneg (hb _) (hb _))
    have hu' : 0 < χ x := lt_of_le_of_ne (hχ x) (Ne.symm hu)
    let a := 2 * L ^ (2 * i + 2)
    let r := 2 * L * (χ x * L ^ (2 * i + 1))
    have hr : 0 < r := by dsimp only [r]; positivity
    have hre : r = a * χ x := by dsimp only [r, a]; rw [pow_succ L (2 * i + 1)]; ring
    have ha : a ≤ R / 2 := by
      have hpow := pow_le_pow_right₀ hL1 (show 2 * i + 2 ≤ 2 * m + 2 by omega)
      dsimp only [a, R]
      linarith only [hpow]
    have hloc (k : ℕ) (hk : k ≤ m) (y : N) (hy : riemannianEDistOf g x y ≤ ENNReal.ofReal r) :
        U k y ≤ 2 ^ m * b k / weight (χ x) L k := by
      have hy' := (dtri p x y).trans (add_le_add_right ((dball x y hr.le).mp hy) _)
      rw [hre] at hy'
      obtain ⟨hyR, hhalf⟩ := radial_cutoff_step hR hx ha hy'
      have hh := weight_cutoff_comparison (hχ y) hL (hχ x) hhalf hk
      apply (le_div_iff₀ (show 0 < weight (χ x) L k by dsimp only [weight]; positivity)).mpr
      calc
        U k y * weight (χ x) L k ≤ U k y * (2 ^ m * weight (χ y) L k) :=
          mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg _)
        _ = 2 ^ m * f k y := by dsimp only [f]; ring
        _ ≤ 2 ^ m * b k := mul_le_mul_of_nonneg_left
          (hpoint k y ((dball p y hR.le).mpr hyR)) (by positivity)
    have ht := gradient_norm_le_on_ball g hg (iterCov g s W i) x hr
      (hloc i (by omega)) (hloc (i + 2) hi)
    have hw := local_weighted_step (c := c) hu' hL i ht
    apply hw.trans_eq
    ring
  have h0 : b 0 ≤ A := by simpa [b, f, weight, U] using! hA (z 0)
  have hm : b m ≤ B * L ^ (m ^ 2) := by
    have hw : weight (χ (z m)) L m ≤ L ^ (m ^ 2) := by
      dsimp only [weight]
      exact mul_le_of_le_one_left (pow_nonneg hL.le _) (pow_le_one₀ (hχ _) (hχ1 _))
    exact mul_le_mul (hB _) hw (by dsimp only [weight]; positivity [hχ (z m)])
      ((Real.sqrt_nonneg _).trans (hB p))
  have hbar : 2 * (2 ^ m * c) < L := by dsimp only [L]; linarith
  have htop := (max_le_of_neighbors hd hbar b (hb 0) hrec j hj).trans (max_le_max h0 hm)
  have hw1 : 1 ≤ weight (χ p) L j := by simpa [hχp, weight] using one_le_pow₀ hL1 (n := j ^ 2)
  exact ((le_mul_of_one_le_right (Real.sqrt_nonneg _) hw1).trans (hpoint j p hp)).trans htop
-- End of bounded_intermediate_on_complete

/-- On a complete connected manifold the zeroth- and m-th-order bounds alone
control every intermediate covariant derivative in supremum norm. -/
theorem norm_iterCov_interpolation_of_complete (g : SmoothRiemannianMetric J N)
    (hg : RiemannianMetricComplete g) {s : ℕ}
    (W : Tensor0SField (I := J) (M := N) (n := (∞ : WithTop ℕ∞)) s)
    {m : ℕ} (hm : 0 < m) {A B : ℝ}
    (hA : ∀ x, √(normSq0S g x s (W x)) ≤ A)
    (hB : ∀ x, √(normSq0S g x (s + m) (iterCov g s W m x)) ≤ B)
    (j : ℕ) (hj : j ≤ m) (x : N) :
    √(normSq0S g x (s + j) (iterCov g s W j x)) ≤
      (2 * √(Module.finrank ℝ F : ℝ)) ^ (j * (m - j)) *
        A ^ (1 - (j : ℝ) / m) * B ^ ((j : ℝ) / m) := by
  let : Nonempty N := ⟨x⟩
  exact norm_iterCov_le_of_bounded g hg W hm
    (bounded_intermediate_on_complete g hg W hA hB) hA hB j hj x
-- End of norm_iterCov_interpolation_of_complete

end CompleteSlices

section CompactSlices

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {J : ModelWithCorners ℝ F H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold J ∞ N] [T2Space N] [J.Boundaryless] [CompactSpace N]
  [NeZero (Module.finrank ℝ F)]

omit [J.Boundaryless] [NeZero (Module.finrank ℝ F)] in
private theorem bounded_iterCov_on_compact (g : SmoothRiemannianMetric J N) {s : ℕ}
    (W : Tensor0SField (I := J) (M := N) (n := (∞ : WithTop ℕ∞)) s) (j : ℕ) :
    BddAbove (range (fun x : N => √(normSq0S g x (s + j) (iterCov g s W j x)))) :=
  (isCompact_range (Real.continuous_sqrt.comp
    (DifferentialGeometry.PDE.RicciFlow.normSq0S_continuous g (iterCov g s W j)))).bddAbove

/-- On a compact manifold, smoothness automatically bounds all intermediate
derivatives. Only the two endpoint bounds are hypotheses of this estimate. -/
theorem norm_iterCov_interpolation_of_compact (g : SmoothRiemannianMetric J N) {s : ℕ}
    (W : Tensor0SField (I := J) (M := N) (n := (∞ : WithTop ℕ∞)) s)
    {m : ℕ} (hm : 0 < m) {A B : ℝ}
    (hA : ∀ x, √(normSq0S g x s (W x)) ≤ A)
    (hB : ∀ x, √(normSq0S g x (s + m) (iterCov g s W m x)) ≤ B)
    (j : ℕ) (hj : j ≤ m) (x : N) :
    √(normSq0S g x (s + j) (iterCov g s W j x)) ≤
      (2 * √(Module.finrank ℝ F : ℝ)) ^ (j * (m - j)) *
        A ^ (1 - (j : ℝ) / m) * B ^ ((j : ℝ) / m) := by
  let : Nonempty N := ⟨x⟩
  apply norm_iterCov_le_of_bounded g (RiemannianMetricComplete.of_compact _) W hm _ hA hB j hj x
  intro k _
  obtain ⟨D, hD⟩ := bounded_iterCov_on_compact g W k
  exact ⟨D, fun y => hD ⟨y, rfl⟩⟩
-- End of norm_iterCov_interpolation_of_compact

/-- For each order below m, endpoint decay at order zero and a bounded m-th
derivative give decay with (1−j/m) times the zeroth-order exponent. -/
theorem iterCov_decay_of_finite_order_bound {l : Filter ℝ}
    (g : ℝ → SmoothRiemannianMetric J N) {s : ℕ}
    (W : ℝ → Tensor0SField (I := J) (M := N) (n := (∞ : WithTop ℕ∞)) s)
    {m : ℕ} (hm : 0 < m) {A B β : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hzero : ∀ᶠ σ in l, ∀ x : N,
      √(normSq0S (g σ) x s (W σ x)) ≤ A * Real.exp (-β * σ))
    (htop : ∀ᶠ σ in l, ∀ x : N,
      √(normSq0S (g σ) x (s + m) (iterCov (g σ) s (W σ) m x)) ≤ B)
    (j : ℕ) (hj : j ≤ m) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ σ in l, ∀ x : N,
      √(normSq0S (g σ) x (s + j) (iterCov (g σ) s (W σ) j x)) ≤
        D * Real.exp (-(β * (1 - (j : ℝ) / m)) * σ) := by
  let q := (j : ℝ) / m
  let L := (2 * √(Module.finrank ℝ F : ℝ)) ^ (j * (m - j))
  let D := L * A ^ (1 - q) * B ^ q
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  refine ⟨D, mul_nonneg (mul_nonneg hL (Real.rpow_nonneg hA _)) (Real.rpow_nonneg hB _), ?_⟩
  filter_upwards [hzero, htop] with σ h₀ hmσ
  intro x
  have h := norm_iterCov_interpolation_of_compact (g σ) (W σ) hm h₀ hmσ j hj x
  apply h.trans_eq
  change L * (A * Real.exp (-β * σ)) ^ (1 - q) * B ^ q = D * Real.exp (-(β * (1 - q)) * σ)
  rw [Real.mul_rpow hA (Real.exp_pos _).le, ← Real.exp_mul]
  dsimp only [D]
  rw [show - β * σ * (1 - q) = -(β * (1 - q)) * σ by ring]
  ring
-- End of iterCov_decay_of_finite_order_bound

/-- If all higher derivative orders are uniformly bounded, every fixed
derivative retains any chosen exponent strictly below the original one.
The exponent may be chosen before the derivative order. -/
theorem iterCov_decay_with_arbitrary_loss {l : Filter ℝ} (hl : ∀ᶠ σ in l, 0 ≤ σ)
    (g : ℝ → SmoothRiemannianMetric J N) {s : ℕ}
    (W : ℝ → Tensor0SField (I := J) (M := N) (n := (∞ : WithTop ℕ∞)) s)
    {A β : ℝ} (hA : 0 ≤ A)
    (hzero : ∀ᶠ σ in l, ∀ x : N,
      √(normSq0S (g σ) x s (W σ x)) ≤ A * Real.exp (-β * σ))
    (hhigher : ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ σ in l, ∀ x : N,
      √(normSq0S (g σ) x (s + m) (iterCov (g σ) s (W σ) m x)) ≤ B)
    {γ : ℝ} (hγ : γ < β) (j : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ σ in l, ∀ x : N,
      √(normSq0S (g σ) x (s + j) (iterCov (g σ) s (W σ) j x)) ≤ D * Real.exp (-γ * σ) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max (j : ℝ) (β * j / (β - γ)))
  have hjm : (j : ℝ) < m := (le_max_left _ _).trans_lt hm
  have hpos : 0 < m := by exact_mod_cast (Nat.cast_nonneg j).trans_lt hjm
  have hj : j ≤ m := by exact_mod_cast hjm.le
  have he : β * j < (m : ℝ) * (β - γ) :=
    (div_lt_iff₀ (sub_pos.mpr hγ)).mp ((le_max_right _ _).trans_lt hm)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hpos
  have hγ' : γ < β * (1 - (j : ℝ) / m) := by
    field_simp [hm'.ne']
    nlinarith only [he]
  obtain ⟨B, hB, htop⟩ := hhigher m
  obtain ⟨D, hD, hrate⟩ := iterCov_decay_of_finite_order_bound g W hpos hA hB hzero htop j hj
  refine ⟨D, hD, ?_⟩
  filter_upwards [hrate, hl] with σ hσ ht
  intro x
  apply (hσ x).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hD)
  exact mul_le_mul_of_nonneg_right (neg_le_neg hγ'.le) ht
-- End of iterCov_decay_with_arbitrary_loss

end CompactSlices

end RicciFlow.TensorInterpolation

end
end
