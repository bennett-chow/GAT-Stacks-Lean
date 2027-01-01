import Continuation.SignatureConnectionTraceJet.HessianTrace
import Continuation.SignatureConnectionTraceJet.ProductJet
import Continuation.SignatureConnectionTraceJet.SlotTrace
import Continuation.SignatureLeadingJets.FrameTrace
import Continuation.SignatureRadialSecondJet.NormalHessian

/-! # Center jet of the inserted radial connection Laplacian -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry ContinuousAlternatingMap
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open scoped Manifold ContDiff Topology BigOperators

namespace IndexTheory
open CurvatureCoordinates4
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x
private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (elementaryCovectorBasis (k := 2) (Module.finBasis ℝ E)).finiteDimensional_of_finite

private theorem radial_laplacian_trace_products
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (p : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I p))
    (hON : ∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation p) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ radialTransportSectionDomain g p ∧
      ∀ y ∈ U,
        (∑ i : Fin 6, metricHodgeStarTwoFormEndomorphism g o y
          (rawBundleConnLap g ((LeviCivita g).alternating 2)
            (radialTransportAlternatingSection g p
              (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i])) y)
          ![radialTransportSection g p (b (pairLeft i)) y,
            radialTransportSection g p (b (pairRight i)) y]) =
        -∑ r : Fin 4, ∑ i : Fin 6, ∑ j : Fin 2,
          metricHodgeStarTwoFormEndomorphism g o y
            ((LeviCivita g).alternating 2
              (radialTransportAlternatingSection g p
                (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i])) y
              (radialTransportSection g p (b r) y))
            (Function.update (fun j => radialTransportSection g p
                (b (![pairLeft i, pairRight i] j)) y) j
              (LeviCivita g (radialTransportSection g p
                  (b (![pairLeft i, pairRight i] j))) y
                (radialTransportSection g p (b r) y))) := by
  classical
  obtain ⟨U, hU, hpU, hUD, hH⟩ := metricHodgeStar_radialTwoFormHessian_trace g o p b hON hpos
  obtain ⟨V, hV, hpV, _, hforms⟩ := radialTransportAlternatingSection_contMDiffOn g p
  refine ⟨U ∩ V, hU.inter hV, ⟨hpU, hpV⟩, fun y hy => hUD hy.1, ?_⟩
  intro y hy
  let D := (LeviCivita g).alternating 2
  let S := metricHodgeStarTwoFormEndomorphism g o
  let α (i : Fin 6) := radialTransportAlternatingSection g p
    (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i])
  let e (r : Fin 4) := radialTransportSection g p (b r) y
  let v (i : Fin 6) := ![e (pairLeft i), e (pairRight i)]
  let q : Fin (Module.finrank ℝ E) ≃ Fin 4 := finCongr o.dimension_eq
  have he (r s : Fin 4) : g.inner y (e r) (e s) = if r = s then 1 else 0 :=
    (radialTransportSection_inner_eq g p (b r) (b s) y (hUD hy.1)).trans (hON r s)
  have hα (i) : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) 2
      (fun z => (⟨z, α i z⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun z : M => TangentSpace I z [⋀^Fin 2]→L[ℝ] ℝ))) y :=
    ((hforms 2 _).contMDiffAt (hV.mem_nhds hy.2)).of_le (by simp)
  have hlap (i : Fin 6) : rawBundleConnLap g D (α i) y =
      ∑ r : Fin 4, D.hessian (LeviCivita g) (α i) y (e r) (e r) := by
    rw [rawBundleConnLap_eq_sum_hessian_of_orthonormal_of_contMDiffAt g D
      inferInstance (hα i) (fun r => e (q r)) (by
        intro r s
        simpa only [Equiv.apply_eq_iff_eq] using he (q r) (q s))]
    exact q.sum_comp (fun r => D.hessian (LeviCivita g) (α i) y (e r) (e r))
  change (∑ i : Fin 6, S y (rawBundleConnLap g D (α i) y) (v i)) = _
  simp_rw [hlap, _root_.map_sum, ContinuousAlternatingMap.sum_apply]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro r _
  exact hH y hy.1 (e r) (e r)

private theorem scalar_exp_contDiffAt (g : SmoothRiemannianMetric I M) {p : M} {f : M → ℝ}
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f p) :
    ContDiffAt ℝ 2 (fun z : E => f (expMap g p z)) 0 := by
  have he : ContMDiffAt 𝓘(ℝ, E) I 2
      (fun z : E => expMap g p (show TangentSpace I p from z)) 0 :=
    (expMap_contMDiffAt_infty_of_norm_lt_radius g p
      (by simpa only [norm_zero] using expMapC2Radius_pos g p)).of_le (by simp)
  have hf' : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f (expMap g p 0) := by
    simpa only [expMap_zero] using hf
  have hc : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2
      (fun z : E => f (expMap g p z)) (0 : E) := hf'.comp (0 : E) he
  exact hc.contDiffAt

private theorem hessian_as_iterated (g : SmoothRiemannianMetric I M) {p : M} {f : M → ℝ}
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f p) (X Y : TangentSpace I p) :
    abstractHessian g f p X Y =
      iteratedFDeriv ℝ 2 (fun z : E => f (expMap g p z)) 0 ![X, Y] := by
  rw [iteratedFDeriv_two_apply]
  exact abstractHessian_eq_fderiv_fderiv_expMap g hf X Y

private theorem scalar_hessian_sum {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric I M) {p : M} {f : ι → M → ℝ}
    (hf : ∀ i, ContMDiffAt I 𝓘(ℝ, ℝ) 2 (f i) p) (X Y : TangentSpace I p) :
    abstractHessian g (fun y => ∑ i, f i y) p X Y =
      ∑ i, abstractHessian g (f i) p X Y := by
  rw [hessian_as_iterated g (ContMDiffAt.sum (fun i _ => hf i))]
  rw [iteratedFDeriv_fun_sum_apply (fun i _ => scalar_exp_contDiffAt g (hf i))]
  simp only [_root_.sum_apply]
  exact Finset.sum_congr rfl (fun i _ => (hessian_as_iterated g (hf i) X Y).symm)

private theorem scalar_hessian_sub
    (g : SmoothRiemannianMetric I M) {p : M} {f h : M → ℝ}
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f p)
    (hh : ContMDiffAt I 𝓘(ℝ, ℝ) 2 h p) (X Y : TangentSpace I p) :
    abstractHessian g (fun y => f y - h y) p X Y =
      abstractHessian g f p X Y - abstractHessian g h p X Y := by
  rw [hessian_as_iterated g (hf.sub hh)]
  change iteratedFDeriv ℝ 2 ((fun z : E => f (expMap g p z)) -
    (fun z : E => h (expMap g p z))) 0 ![X, Y] = _
  rw [iteratedFDeriv_sub_apply (scalar_exp_contDiffAt g hf) (scalar_exp_contDiffAt g hh),
    _root_.sub_apply, ← hessian_as_iterated g hf, ← hessian_as_iterated g hh]

private theorem scalar_hessian_neg
    (g : SmoothRiemannianMetric I M) {p : M} {f : M → ℝ}
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f p) (X Y : TangentSpace I p) :
    abstractHessian g (fun y => -f y) p X Y = -abstractHessian g f p X Y := by
  rw [hessian_as_iterated g hf.neg]
  change iteratedFDeriv ℝ 2 (-(fun z : E => f (expMap g p z))) 0 ![X, Y] = _
  rw [iteratedFDeriv_neg_apply, _root_.neg_apply, ← hessian_as_iterated g hf]


omit [T2Space M] [I.Boundaryless] in
private theorem multilinear_eval_contMDiff {k : ℕ} {n : ℕ∞ω}
    {A : ∀ y : M, Bundle.continuousMultilinearMap ℝ k E (TangentSpace I) y}
    {W : Fin k → ∀ y : M, TangentSpace I y} {p : M}
    (hA : ContMDiffAt I (I.prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ)) n
      (fun y => (⟨y, A y⟩ : TotalSpace (ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ)
        (Bundle.continuousMultilinearMap ℝ k E (TangentSpace I)))) p)
    (hW : ∀ i, ContMDiffAt I I.tangent n (T% (W i)) p) :
    ContMDiffAt I 𝓘(ℝ, ℝ) n (fun y => A y (fun i => W i y)) p := by
  induction k with
  | zero =>
    have h := (contMDiffAt_multilinear_bundle_zero.mp hA).2
    convert h using 1
    funext y
    congr 1
    exact Subsingleton.elim _ _
  | succ k ih =>
    have h := ih (hA.multilinear_bundle_curry_left.clm_bundle_apply (hW 0))
      (fun i => hW i.succ)
    convert h using 1
    funext y
    change A y (fun i => W i y) = A y (Fin.cons (W 0 y) (fun i => W i.succ y))
    exact congrArg (A y) (Fin.cons_self_tail (fun i => W i y)).symm

omit [T2Space M] [I.Boundaryless] in
private theorem twoForm_eval_contMDiff {n : ℕ∞ω}
    {a : ∀ y : M, TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ}
    {q r : ∀ y : M, TangentSpace I y} {p : M}
    (ha : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) n
      (fun y => (⟨y, a y⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) p)
    (hq : ContMDiffAt I I.tangent n (T% q) p)
    (hr : ContMDiffAt I I.tangent n (T% r) p) :
    ContMDiffAt I 𝓘(ℝ, ℝ) n (fun y => a y ![q y, r y]) p := by
  have h := multilinear_eval_contMDiff ha.alternating_bundle_toMultilinear
    (W := ![q, r]) (by intro j; fin_cases j <;> assumption)
  convert h using 1
  funext y
  change a y ![q y, r y] = a y (fun j => ![q, r] j y)
  congr 1
  funext j
  fin_cases j <;> rfl


private theorem radial_product_hessian_trace (g : SmoothRiemannianMetric I M) (o :
  ManifoldOrientation I M 4)
    (p : M) (b : Module.Basis (Fin 4) ℝ (TangentSpace I p)) (X w : TangentSpace I p) :
    let a := fun i : Fin 6 => elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]
    let F := fun i (u v : TangentSpace I p) y =>
      IndexTheory.metricHodgeStarTwoFormEndomorphism g o y
        ((LeviCivita g).alternating 2 (radialTransportAlternatingSection g p (a i)) y
          (radialTransportSection g p w y))
        ![LeviCivita g (radialTransportSection g p u) y
            (radialTransportSection g p w y), radialTransportSection g p v y];
    -∑ i : Fin 6,
      ((CovariantDerivative.trivial I M ℝ).hessian (LeviCivita g)
          (F i (b (pairLeft i)) (b (pairRight i))) p X X -
        (CovariantDerivative.trivial I M ℝ).hessian (LeviCivita g)
          (F i (b (pairRight i)) (b (pairLeft i))) p X X) =
      (1 / 2 : ℝ) * LinearMap.trace ℝ (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)
        ((IndexTheory.metricHodgeStarTwoFormEndomorphism g o p).toLinearMap.comp
          ((riemannOp ((LeviCivita g).alternating 2) p X w).toLinearMap.comp
            (riemannOp ((LeviCivita g).alternating 2) p X w).toLinearMap)) := by
  dsimp only
  let S := (IndexTheory.metricHodgeStarTwoFormEndomorphism g o p).toLinearMap
  let A : Module.End ℝ (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) :=
    (riemannOp ((LeviCivita g).alternating 2) p X w).toLinearMap
  let R := riemannOp (LeviCivita g) p X w
  let a (i : Fin 6) := elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]
  let C (i : Fin 6) := S (A (a i))
  let F (i : Fin 6) (u v : TangentSpace I p) := fun y =>
    IndexTheory.metricHodgeStarTwoFormEndomorphism g o y
      ((LeviCivita g).alternating 2 (radialTransportAlternatingSection g p (a i)) y
        (radialTransportSection g p w y))
      ![LeviCivita g (radialTransportSection g p u) y
          (radialTransportSection g p w y), radialTransportSection g p v y]
  have hj (i : Fin 6) (u v : TangentSpace I p) :
      (CovariantDerivative.trivial I M ℝ).hessian (LeviCivita g) (F i u v) p X X =
        (1 / 2 : ℝ) * C i ![R u, v] := by
    have h := IndexTheory.metricHodgeStar_radialTwoFormConnectionProduct_hessian_center
      g o p (a i) u v w X X
    change (CovariantDerivative.trivial I M ℝ).hessian (LeviCivita g) (F i u v) p X X =
      (1 / 4 : ℝ) * (C i ![R u, v] + C i ![R u, v]) at h
    linarith
  have h := IndexTheory.metricHodgeStar_twoForm_curvature_slot_trace g o p b X w
  change -∑ i : Fin 6, ∑ j : Fin 2, C i
      (Function.update (fun j => b (![pairLeft i, pairRight i] j)) j
        (R (b (![pairLeft i, pairRight i] j)))) =
      LinearMap.trace ℝ _ (S.comp (A.comp A)) at h
  have hu (i : Fin 6) :
      (∑ j : Fin 2, C i
        (Function.update (fun j => b (![pairLeft i, pairRight i] j)) j
          (R (b (![pairLeft i, pairRight i] j))))) =
      C i ![R (b (pairLeft i)), b (pairRight i)] +
        C i ![b (pairLeft i), R (b (pairRight i))] := by
    rw [Fin.sum_univ_two]
    congr 1
    · congr 1
      funext j
      fin_cases j <;> simp
    · congr 1
      funext j
      fin_cases j <;> simp
  simp only [hu] at h
  change -(∑ i : Fin 6,
    ((CovariantDerivative.trivial I M ℝ).hessian (LeviCivita g)
        (F i (b (pairLeft i)) (b (pairRight i))) p X X -
      (CovariantDerivative.trivial I M ℝ).hessian (LeviCivita g)
        (F i (b (pairRight i)) (b (pairLeft i))) p X X)) =
    (1 / 2 : ℝ) * LinearMap.trace ℝ _ (S.comp (A.comp A))
  rw [← h, mul_neg, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [hj, hj, IndexTheory.twoForm_swap (C i) (b (pairLeft i)) (R (b (pairRight i)))]
  ring

private theorem radial_connection_product_smooth
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (p : M)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) (u v w : TangentSpace I p) :
    ContMDiffAt I 𝓘(ℝ, ℝ) 2
      (fun y => metricHodgeStarTwoFormEndomorphism g o y
        ((LeviCivita g).alternating 2 (radialTransportAlternatingSection g p a) y
          (radialTransportSection g p w y))
        ![LeviCivita g (radialTransportSection g p u) y
            (radialTransportSection g p w y), radialTransportSection g p v y]) p := by
  let D := (LeviCivita g).alternating 2
  let S := metricHodgeStarTwoFormEndomorphism g o
  have hs (z : TangentSpace I p) :
      ContMDiffAt I I.tangent ∞ (T% (radialTransportSection g p z)) p := by
    obtain ⟨U, hU, _, hh⟩ := radialTransportSection_contMDiffOn g p z
    exact hh.contMDiffAt hU
  have hα := radialTransportAlternatingSection_contMDiffAt g p a
  have hA := ((inferInstance : CovariantDerivative.ContMDiffCovariantDerivative D ∞).contMDiffAt
    (m := 2) (hα.of_le (show (3 : WithTop ℕ∞) ≤ ∞ by simp)) (by norm_num)).clm_bundle_apply
      ((hs w).of_le (by simp))
  have hβ := (S.contMDiff.contMDiffAt.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)).clm_bundle_apply hA
  have hQ := ((inferInstance : CovariantDerivative.ContMDiffCovariantDerivative (LeviCivita g)
    ∞).contMDiffAt
    (m := 2) ((hs u).of_le (show (3 : WithTop ℕ∞) ≤ ∞ by simp)) (by norm_num)).clm_bundle_apply
      ((hs w).of_le (by simp))
  exact twoForm_eval_contMDiff hβ hQ ((hs v).of_le (by simp))


/-- The second center jet of the actual inserted radial connection Laplacian
is one half of the induced curvature-square contraction. Both moving test
slots are differentiated in this identity. -/
theorem metricHodgeStar_radialTwoFormLaplacian_trace_hessian_center
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (p : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I p))
    (hON : ∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation p) (X : TangentSpace I p) :
    abstractHessian g (fun y =>
      ∑ i : Fin 6, metricHodgeStarTwoFormEndomorphism g o y
        (rawBundleConnLap g ((LeviCivita g).alternating 2)
          (radialTransportAlternatingSection g p
            (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i])) y)
        ![radialTransportSection g p (b (pairLeft i)) y,
          radialTransportSection g p (b (pairRight i)) y]) p X X =
      (1 / 2 : ℝ) * ∑ r : Fin 4,
        LinearMap.trace ℝ (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)
          ((metricHodgeStarTwoFormEndomorphism g o p).toLinearMap.comp
            ((riemannOp ((LeviCivita g).alternating 2) p X (b r)).toLinearMap.comp
              (riemannOp ((LeviCivita g).alternating 2) p X (b r)).toLinearMap)) := by
  classical
  let a (i : Fin 6) := elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]
  let F (r : Fin 4) (i : Fin 6) (u v : TangentSpace I p) := fun y =>
    metricHodgeStarTwoFormEndomorphism g o y
      ((LeviCivita g).alternating 2 (radialTransportAlternatingSection g p (a i)) y
        (radialTransportSection g p (b r) y))
      ![LeviCivita g (radialTransportSection g p u) y
          (radialTransportSection g p (b r) y), radialTransportSection g p v y]
  let f (r : Fin 4) (i : Fin 6) (y : M) :=
    F r i (b (pairLeft i)) (b (pairRight i)) y -
      F r i (b (pairRight i)) (b (pairLeft i)) y
  let B := fun y => -∑ r : Fin 4, ∑ i : Fin 6, f r i y
  let G := fun y => ∑ i : Fin 6, metricHodgeStarTwoFormEndomorphism g o y
    (rawBundleConnLap g ((LeviCivita g).alternating 2)
      (radialTransportAlternatingSection g p (a i)) y)
    ![radialTransportSection g p (b (pairLeft i)) y,
      radialTransportSection g p (b (pairRight i)) y]
  have hF (r i u v) : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (F r i u v) p :=
    radial_connection_product_smooth g o p (a i) u v (b r)
  have hf (r i) : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (f r i) p := (hF r i _ _).sub (hF r i _ _)
  have hsum (r) : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (fun y => ∑ i : Fin 6, f r i y) p :=
    ContMDiffAt.sum (fun i _ => hf r i)
  obtain ⟨U, hU, hpU, _, hG⟩ := radial_laplacian_trace_products g o p b hON hpos
  have hGB : G =ᶠ[𝓝 p] B := by
    filter_upwards [hU.mem_nhds hpU] with y hy
    change G y = -∑ r : Fin 4, ∑ i : Fin 6, f r i y
    rw [show G y = _ from hG y hy]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro i _
    let C := metricHodgeStarTwoFormEndomorphism g o y
      ((LeviCivita g).alternating 2 (radialTransportAlternatingSection g p (a i)) y
        (radialTransportSection g p (b r) y))
    let e (j : Fin 2) := radialTransportSection g p (b (![pairLeft i, pairRight i] j)) y
    let q (j : Fin 2) := LeviCivita g
      (radialTransportSection g p (b (![pairLeft i, pairRight i] j))) y
      (radialTransportSection g p (b r) y)
    change (∑ j : Fin 2, C (Function.update e j (q j))) =
      C ![q 0, e 1] - C ![q 1, e 0]
    have hu : Function.update e (0 : Fin 2) (q 0) = ![q 0, e 1] := by
      funext j
      fin_cases j <;> simp
    have hv : Function.update e (1 : Fin 2) (q 1) = ![e 0, q 1] := by
      funext j
      fin_cases j <;> simp
    rw [Fin.sum_univ_two, hu, hv, twoForm_swap C (e 0) (q 1)]
    ring
  have hjet : abstractHessian g G p X X =
      -∑ r : Fin 4, ∑ i : Fin 6,
        (abstractHessian g (F r i (b (pairLeft i)) (b (pairRight i))) p X X -
          abstractHessian g (F r i (b (pairRight i)) (b (pairLeft i))) p X X) := by
    rw [abstractHessian_congr_of_eventuallyEq g hGB]
    change abstractHessian g (fun y => -∑ r : Fin 4, ∑ i : Fin 6, f r i y) p X X = _
    rw [scalar_hessian_neg g (ContMDiffAt.sum (fun r _ => hsum r)),
      scalar_hessian_sum g hsum]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    rw [scalar_hessian_sum g (hf r)]
    apply Finset.sum_congr rfl
    intro i _
    exact scalar_hessian_sub g (hF r i _ _) (hF r i _ _) X X
  change abstractHessian g G p X X = _
  rw [hjet, ← Finset.sum_neg_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  have h := radial_product_hessian_trace g o p b X (b r)
  dsimp only at h
  convert h using 1
  congr 1

end IndexTheory
