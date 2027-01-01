module

public import GenericTypeI.Statements.Section13
public import DGExt.Geometry.Flow.RicciFlow.Linearized.AndersonChowFull
public import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Scalar.DriftComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Scalar.IntrinsicDerivation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Scalar.JointRegularity
public import DifferentialGeometry.Geometry.Operator.Laplacian.TensorInner
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.RicciDiag

/-!
# Proof of Section 13 `lem:ac-uniform-start` (Anderson–Chow Analytic Bridge)

This file formalizes the audit and complete proof of Lemma `lem:ac-uniform-start`
(`paper/generic-type-i.tex`, lines 13202–13245) in the GenericTypeI formalization:

1. **Historical regression checks (`SolvesLichnerowiczHeat` & `LemAcUniformStartStatement`)**:
   - `GenericTypeI/Statements/Section13.lean` now carries the repaired statement (`-metricRm04At`,
     `symm`, `normSq_continuousOn`, time domain `t ∈ Set.Ico 0 T`, and uniform `∃ C` before
     `M, T, S`). The counterexamples (`brendleLichnerowiczLaplacian_plusRm_metric_ne_zero`,
     `sign_flipped_andersonChow_counterexample`, `nonsymmetric_andersonChow_counterexample`) are
     retained as regression tests documenting why those hypotheses are essential.

2. **Analytic evolution bridge (`normSq_evolution_of_lichnerowicz` and
   `quotient_subsolution_of_lichnerowicz`)**:
   - Proves `(∂_t - Δ)(|h|²) = -2 |∇h|² + 4 Rm(h,h)` along 3D Ricci flow using
     `inner0S_time_deriv_sub_laplacianAt_eq_fixed_metric_orthonormal` (`TensorInner.lean`).
   - Combines with `(∂_t - Δ) R = 2 |Ric|²` (`scalarEvolution_of_isSolution`), the Anderson–Chow
     inequality (`andersonChow_shifted_reaction`), and the gradient square completion to prove
     that `q = |h|² / (R + ρ)²` is a parabolic subsolution with drift `(2 / d) ∇d` and reaction
     potential `12 C0 ρ`.

3. **Full pinching theorem (`lem_ac_uniform_start`)**:
   - Applies `heat_pot_comparison_with_drift` (`DriftComparison.lean`) on `[tstar, t]` to prove
     `GenericTypeI.LemAcUniformStartStatement` with zero `sorry` and standard axioms only.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter MeasureTheory Set Topology
open scoped Manifold ContDiff ENNReal Topology BigOperators Matrix

open DifferentialGeometry
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Linearized
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Parabolic

namespace GenericTypeI

section AuditCounterexamples

/-- Sign-flip counterexample for `SolvesLichnerowiczHeat`: passing `+metricRm04At` instead of
`-metricRm04At` flips `+4 Rm(h,h)` to `-4 Rm(h,h)`, making the Anderson–Chow quadratic
`|Ric|² |h|² - R (-Rm(h,h)) = -8 < 0` on `Ric = diag(3, 2, 0)`, `h = diag(-3, 3, 1)`. -/
theorem sign_flipped_andersonChow_counterexample :
    let Ric : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![3, 2, 0]
    let h : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![-3, 3, 1]
    IsSymm3 Ric ∧ IsSymm3 h ∧ 0 < matTrace Ric ∧
      entryInner Ric Ric * entryInner h h -
        matTrace Ric * (-curvatureQuadratic Ric h) < 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp
  · intro i j
    fin_cases i <;> fin_cases j <;> simp
  · simp [matTrace, Fin.sum_univ_three]
    norm_num
  · simp [entryInner, matTrace, curvatureQuadratic, Matrix.mul_apply, Fin.sum_univ_three]
    norm_num

/-- Nonsymmetric `h` counterexample: Anderson–Chow Lemma 5 (`andersonChow_algebraic_ineq`) fails
when `h` is antisymmetric (`Ric = I`, `h = !![0, 1, 0; -1, 0, 0; 0, 0, 0]`, giving
`|Ric|² |h|² - R Q = -15 < 0`). -/
theorem nonsymmetric_andersonChow_counterexample :
    let Ric : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, 1]
    let h : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; -1, 0, 0; 0, 0, 0]
    IsSymm3 Ric ∧ ¬ IsSymm3 h ∧ 0 < matTrace Ric ∧
      entryInner Ric Ric * entryInner h h -
        matTrace Ric * curvatureQuadratic Ric h < 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp
  · intro hsymm
    have h01 := hsymm 0 1
    norm_num at h01
  · simp [matTrace, Fin.sum_univ_three]
    norm_num
  · simp [entryInner, matTrace, curvatureQuadratic, Matrix.mul_apply, Fin.sum_univ_three]
    norm_num

/-- Passing `+Rm` instead of `-Rm` (the paper convention `g^{kl} R_{ikjl} = Ric_{ij}`) to
`brendleLichnerowiczLaplacian` violates `Δ_L g = 0` on an Einstein metric `Ric = I` (since
`brendleLichnerowiczLaplacian (+Rm) δ I δ δ 0 0 0 = -4 ≠ 0`). -/
theorem brendleLichnerowiczLaplacian_plusRm_metric_ne_zero :
    let Ric : Fin 3 → Fin 3 → ℝ := fun i j => if i = j then 1 else 0
    let RmDG : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ :=
      fun i j k l => -rm3 (Matrix.diagonal ![1, 1, 1]) i j k l
    brendleLichnerowiczLaplacian RmDG Ric Ric Ric Ric (fun _ _ => 0) 0 0 ≠ 0 := by
  simp [brendleLichnerowiczLaplacian, rm3, Linearized.delta3, matTrace, Fin.sum_univ_three]
  norm_num

end AuditCounterexamples

section FixedStatement

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace M3 M] [IsManifold I3 ∞ M]
variable [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] [T2Space M] [T3Space M]
variable {T : ℝ} {hT : 0 < T}

/-- Alias for the repaired `Section13.SolvesLichnerowiczHeat` (`paper/generic-type-i.tex`,
line 13205). -/
abbrev SolvesLichnerowiczHeatFixed
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)) :=
  SolvesLichnerowiczHeat (S := S)

/-- Alias for `Section13.pinchingRatio` (`paper/generic-type-i.tex`, line 13208). -/
abbrev pinchingRatioFixed
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (W : SolvesLichnerowiczHeatFixed (S := S)) (ρ t : ℝ) : ℝ≥0∞ :=
  pinchingRatio (S := S) W ρ t

/-- Alias for the repaired `Section13.LemAcUniformStartStatement` (`paper/generic-type-i.tex`,
lines 13202–13213). -/
abbrev LemAcUniformStartStatementFixed : Prop :=
  LemAcUniformStartStatement.{u}

end FixedStatement

section AnalyticHelpers

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace M3 M] [IsManifold I3 ∞ M]

private lemma tensor02CovDeriv_two_eq_metricNabla0S [T2Space M]
    (g : SmoothRiemannianMetric I3 M)
    (A : Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := M3) (H := M3)
      (I := I3) (M := M) (n := (∞ : WithTop ℕ∞)) 2) (x : M) :
    DifferentialGeometry.CheegerGromovCompactness.tensor02CovDeriv (I := I3) (M := M) A g 2 x =
      metricNabla0S (I := I3) g (metricNabla0S (I := I3) g A) x := by
  have : IsManifold I3 1 M := IsManifold.of_le (I := I3) (M := M) (n := ∞) (by decide)
  have h1 : DifferentialGeometry.CheegerGromovCompactness.tensor02CovDeriv (I := I3) A g 1 =
      metricNabla0S (I := I3) g A := by
    refine DFunLike.ext _ _ fun y => ?_
    change DifferentialGeometry.CheegerGromovCompactness.metricCovDerivStep (I := I3) g 0 A y = _
    rw [DifferentialGeometry.CheegerGromovCompactness.metricCovDerivStep_apply,
      metricNabla0S_apply]
    rfl
  change DifferentialGeometry.CheegerGromovCompactness.metricCovDerivStep (I := I3) g 1
      (DifferentialGeometry.CheegerGromovCompactness.tensor02CovDeriv (I := I3) A g 1) x = _
  rw [h1, DifferentialGeometry.CheegerGromovCompactness.metricCovDerivStep_apply,
    metricNabla0S_apply]
  rfl

private noncomputable def tensor02FromBasisComponents
    {x : M} (basis : Module.Basis (Fin 3) ℝ (TangentSpace I3 x))
    (C : Fin 3 → Fin 3 → ℝ) : Tensor02At (I := I3) (M := M) x :=
  let coordCLM : Fin 3 → (TangentSpace I3 x →L[ℝ] ℝ) := fun i =>
    (basis.coord i).toContinuousLinearMap
  { toFun := fun v =>
      ∑ i : Fin 3, ∑ j : Fin 3, coordCLM i (v 0) * coordCLM j (v 1) * C i j
    map_update_add' := by
      intro dec v k a b
      fin_cases k <;>
        simp [map_add, add_mul, mul_add, Finset.sum_add_distrib]
    map_update_smul' := by
      intro dec v k c a
      have h10 : (1 : Fin 2) ≠ 0 := fun h => Nat.one_ne_zero (congrArg Fin.val h)
      have h01 : (0 : Fin 2) ≠ 1 := fun h => Nat.zero_ne_one (congrArg Fin.val h)
      fin_cases k <;>
      · simp only [Function.update_apply, Fin.zero_eta, Fin.mk_one, ↓reduceIte,
          h10, h01, map_smul, smul_eq_mul]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    cont := by
      refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
      exact (((coordCLM i).continuous.comp (continuous_apply 0)).mul
        ((coordCLM j).continuous.comp (continuous_apply 1))).mul continuous_const }

private lemma tensor02FromBasisComponents_vec2
    {x : M} (basis : Module.Basis (Fin 3) ℝ (TangentSpace I3 x))
    (C : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) :
    tensor02FromBasisComponents (M := M) basis C (vec2 (basis i) (basis j)) = C i j := by
  classical
  have h0 : ∀ a : Fin 3, (basis.coord a) (vec2 (basis i) (basis j) 0) =
      if a = i then 1 else 0 := by
    intro a
    change basis.repr (basis i) a = _
    rw [basis.repr_self, Finsupp.single_apply]
    simp [eq_comm]
  have h1 : ∀ b : Fin 3, (basis.coord b) (vec2 (basis i) (basis j) 1) =
      if b = j then 1 else 0 := by
    intro b
    change basis.repr (basis j) b = _
    rw [basis.repr_self, Finsupp.single_apply]
    simp [eq_comm]
  change ∑ a : Fin 3, ∑ b : Fin 3,
      (basis.coord a) (vec2 (basis i) (basis j) 0) *
        (basis.coord b) (vec2 (basis i) (basis j) 1) * C a b = C i j
  simp_rw [h0, h1]
  simp

private lemma tensor02_expand_in_basis
    {x : M} (basis : Module.Basis (Fin 3) ℝ (TangentSpace I3 x))
    (A : Tensor02At (I := I3) (M := M) x) (v : Fin 2 → TangentSpace I3 x) :
    A v = ∑ i : Fin 3, ∑ j : Fin 3,
      (basis.repr (v 0) i) * (basis.repr (v 1) j) * A (vec2 (basis i) (basis j)) := by
  have hv0 : v 0 = ∑ i : Fin 3, basis.repr (v 0) i • basis i := (basis.sum_repr (v 0)).symm
  have hv1 : v 1 = ∑ j : Fin 3, basis.repr (v 1) j • basis j := (basis.sum_repr (v 1)).symm
  have hv : v = Function.update (vec2 0 (v 1)) 0 (v 0) := by
    funext k; fin_cases k <;> simp [vec2]
  have step1 : A v = ∑ i : Fin 3, basis.repr (v 0) i * A (vec2 (basis i) (v 1)) := by
    conv_lhs => rw [hv, hv0]
    rw [show A (Function.update (vec2 0 (v 1)) 0 (∑ i, basis.repr (v 0) i • basis i)) =
        A.toMultilinearMap (Function.update (vec2 0 (v 1)) 0
          (∑ i, basis.repr (v 0) i • basis i)) from rfl]
    rw [MultilinearMap.map_update_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hvec : Function.update (vec2 0 (v 1)) 0 (basis i) = vec2 (basis i) (v 1) := by
      funext k; fin_cases k <;> simp [vec2]
    rw [MultilinearMap.map_update_smul, smul_eq_mul, hvec]
    rfl
  rw [step1]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hv1' : vec2 (basis i) (v 1) = Function.update (vec2 (basis i) 0) 1 (v 1) := by
    funext k; fin_cases k <;> simp [vec2]
  have step2 : A (vec2 (basis i) (v 1)) =
      ∑ j : Fin 3, basis.repr (v 1) j * A (vec2 (basis i) (basis j)) := by
    conv_lhs => rw [hv1', hv1]
    rw [show A (Function.update (vec2 (basis i) 0) 1 (∑ j, basis.repr (v 1) j • basis j)) =
        A.toMultilinearMap (Function.update (vec2 (basis i) 0) 1
          (∑ j, basis.repr (v 1) j • basis j)) from rfl]
    rw [MultilinearMap.map_update_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hvec : Function.update (vec2 (basis i) 0) 1 (basis j) = vec2 (basis i) (basis j) := by
      funext k; fin_cases k <;> simp [vec2]
    rw [MultilinearMap.map_update_smul, smul_eq_mul, hvec]
    rfl
  rw [step2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma basis_inner_repr
    (g : SmoothRiemannianMetric I3 M) (x : M)
    (basis : Module.Basis (Fin 3) ℝ (TangentSpace I3 x))
    (horth : OrthonormalBasisAt (I := I3) g x basis)
    (v : TangentSpace I3 x) (j : Fin 3) :
    g.inner x v (basis j) = basis.repr v j := by
  have hv : v = ∑ i : Fin 3, basis.repr v i • basis i := (basis.sum_repr v).symm
  conv_lhs => rw [hv]
  rw [map_sum]
  simp only [sum_apply, map_smul, smul_apply, smul_eq_mul]
  have h1 : ∀ i : Fin 3, basis.repr v i * g.inner x (basis i) (basis j) =
      if i = j then basis.repr v i else 0 := by
    intro i
    have hij := horth i j
    change g.inner x (basis i) (basis j) =
      DifferentialGeometry.Geometry.Curvature.delta3 i j at hij
    rw [hij]
    by_cases h : i = j <;> simp [DifferentialGeometry.Geometry.Curvature.delta3, h]
  simp_rw [h1]
  simp

private lemma inner_eq_sum_orthonormalBasis
    (g : SmoothRiemannianMetric I3 M) (x : M)
    (basis : Module.Basis (Fin 3) ℝ (TangentSpace I3 x))
    (horth : OrthonormalBasisAt (I := I3) g x basis)
    (v w : TangentSpace I3 x) :
    g.inner x v w = ∑ i : Fin 3, g.inner x v (basis i) * g.inner x w (basis i) := by
  have hw : w = ∑ i : Fin 3, g.inner x w (basis i) • basis i := by
    conv_lhs => rw [(basis.sum_repr w).symm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [basis_inner_repr (M := M) g x basis horth w i]
  conv_lhs => rw [hw]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

private lemma normSq0S_two_orthonormal
    (g : SmoothRiemannianMetric I3 M) (x : M)
    (basis : Module.Basis (Fin 3) ℝ (TangentSpace I3 x))
    (horth : OrthonormalBasisAt (I := I3) g x basis)
    (A : Tensor02At (I := I3) (M := M) x) :
    normSq0S (I := I3) (M := M) g x 2 A =
      entryInner (fun i j => A (vec2 (basis i) (basis j)))
        (fun i j => A (vec2 (basis i) (basis j))) := by
  have hinv := orthonormal_invBasis3 (I := I3) g basis horth
  rw [normSq0S_two_eq_coord (I := I3) g x basis
    DifferentialGeometry.Geometry.Curvature.delta3 hinv A]
  have hvec : ∀ i j : Fin 3,
      (fun a : Fin 2 => if a = 0 then basis i else basis j) = vec2 (basis i) (basis j) := by
    intro i j; funext a; fin_cases a <;> rfl
  unfold entryInner DifferentialGeometry.Geometry.Curvature.delta3
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp [hvec]
    · intro l _ hlj
      simp [Ne.symm hlj]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · intro k _ hki
    simp [Ne.symm hki]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma inner0S_two_orthonormal
    (g : SmoothRiemannianMetric I3 M) (x : M)
    (basis : Module.Basis (Fin 3) ℝ (TangentSpace I3 x))
    (horth : OrthonormalBasisAt (I := I3) g x basis)
    (A B : Tensor02At (I := I3) (M := M) x) :
    inner0S (I := I3) (M := M) g x 2 A B =
      entryInner (fun i j => A (vec2 (basis i) (basis j)))
        (fun i j => B (vec2 (basis i) (basis j))) := by
  have hinv := orthonormal_invBasis3 (I := I3) g basis horth
  rw [inner0S_two_eq_coord (I := I3) g x basis
    DifferentialGeometry.Geometry.Curvature.delta3 hinv A B]
  have hvec : ∀ i j : Fin 3,
      (fun a : Fin 2 => if a = 0 then basis i else basis j) = vec2 (basis i) (basis j) := by
    intro i j; funext a; fin_cases a <;> rfl
  unfold entryInner DifferentialGeometry.Geometry.Curvature.delta3
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp [hvec]
    · intro l _ hlj
      simp [Ne.symm hlj]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · intro k _ hki
    simp [Ne.symm hki]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma ricciNormSq_eq_four_ricci_sub_scalar_sq [T2Space M]
    (g : SmoothRiemannianMetric I3 M) (x : M) :
    normSq0S (I := I3) (M := M) g x 4 (metricRm04At (I := I3) (M := M) g x) =
      4 * normSq0S (I := I3) (M := M) g x 2 (metricRicciAt (I := I3) (M := M) g x) -
        metricScalarAt (I := I3) (M := M) g x ^ 2 := by
  have hdim : Module.finrank ℝ (TangentSpace I3 x) = 3 := by
    change Module.finrank ℝ M3 = 3
    simp
  have hsymm : RicciSymAt (I := I3) (metricRicciAt (I := I3) (M := M) g x) := by
    intro X Y
    rw [metricRicciAt_apply_eq_ricciTensor, metricRicciAt_apply_eq_ricciTensor]
    exact ricciTensor_symm (I := I3) g x X Y
  obtain ⟨basis, l1, l2, l3, horth, hdiag⟩ :=
    ricciEigen3 (I := I3) g (metricRicciAt (I := I3) (M := M) g x) hdim hsymm
  have hscal : metricScalarAt (I := I3) (M := M) g x = ricciEigenScalar3 l1 l2 l3 := by
    rw [metricScalarAt_def]
    exact scalar_eq_of_scalarRealizesRicciTraceAt_of_ricciDiagAt
      (scalarRealizesRicciTraceAt_delta3 (I := I3) g (metricRicciAt (I := I3) (M := M) g x) horth)
      hdiag
  have hdiag' : RicciDiagAt (I := I3) (metricRicciAt (I := I3) (M := M) g x)
      (metricScalarAt (I := I3) (M := M) g x) l1 l2 l3 basis :=
    ⟨hscal, hdiag.2⟩
  have hricSq := normSq0S_metricRicciAt_eq_ricciEigenNormSq3_of_ricciDiag
    (I := I3) g x basis horth l1 l2 l3 hdiag'
  have htrace := metricRiemannFromRicci3DTraceDataAt (I := I3) (M := M) g x basis horth
  have hnegdiag : RicciDiagAt (I := I3) (-(metricRicciAt (I := I3) (M := M) g x))
      (-(metricScalarAt (I := I3) (M := M) g x)) (-l1) (-l2) (-l3) basis := by
    refine ⟨?_, ?_⟩
    · rw [hscal]
      unfold ricciEigenScalar3
      ring
    · intro i j
      change -(ricciCompAt (I := I3) basis (metricRicciAt (I := I3) (M := M) g x) i j) =
        ricciDiag3 (-l1) (-l2) (-l3) i j
      rw [hdiag.2 i j]
      fin_cases i <;> fin_cases j <;> simp [ricciDiag3]
  have hrmSq : normSq0S (I := I3) (M := M) g x 4 (metricRm04At (I := I3) (M := M) g x) =
      rmSecNormSq3 (sec12Ric3 (-l1) (-l2) (-l3))
        (sec13Ric3 (-l1) (-l2) (-l3)) (sec23Ric3 (-l1) (-l2) (-l3)) := by
    rw [normSq0S_four_eq_standardRmNormSq3 (I := I3) horth]
    exact standardRmNormSq3_at (I := I3) htrace hnegdiag
  rw [hrmSq, hricSq, hscal]
  unfold rmSecNormSq3 sec12Ric3 sec13Ric3 sec23Ric3 ricciEigenNormSq3 ricciEigenScalar3
  ring

private lemma andersonChow_pointwise_manifold_smooth [T2Space M]
    (g : SmoothRiemannianMetric I3 M) (x : M)
    (basis : Module.Basis (Fin 3) ℝ (TangentSpace I3 x))
    (horth : OrthonormalBasisAt (I := I3) g x basis)
    (h : Tensor02At (I := I3) (M := M) x)
    (hh : ∀ i j : Fin 3, h (vec2 (basis i) (basis j)) = h (vec2 (basis j) (basis i))) :
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
        metricRm04At (I := I3) (M := M) g x
          (vec4 (basis i) (basis a) (basis j) (basis b)) *
          h (vec2 (basis i) (basis j)) * h (vec2 (basis a) (basis b))) =
      -curvatureQuadratic
        (fun i j => metricRicciAt (I := I3) (M := M) g x (vec2 (basis i) (basis j)))
        (fun i j => h (vec2 (basis i) (basis j))) := by
  have hdata := metricRiemannFromRicci3DTraceDataAt (I := I3) (M := M) g x basis horth
  let RicM : Matrix (Fin 3) (Fin 3) ℝ :=
    fun i j => metricRicciAt (I := I3) (M := M) g x (vec2 (basis i) (basis j))
  let hM : Matrix (Fin 3) (Fin 3) ℝ := fun i j => h (vec2 (basis i) (basis j))
  have hRicSymm : IsSymm3 RicM := by
    intro i j
    dsimp [RicM]
    rw [metricRicciAt_apply_eq_ricciTensor, metricRicciAt_apply_eq_ricciTensor]
    exact ricciTensor_symm (I := I3) g x (basis i) (basis j)
  have hscal : metricScalarAt (I := I3) (M := M) g x = matTrace RicM := by
    have htr := scalarRealizesRicciTraceAt_delta3 (I := I3) g
      (metricRicciAt (I := I3) (M := M) g x) horth
    rw [metricScalarAt_def, htr]
    unfold matTrace DifferentialGeometry.Geometry.Curvature.delta3 RicM
    simp [Fin.sum_univ_three]
  have hcomp : ∀ i j a b : Fin 3,
      metricRm04At (I := I3) (M := M) g x
        (vec4 (basis i) (basis a) (basis j) (basis b)) =
      -rm3 RicM i a j b := by
    intro i j a b
    rw [← rm04CompAt_apply (I := I3) basis (metricRm04At (I := I3) (M := M) g x) i a j b]
    rw [rm04Comp_displayedRiemannFromRicci3D_at (I := I3) hdata i a b j]
    have hric_neg : ∀ p q : Fin 3,
        ricciCompAt (I := I3) basis (-(metricRicciAt (I := I3) (M := M) g x)) p q =
          -RicM p q := by
      intro p q
      rw [ricciCompAt_apply]
      rfl
    rw [hric_neg i j, hric_neg a b, hric_neg i b, hric_neg a j]
    change _ = -rm3 RicM i a j b
    unfold rm3 Linearized.delta3
    rw [hscal]
    simp only [DifferentialGeometry.Geometry.Curvature.delta3]
    ring
  have hquad := rmQuadratic_eq_curvatureQuadratic RicM hM hRicSymm hh
  have hsum :
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
        (-rm3 RicM i a j b) * hM i j * hM a b) = -rmQuadratic RicM hM := by
    unfold rmQuadratic curvatureAction
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← neg_mul, ← Finset.sum_neg_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  simp_rw [hcomp]
  change (∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
    (-rm3 RicM i a j b) * hM i j * hM a b) = -curvatureQuadratic RicM hM
  rw [hsum, hquad]

private lemma quotient_drift_identity
    (d u P0q P0u P0d P0d2 graddd graddq gradud gradh2 Q ric2 : ℝ)
    (hd : d ≠ 0)
    (hP0d : P0d = 2 * ric2)
    (hP0d2 : P0d2 = 2 * d * P0d - 2 * graddd)
    (hmul : d ^ 2 * P0q = P0u - (u / d ^ 2) * P0d2 + 4 * d * graddq)
    (hP0u : P0u = -2 * gradh2 + 4 * Q)
    (hgradud : gradud = 2 * d * (u / d ^ 2) * graddd + d ^ 2 * graddq) :
    d ^ 2 * (P0q - 2 / d * graddq) =
      -2 / d ^ 2 * (d ^ 2 * gradh2 - d * gradud + u * graddd) +
        d ^ 2 * (4 * Q / d ^ 2 - 4 * ric2 * u / d ^ 3) := by
  have h1 : P0q = (P0u - (u / d ^ 2) * P0d2 + 4 * d * graddq) / d ^ 2 :=
    (eq_div_iff (pow_ne_zero 2 hd)).mpr (by rw [mul_comm, hmul])
  rw [h1, hP0u, hP0d2, hP0d, hgradud]
  field_simp [hd]
  ring

end AnalyticHelpers

section AnalyticBridge

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace M3 M] [IsManifold I3 ∞ M]
variable [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] [T2Space M] [T3Space M]
variable {T : ℝ} {hT : 0 < T}

omit [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] [T3Space M] in
/-- **Analytic evolution of `|h|²` along 3D Ricci flow** (`paper/generic-type-i.tex`, lines
13215–13218): for any smooth symmetric solution `h` of `∂_t h = Δ_L h` along a Ricci flow `S`,
`(∂_t - Δ) |h|² = -2 |∇h|² + 4 Rm(h, h)` at every interior time `t ∈ (0, T)` and point `x : M`. -/
theorem normSq_evolution_of_lichnerowicz
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (hS : IsSolutionOn (I := I3) S)
    (W : SolvesLichnerowiczHeatFixed (S := S))
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) (x : M)
    (basis : Module.Basis (Fin 3) ℝ (TangentSpace I3 x))
    (horth : OrthonormalBasisAt (I := I3) (S.base.metric t) x basis) :
    let g := S.base.metric t
    let nablaH := metricNabla0S (I := I3) g (W.hField t)
    let RicMat : Matrix (Fin 3) (Fin 3) ℝ :=
      fun i j => metricRicciAt (I := I3) (M := M) g x (vec2 (basis i) (basis j))
    let hMat : Matrix (Fin 3) (Fin 3) ℝ :=
      fun i j => W.h t x (vec2 (basis i) (basis j))
    let gradh2 : ℝ := ∑ e : Fin 3, normSq0S (I := I3) (M := M) g x 2
      (tensor0SCurry (I := I3) (𝕜 := ℝ) (M := M) 2 x (nablaH x) (basis e))
    ∃ ut : ℝ,
      HasDerivAt (fun r : ℝ => normSq0S (I := I3) (M := M) (S.base.metric r) x 2 (W.h r x)) ut t ∧
      ut - laplacianAt (I := I3) (flowG S) t
          (fun y : M => normSq0S (I := I3) (M := M) g y 2 (W.h t y)) x =
        -2 * gradh2 + 4 * curvatureQuadratic RicMat hMat := by
  classical
  have : IsManifold I3 1 M := IsManifold.of_le (I := I3) (M := M) (n := ∞) (by decide)
  have ht_ico : t ∈ Set.Ico 0 T := ⟨ht.1.le, ht.2⟩
  let g := S.base.metric t
  let Q : Tensor02At (I := I3) (M := M) x := S.ricciAt t x
  let nablaH := metricNabla0S (I := I3) g (W.hField t)
  let nabla2H := metricNabla0S (I := I3) g nablaH
  let RicMat : Matrix (Fin 3) (Fin 3) ℝ :=
    fun i j => metricRicciAt (I := I3) (M := M) g x (vec2 (basis i) (basis j))
  let hMat : Matrix (Fin 3) (Fin 3) ℝ :=
    fun i j => W.h t x (vec2 (basis i) (basis j))
  let RmDG : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ :=
    fun a b c d =>
      metricRm04At (I := I3) (M := M) g x (vec4 (basis a) (basis b) (basis c) (basis d))
  let roughMat : Fin 3 → Fin 3 → ℝ := fun a b =>
    ∑ k : Fin 3, DifferentialGeometry.CheegerGromovCompactness.tensor02CovDeriv
      (I := I3) (M := M) (W.hField t) g 2 x (vec4 (basis k) (basis k) (basis a) (basis b))
  let RHS : Fin 3 → Fin 3 → ℝ := fun i j =>
    brendleLichnerowiczLaplacian (fun a b c d => -RmDG a b c d)
      (fun a b => if a = b then 1 else 0) RicMat hMat hMat roughMat i j
  let hdot : Tensor02At (I := I3) (M := M) x := tensor02FromBasisComponents (M := M) basis RHS
  have hL_symm : ∀ X Y : TangentSpace I3 x, Q (vec2 X Y) = Q (vec2 Y X) := by
    intro X Y
    change metricRicciAt (I := I3) (M := M) g x (vec2 X Y) =
      metricRicciAt (I := I3) (M := M) g x (vec2 Y X)
    rw [metricRicciAt_apply_eq_ricciTensor, metricRicciAt_apply_eq_ricciTensor]
    exact ricciTensor_symm (I := I3) g x X Y
  let L : TangentSpace I3 x →L[ℝ] TangentSpace I3 x :=
    (ricciEndAt (I := I3) g Q).toContinuousLinearMap
  have hQ_alt : ∀ X Y : TangentSpace I3 x,
      Q (fun a : Fin 2 => if a = 0 then X else Y) =
        Q (fun a : Fin 2 => if a = 0 then Y else X) := hL_symm
  have hL : ∀ X Y : TangentSpace I3 x,
      ((flowG S).metric t).inner x (L X) Y = Q (fun a : Fin 2 => if a = 0 then X else Y) := by
    intro X Y
    change g.inner x (ricciEndAt (I := I3) g Q X) Y = Q (vec2 X Y)
    exact ricciEnd_inner (I := I3) g Q X Y
  have hg_deriv : ∀ X Y : TangentSpace I3 x,
      HasDerivAt (fun r : ℝ => ((flowG S).metric r).inner x X Y)
        ((-2 : ℝ) * Q (vec2 X Y)) t := by
    intro X Y
    exact metricDerivAt (I := I3) S hS ⟨t, ht⟩ x X Y
  have hEvField : ∀ᶠ r in 𝓝 t, ∀ y : M, W.hField r y = W.h r y := by
    filter_upwards [(isOpen_Ioo.mem_nhds ht)] with r hr
    intro y
    exact W.hField_eq r ⟨hr.1.le, hr.2⟩ y
  have horth_eq : ∀ i j : Fin 3,
      (S.base.metric t).inner x (basis i) (basis j) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    simpa [DifferentialGeometry.Geometry.Curvature.delta3] using horth i j
  have hAt : ∀ v : Fin 2 → TangentSpace I3 x,
      HasDerivAt (fun r : ℝ => W.hField r x v) (hdot v) t := by
    intro v
    have heq_r : (fun r : ℝ => W.hField r x v) =ᶠ[𝓝 t]
        fun r : ℝ => ∑ i : Fin 3, ∑ j : Fin 3,
          (basis.repr (v 0) i) * (basis.repr (v 1) j) * W.h r x (vec2 (basis i) (basis j)) := by
      filter_upwards [hEvField] with r hr
      rw [hr x]
      exact tensor02_expand_in_basis (M := M) basis (W.h r x) v
    have hderiv_sum : HasDerivAt
        (fun r : ℝ => ∑ i : Fin 3, ∑ j : Fin 3,
          (basis.repr (v 0) i) * (basis.repr (v 1) j) * W.h r x (vec2 (basis i) (basis j)))
        (hdot v) t := by
      change HasDerivAt _ (∑ i : Fin 3, ∑ j : Fin 3,
        (basis.repr (v 0) i) * (basis.repr (v 1) j) * RHS i j) t
      refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
      have hij := W.equation t ht_ico x basis (fun a => by simpa using horth_eq a a)
        (fun a b hab => by simpa [hab] using horth_eq a b) i j
      exact hij.const_mul ((basis.repr (v 0) i) * (basis.repr (v 1) j))
    exact hderiv_sum.congr_of_eventuallyEq heq_r
  have h1 : TotalNabla0SRealizes (𝕜 := ℝ) (E := M3) (H := M3) (I := I3) (M := M)
      2 ((flowG S).connection t) (W.hField t) nablaH :=
    totalNabla0S_realizes 2 (metricCov (I := I3) g) (W.hField t) _
  have h2 : TotalNabla0SRealizes (𝕜 := ℝ) (E := M3) (H := M3) (I := I3) (M := M)
      3 ((flowG S).connection t) nablaH nabla2H :=
    totalNabla0S_realizes 3 (metricCov (I := I3) g) nablaH _
  have hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally
      ((flowG S).connection t) (∞ : WithTop ℕ∞) :=
    metricCov_smooth (I := I3) g
  obtain ⟨htime, hevol⟩ :=
    inner0S_time_deriv_sub_laplacianAt_eq_fixed_metric_orthonormal
      (I := I3) (M := M) (G := flowG S) (t := t) (x := x) Q L
      W.hField nablaH nabla2H W.hField nablaH nabla2H hdot hdot
      hQ_alt hL hg_deriv hAt hAt h1 h2 h1 h2 hcov basis horth_eq
  have hflow_m : ∀ r : ℝ, (flowG S).metric r = S.base.metric r :=
    fun r => by simp [flowG]
  refine ⟨metricVariationPairing0S ((flowG S).metric t) x 2 Q (W.hField t x) (W.hField t x) +
      inner0S ((flowG S).metric t) x 2 hdot (W.hField t x) +
      inner0S ((flowG S).metric t) x 2 (W.hField t x) hdot, ?_, ?_⟩
  · refine htime.congr_of_eventuallyEq ?_
    filter_upwards [hEvField] with r hr
    rw [hr x, normSq0S_eq_inner, hflow_m r]
  · let roughA := metricTrace0S2TensorInBasis (I := I3) basis
      (identityInvMetric (Idx := Fin 3)) (nabla2H x)
    let fixedHeat := hdot - roughA + covariantEndomorphismAction0S (I := I3) (W.hField t x) L
    have hlap_eq :
        laplacianAt (I := I3) (flowG S) t
            (fun y : M =>
              inner0S (I := I3) ((flowG S).metric t) y 2 (W.hField t y) (W.hField t y)) x =
          laplacianAt (I := I3) (flowG S) t
            (fun y : M => normSq0S (I := I3) g y 2 (W.h t y)) x := by
      congr 1
      funext y
      rw [hflow_m t, W.hField_eq t ht_ico y, normSq0S_eq_inner]
    have hrough_eq : ∀ i j : Fin 3,
        roughA (vec2 (basis i) (basis j)) = roughMat i j := by
      intro i j
      rw [metricTrace0S2TensorInBasis_apply]
      unfold metricTrace0S2InBasis identityInvMetric diagonalInvMetric roughMat
      simp only [ite_mul, one_mul, zero_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte]
        rw [tensor02CovDeriv_two_eq_metricNabla0S (M := M) g (W.hField t) x]
        congr 1
        funext a
        fin_cases a <;> rfl
      · intro l _ hlk
        simp [Ne.symm hlk]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    have hendo_eq : ∀ i j : Fin 3,
        covariantEndomorphismAction0S (I := I3) (W.hField t x) L (vec2 (basis i) (basis j)) =
          (∑ l : Fin 3, RicMat i l * hMat j l) + (∑ l : Fin 3, RicMat j l * hMat i l) := by
      intro i j
      rw [covariantEndomorphismAction0S_apply, Fin.sum_univ_two]
      have hupd0 : Function.update (vec2 (basis i) (basis j)) 0 (L (vec2 (basis i) (basis j) 0)) =
          vec2 (L (basis i)) (basis j) := by
        funext q; fin_cases q <;> simp [vec2]
      have hupd1 : Function.update (vec2 (basis i) (basis j)) 1 (L (vec2 (basis i) (basis j) 1)) =
          vec2 (basis i) (L (basis j)) := by
        funext q; fin_cases q <;> simp [vec2]
      rw [hupd0, hupd1, W.hField_eq t ht_ico x]
      have hflow_g : g = (flowG S).metric t := (hflow_m t).symm
      have hLi : L (basis i) = ∑ l : Fin 3, RicMat i l • basis l := by
        conv_lhs => rw [(basis.sum_repr (L (basis i))).symm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← basis_inner_repr (M := M) g x basis horth (L (basis i)) l, hflow_g, hL]
        rfl
      have hLj : L (basis j) = ∑ l : Fin 3, RicMat j l • basis l := by
        conv_lhs => rw [(basis.sum_repr (L (basis j))).symm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← basis_inner_repr (M := M) g x basis horth (L (basis j)) l, hflow_g, hL]
        rfl
      have hterm0 :
          W.h t x (vec2 (L (basis i)) (basis j)) = ∑ l : Fin 3, RicMat i l * hMat l j := by
        have hvec : vec2 (L (basis i)) (basis j) =
            Function.update (vec2 0 (basis j)) 0 (L (basis i)) := by
          funext q; fin_cases q <;> simp [vec2]
        rw [hvec, hLi]
        change (W.h t x).toMultilinearMap
            (Function.update (vec2 0 (basis j)) 0 (∑ l, RicMat i l • basis l)) = _
        rw [MultilinearMap.map_update_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [MultilinearMap.map_update_smul, smul_eq_mul]
        congr 1
        have hvec' : Function.update (vec2 0 (basis j)) 0 (basis l) =
            vec2 (basis l) (basis j) := by
          funext q; fin_cases q <;> simp [vec2]
        rw [hvec']
        rfl
      have hterm1 :
          W.h t x (vec2 (basis i) (L (basis j))) = ∑ l : Fin 3, RicMat j l * hMat i l := by
        have hvec : vec2 (basis i) (L (basis j)) =
            Function.update (vec2 (basis i) 0) 1 (L (basis j)) := by
          funext q; fin_cases q <;> simp [vec2]
        rw [hvec, hLj]
        change (W.h t x).toMultilinearMap
            (Function.update (vec2 (basis i) 0) 1 (∑ l, RicMat j l • basis l)) = _
        rw [MultilinearMap.map_update_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [MultilinearMap.map_update_smul, smul_eq_mul]
        congr 1
        have hvec' : Function.update (vec2 (basis i) 0) 1 (basis l) =
            vec2 (basis i) (basis l) := by
          funext q; fin_cases q <;> simp [vec2]
        rw [hvec']
        rfl
      rw [hterm0, hterm1]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      dsimp [hMat]
      rw [W.symm t ht_ico x (basis j) (basis l)]
    have hfixed_eq : ∀ i j : Fin 3,
        fixedHeat (vec2 (basis i) (basis j)) =
          -2 * (∑ a : Fin 3, ∑ b : Fin 3, RmDG i a j b * hMat a b) := by
      intro i j
      change hdot (vec2 (basis i) (basis j)) - roughA (vec2 (basis i) (basis j)) +
          covariantEndomorphismAction0S (I := I3) (W.hField t x) L (vec2 (basis i) (basis j)) = _
      rw [tensor02FromBasisComponents_vec2, hrough_eq i j, hendo_eq i j]
      simp only [RHS, brendleLichnerowiczLaplacian]
      have hcoll1 :
          (∑ l : Fin 3, (∑ a : Fin 3, (if l = a then (1 : ℝ) else 0) * RicMat i a) * hMat j l) =
            ∑ l : Fin 3, RicMat i l * hMat j l := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_eq_single l]
        · simp
        · intro a _ hal
          simp [Ne.symm hal]
        · intro hl
          exact absurd (Finset.mem_univ l) hl
      have hcoll2 :
          (∑ l : Fin 3, (∑ a : Fin 3, (if l = a then (1 : ℝ) else 0) * RicMat j a) * hMat i l) =
            ∑ l : Fin 3, RicMat j l * hMat i l := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_eq_single l]
        · simp
        · intro a _ hal
          simp [Ne.symm hal]
        · intro hl
          exact absurd (Finset.mem_univ l) hl
      rw [hcoll1, hcoll2]
      have hnegsum : (∑ a : Fin 3, ∑ b : Fin 3, (-RmDG i a j b) * hMat a b) =
          -(∑ a : Fin 3, ∑ b : Fin 3, RmDG i a j b * hMat a b) := by
        simp only [neg_mul, Finset.sum_neg_distrib]
      rw [hnegsum]
      ring
    have hinner_fixed : inner0S (I := I3) (M := M) g x 2 fixedHeat (W.hField t x) =
        2 * curvatureQuadratic RicMat hMat := by
      rw [inner0S_two_orthonormal (M := M) g x basis horth fixedHeat (W.hField t x)]
      unfold entryInner
      simp_rw [hfixed_eq, W.hField_eq t ht_ico x]
      have hquad := andersonChow_pointwise_manifold_smooth (M := M) g x basis horth (W.h t x)
        (fun a b => W.symm t ht_ico x (basis a) (basis b))
      have hsum_eq :
          (∑ i : Fin 3, ∑ j : Fin 3,
            (-2 * ∑ a : Fin 3, ∑ b : Fin 3, RmDG i a j b * hMat a b) * hMat i j) =
          -2 * (∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
            metricRm04At (I := I3) (M := M) g x (vec4 (basis i) (basis a) (basis j) (basis b)) *
              W.h t x (vec2 (basis i) (basis j)) * W.h t x (vec2 (basis a) (basis b))) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        change (-2 * (RmDG i a j b * hMat a b)) * hMat i j =
          -2 * (RmDG i a j b * hMat i j * hMat a b)
        ring
      rw [hsum_eq, hquad]
      ring
    have hsymm_inner : inner0S (I := I3) (M := M) g x 2 (W.hField t x) fixedHeat =
        inner0S (I := I3) (M := M) g x 2 fixedHeat (W.hField t x) :=
      inner0S_comm (I := I3) g x 2 _ _
    have hgrad_sum :
        (∑ e : Fin 3, inner0S (I := I3) ((flowG S).metric t) x 2
            (tensor0SCurry (I := I3) (𝕜 := ℝ) (M := M) 2 x (nablaH x) (basis e))
            (tensor0SCurry (I := I3) (𝕜 := ℝ) (M := M) 2 x (nablaH x) (basis e))) =
          ∑ e : Fin 3, normSq0S (I := I3) (M := M) g x 2
            (tensor0SCurry (I := I3) (𝕜 := ℝ) (M := M) 2 x (nablaH x) (basis e)) := by
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [hflow_m t, ← normSq0S_eq_inner]
    have hevol' := hevol
    rw [hlap_eq] at hevol'
    change _ = inner0S (I := I3) ((flowG S).metric t) x 2 fixedHeat (W.hField t x) +
        inner0S (I := I3) ((flowG S).metric t) x 2 (W.hField t x) fixedHeat -
        2 * ∑ e : Fin 3, inner0S (I := I3) ((flowG S).metric t) x 2
            (tensor0SCurry (I := I3) (𝕜 := ℝ) (M := M) 2 x (nablaH x) (basis e))
            (tensor0SCurry (I := I3) (𝕜 := ℝ) (M := M) 2 x (nablaH x) (basis e)) at hevol'
    rw [hflow_m t] at hevol' hgrad_sum ⊢
    rw [hevol', hsymm_inner, hinner_fixed, hgrad_sum]
    have hgrad_def :
        (∑ e : Fin 3, normSq0S (I := I3) (M := M) g x 2
          (tensor0SCurry (I := I3) (𝕜 := ℝ) (M := M) 2 x (nablaH x) (basis e))) =
        ∑ e : Fin 3, normSq0S (I := I3) (M := M) (S.base.metric t) x 2
          (tensor0SCurry (I := I3) (𝕜 := ℝ) (M := M) 2 x
            ((metricNabla0S (I := I3) (S.base.metric t) (W.hField t)) x) (basis e)) := rfl
    have hquad_def : curvatureQuadratic RicMat hMat =
        curvatureQuadratic
          (fun i j => metricRicciAt (I := I3) (M := M) (S.base.metric t) x
            (vec2 (basis i) (basis j)))
          (fun i j => W.h t x (vec2 (basis i) (basis j))) := rfl
    rw [← hgrad_def, ← hquad_def]
    ring

omit [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] [T3Space M] in
/-- **Quotient parabolic subsolution inequality** (`paper/generic-type-i.tex`, lines 13220–13239):
on any regular slab `(tstar, t] ⊂ [0, T)`, the shifted squared quotient
`q(s, x) = |h(s + tstar, x)|² / (R(s + tstar, x) + ρ)²` satisfies
`(∂_s - Δ - (2 / d) ⟨∇d, ∇·⟩) q ≤ 12 C0 ρ q`. -/
theorem quotient_subsolution_of_lichnerowicz
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (hS : IsSolutionOn (I := I3) S)
    (W : SolvesLichnerowiczHeatFixed (S := S))
    {C0 ρ tstar t : ℝ} (hρ : 0 < ρ)
    (hRm : ∀ τ ∈ Set.Ico 0 T, ∀ x : M,
      0 < S.scalar τ x + ρ ∧ rmNormAt (S.base.metric τ) x ≤ C0 * (S.scalar τ x + ρ))
    (htstar : tstar ∈ Set.Ico 0 T) (ht : t ∈ Set.Ico 0 T) (hlt : tstar < t) :
    let T' := t - tstar
    let G' := flowG (S.timeShift tstar)
    let d : ℝ → M → ℝ := fun s x => S.scalar (s + tstar) x + ρ
    let q : ℝ → M → ℝ := fun s x =>
      Tensor0SBundle.normSq0S (I := I3) (M := M) (S.base.metric (s + tstar)) x 2
        (W.h (s + tstar) x) / (d s x) ^ 2
    let X : ℝ → (x : M) → TangentSpace I3 x := fun s x =>
      (2 / d s x) • gradientAt G' s (d s) x
    (∀ s ∈ Set.Icc 0 T', 0 < s → ∀ x : M,
      DifferentiableWithinAt ℝ (fun r => q r x) (Set.Icc 0 T') s) ∧
    (∀ s ∈ Set.Icc 0 T', 0 < s → ∀ x : M,
      MDifferentiableAt I3 𝓘(ℝ, ℝ) (q s) x) ∧
    (∀ s ∈ Set.Icc 0 T', 0 < s → ∀ x : M,
      MDifferentiableAt I3 (I3.prod 𝓘(ℝ, M3))
        (T% fun y : M => gradientFun (I := I3) (G'.metric s) (q s) y) x) ∧
    (∀ s ∈ Set.Icc 0 T', 0 < s → ∀ x : M,
      parabolicOperatorWithDrift (I := I3) G' T' X q s x - (12 * C0 * ρ) * q s x ≤ 0) := by
  classical
  have : IsManifold I3 1 M := IsManifold.of_le (I := I3) (M := M) (n := ∞) (by decide)
  let T' := t - tstar
  let G' := flowG (S.timeShift tstar)
  let u : ℝ → M → ℝ := fun s x =>
    normSq0S (I := I3) (M := M) (S.base.metric (s + tstar)) x 2 (W.h (s + tstar) x)
  let d : ℝ → M → ℝ := fun s x => S.scalar (s + tstar) x + ρ
  let d2 : ℝ → M → ℝ := fun s x => (d s x) ^ 2
  let q : ℝ → M → ℝ := fun s x => u s x / d2 s x
  let X : ℝ → (x : M) → TangentSpace I3 x := fun s x =>
    (2 / d s x) • gradientAt G' s (d s) x
  have hτ_ico : ∀ s ∈ Set.Icc 0 T', s + tstar ∈ Set.Ico 0 T := by
    intro s hs
    exact ⟨by linarith [htstar.1, hs.1], by linarith [ht.2, hs.2]⟩
  have hτ_ioo : ∀ s ∈ Set.Icc 0 T', 0 < s → s + tstar ∈ Set.Ioo 0 T := by
    intro s hs hspos
    exact ⟨by linarith [htstar.1, hspos], by linarith [ht.2, hs.2]⟩
  have hd_pos : ∀ s ∈ Set.Icc 0 T', ∀ x : M, 0 < d s x :=
    fun s hs x => (hRm (s + tstar) (hτ_ico s hs) x).1
  have hu_smooth : ∀ s ∈ Set.Icc 0 T', ContMDiff I3 𝓘(ℝ, ℝ) ∞ (u s) := by
    intro s hs
    have heq : u s = fun y : M =>
        normSq0S (I := I3) (M := M) (S.base.metric (s + tstar)) y 2 (W.hField (s + tstar) y) := by
      funext y
      rw [W.hField_eq (s + tstar) (hτ_ico s hs) y]
    rw [heq]
    exact DifferentialGeometry.Tensor.RSTensor.normSq0S_smooth (I := I3)
      (S.base.metric (s + tstar)) (W.hField (s + tstar))
  have hd_smooth : ∀ s : ℝ, ContMDiff I3 𝓘(ℝ, ℝ) ∞ (d s) := by
    intro s
    exact (scalarSmoothOfSolution (I := I3) S (s + tstar)).add contMDiff_const
  have hd2_smooth : ∀ s : ℝ, ContMDiff I3 𝓘(ℝ, ℝ) ∞ (d2 s) :=
    fun s => (hd_smooth s).pow 2
  have hq_smooth : ∀ s ∈ Set.Icc 0 T', ContMDiff I3 𝓘(ℝ, ℝ) ∞ (q s) :=
    fun s hs => (hu_smooth s hs).div₀ (hd2_smooth s)
      fun y => pow_ne_zero 2 (ne_of_gt (hd_pos s hs y))
  have hdim : ∀ x : M, Module.finrank ℝ (TangentSpace I3 x) = 3 := fun x => by
    change Module.finrank ℝ M3 = 3
    simp
  have hu_time_deriv : ∀ s ∈ Set.Icc 0 T', 0 < s → ∀ x : M,
      ∃ ut : ℝ, HasDerivAt (fun r => u r x) ut s ∧
        ∀ (basis : Module.Basis (Fin 3) ℝ (TangentSpace I3 x))
          (horth : OrthonormalBasisAt (I := I3) (S.base.metric (s + tstar)) x basis),
          ut - laplacianAt (I := I3) G' s (u s) x =
            -2 * (∑ e : Fin 3, normSq0S (I := I3) (M := M) (S.base.metric (s + tstar)) x 2
              (tensor0SCurry (I := I3) (𝕜 := ℝ) (M := M) 2 x
                (metricNabla0S (I := I3) (S.base.metric (s + tstar)) (W.hField (s + tstar)) x)
                (basis e))) +
            4 * curvatureQuadratic
              (fun i j => metricRicciAt (I := I3) (M := M) (S.base.metric (s + tstar)) x
                (vec2 (basis i) (basis j)))
              (fun i j => W.h (s + tstar) x (vec2 (basis i) (basis j))) := by
    intro s hs hspos x
    have hτ := hτ_ioo s hs hspos
    obtain ⟨basis0, horth0⟩ := exists_orthonormalBasisAt (I := I3)
      (S.base.metric (s + tstar)) x (hdim x)
    obtain ⟨ut, hut, _⟩ := normSq_evolution_of_lichnerowicz (M := M) S hS W hτ x basis0 horth0
    have hut_shift : HasDerivAt (fun r => u r x) ut s := by
      have hcomp := hut.comp s ((hasDerivAt_id s).add_const tstar)
      simpa only [Function.comp_def, id_eq, mul_one, u] using hcomp
    refine ⟨ut, hut_shift, fun basis horth => ?_⟩
    obtain ⟨ut', hut', hev⟩ := normSq_evolution_of_lichnerowicz (M := M) S hS W hτ x basis horth
    have heq_ut : ut = ut' := hut.unique hut'
    rw [heq_ut]
    simpa [G', flowG, SolutionOn.timeShift, SolutionFamily.timeShift, SolutionFamily.connection,
      laplacianAt, u] using hev
  have hd_time_deriv : ∀ s ∈ Set.Icc 0 T', 0 < s → ∀ x : M,
      HasDerivAt (fun r => d r x)
        (laplacianAt (I := I3) G' s (d s) x +
          2 * normSq0S (I := I3) (M := M) (S.base.metric (s + tstar)) x 2
            (S.ricci (s + tstar) x)) s := by
    intro s hs hspos x
    have hτ := hτ_ioo s hs hspos
    have hEv := scalarEvolution_of_isSolution (I := I3) S hS (flowG S)
      (fun _ => rfl) (fun _ => rfl) ⟨s + tstar, hτ⟩ x
    have hEv_at : HasDerivAt (fun r => S.scalar r x)
        (laplacianAt (I := I3) (flowG S) (s + tstar) (S.scalar (s + tstar)) x +
          2 * normSq0S (I := I3) (M := M) (S.base.metric (s + tstar)) x 2
            (S.ricci (s + tstar) x)) (s + tstar) :=
      hEv.hasDerivAt ((RealTimeInterval.closedOpen 0 T hT).regular_mem_nhds hτ)
    have hcomp := (hEv_at.comp s ((hasDerivAt_id s).add_const tstar)).add_const ρ
    have hlap_d : laplacianAt (I := I3) (flowG S) (s + tstar) (S.scalar (s + tstar)) x =
        laplacianAt (I := I3) G' s (d s) x := by
      have hsub : S.scalar (s + tstar) = fun y : M => d s y - ρ := by
        funext y; simp [d]
      change laplacian (I := I3) ((flowG S).connection (s + tstar)) ((flowG S).metric (s + tstar))
          (S.scalar (s + tstar)) x =
        laplacian (I := I3) (G'.connection s) (G'.metric s) (d s) x
      rw [hsub]
      have hdspace : ∀ y : M, MDifferentiableAt I3 𝓘(ℝ, ℝ) (d s) y :=
        fun y => (hd_smooth s).contMDiffAt.mdifferentiableAt (by simp)
      have hconst := laplacian_sub_const (I := I3) ((flowG S).connection (s + tstar))
        ((flowG S).metric (s + tstar)) ρ hdspace x
      simpa [G', flowG, SolutionOn.timeShift, SolutionFamily.timeShift,
        SolutionFamily.connection] using hconst
    rw [hlap_d] at hcomp
    simpa only [Function.comp_def, id_eq, mul_one, d] using hcomp
  have hT'_pos : 0 < T' := sub_pos.mpr hlt
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs hspos x
    obtain ⟨ut, hut, _⟩ := hu_time_deriv s hs hspos x
    have hd2_at : HasDerivAt (fun r => d2 r x) _ s :=
      (hd_time_deriv s hs hspos x).pow 2
    exact (hut.div hd2_at
      (pow_ne_zero 2 (ne_of_gt (hd_pos s hs x)))).differentiableAt.differentiableWithinAt
  · intro s hs _ x
    exact (hq_smooth s hs).contMDiffAt.mdifferentiableAt (by simp)
  · intro s hs _ x
    exact gradientFun_mdiffAt (I := I3) (G'.metric s) (hq_smooth s hs) x
  · intro s hs hspos x
    have hτ := hτ_ioo s hs hspos
    have hτ_ico_s := hτ_ico s hs
    let g := S.base.metric (s + tstar)
    obtain ⟨basis, horth⟩ := exists_orthonormalBasisAt (I := I3) g x (hdim x)
    obtain ⟨ut, hut, hev_u⟩ := hu_time_deriv s hs hspos x
    have hdt := hd_time_deriv s hs hspos x
    have huniq : UniqueDiffWithinAt ℝ (Set.Icc 0 T') s :=
      (uniqueDiffOn_Icc hT'_pos).uniqueDiffWithinAt hs
    have hdt_w : DifferentiableWithinAt ℝ (fun r => d r x) (Set.Icc 0 T') s :=
      hdt.differentiableAt.differentiableWithinAt
    have hut_w : DifferentiableWithinAt ℝ (fun r => u r x) (Set.Icc 0 T') s :=
      hut.differentiableAt.differentiableWithinAt
    have hd2_at := hdt.pow 2
    have hd2_w : DifferentiableWithinAt ℝ (fun r => d2 r x) (Set.Icc 0 T') s :=
      hd2_at.differentiableAt.differentiableWithinAt
    have hq_at := hut.div hd2_at (pow_ne_zero 2 (ne_of_gt (hd_pos s hs x)))
    have hq_w : DifferentiableWithinAt ℝ (fun r => q r x) (Set.Icc 0 T') s :=
      hq_at.differentiableAt.differentiableWithinAt
    let P0 := fun f : ℝ → M → ℝ =>
      parabolicOperatorWithDrift (I := I3) G' T' (fun _ _ => 0) f s x
    have hP0_d : P0 d = 2 * normSq0S (I := I3) (M := M) g x 2 (S.ricci (s + tstar) x) := by
      dsimp [P0]
      rw [parabolicOperatorWithDrift_eq, heatOperatorWithDrift_zero_drift,
        heatOperator_eq_laplacianAt, hdt.hasDerivWithinAt.derivWithin huniq]
      ring
    have hP0_d2 : P0 d2 = 2 * d s x * P0 d -
        2 * g.inner x (gradientAt (I := I3) G' s (d s) x) (gradientAt (I := I3) G' s (d s) x) := by
      have hd1 : deriv (fun z : ℝ => z ^ 2) = fun z : ℝ => 2 * z := by
        funext z; simp
      have hd1_diff : DifferentiableAt ℝ (deriv (fun z : ℝ => z ^ 2)) (d s x) := by
        rw [hd1]
        exact ((differentiable_const (2 : ℝ)).mul differentiable_id).differentiableAt
      have hcomp := parabolic_comp (I := I3) G' T' (fun _ _ => 0) (φ := fun z : ℝ => z ^ 2) d s x
        (differentiable_pow 2) hd1_diff
        hdt_w (fun y => (hd_smooth s).contMDiffAt.mdifferentiableAt (by simp))
        (gradientFun_mdiffAt (I := I3) (G'.metric s) (hd_smooth s) x)
      have hderiv1 : deriv (fun z : ℝ => z ^ 2) (d s x) = 2 * d s x := by
        rw [hd1]
      have hderiv2 : deriv (deriv (fun z : ℝ => z ^ 2)) (d s x) = 2 := by
        rw [hd1]
        simp
      rw [hderiv1, hderiv2] at hcomp
      exact hcomp
    have hP0_u : P0 u = -2 * (∑ e : Fin 3, normSq0S (I := I3) (M := M) g x 2
          (tensor0SCurry (I := I3) (𝕜 := ℝ) (M := M) 2 x
            (metricNabla0S (I := I3) g (W.hField (s + tstar)) x) (basis e))) +
        4 * curvatureQuadratic
          (fun i j => metricRicciAt (I := I3) (M := M) g x (vec2 (basis i) (basis j)))
          (fun i j => W.h (s + tstar) x (vec2 (basis i) (basis j))) := by
      dsimp [P0]
      rw [parabolicOperatorWithDrift_eq, heatOperatorWithDrift_zero_drift,
        heatOperator_eq_laplacianAt, hut.hasDerivWithinAt.derivWithin huniq]
      exact hev_u basis horth
    have hmul : P0 (fun r y => q r y * d2 r y) =
        q s x * P0 d2 + d2 s x * P0 q -
          2 * g.inner x (gradientAt (I := I3) G' s (q s) x) (gradientAt (I := I3) G' s (d2 s) x) :=
      parabolic_mul (I := I3) G' T' (fun _ _ => 0) q d2 s x hq_w hd2_w
        (fun y => (hq_smooth s hs).contMDiffAt.mdifferentiableAt (by simp))
        (fun y => (hd2_smooth s).contMDiffAt.mdifferentiableAt (by simp))
        (fun y => gradientFun_mdiffAt (I := I3) (G'.metric s) (hq_smooth s hs) y)
        (fun y => gradientFun_mdiffAt (I := I3) (G'.metric s) (hd2_smooth s) y)
    have hqd2_time : ∀ r ∈ Set.Icc 0 T', q r x * d2 r x = u r x := by
      intro r hr
      exact div_mul_cancel₀ _ (pow_ne_zero 2 (ne_of_gt (hd_pos r hr x)))
    have hqd2_space : (fun y : M => q s y * d2 s y) = u s := by
      funext y
      exact div_mul_cancel₀ _ (pow_ne_zero 2 (ne_of_gt (hd_pos s hs y)))
    have hP0_qd2 : P0 (fun r y => q r y * d2 r y) = P0 u := by
      dsimp [P0]
      rw [parabolicOperatorWithDrift_eq, parabolicOperatorWithDrift_eq]
      have hderiv_eq : derivWithin (fun r => q r x * d2 r x) (Set.Icc 0 T') s =
          derivWithin (fun r => u r x) (Set.Icc 0 T') s :=
        derivWithin_congr (fun r hr => hqd2_time r hr) (hqd2_time s hs)
      rw [hderiv_eq]
      congr 1
      simp only [heatOperatorWithDrift_zero_drift, heatOperator_eq_laplacianAt, laplacianAt,
        hqd2_space]
    have hgrad_d2 : gradientAt (I := I3) G' s (d2 s) x =
        (2 * d s x) • gradientAt (I := I3) G' s (d s) x := by
      change gradientFun (I := I3) g (fun y => d s y ^ 2) x =
        (2 * d s x) • gradientFun (I := I3) g (d s) x
      have h := gradientFun_pow (I := I3) g 1
        ((hd_smooth s).contMDiffAt.mdifferentiableAt (by simp) :
          MDifferentiableAt I3 𝓘(ℝ, ℝ) (d s) x)
      simpa using h
    have hgrad_u : gradientAt (I := I3) G' s (u s) x =
        q s x • gradientAt (I := I3) G' s (d2 s) x +
          d2 s x • gradientAt (I := I3) G' s (q s) x := by
      change gradFun (I := I3) g (u s) x =
        q s x • gradFun (I := I3) g (d2 s) x + d2 s x • gradFun (I := I3) g (q s) x
      rw [← hqd2_space]
      exact gradFun_mul (I := I3) g
        ((hq_smooth s hs).contMDiffAt.mdifferentiableAt (by simp))
        ((hd2_smooth s).contMDiffAt.mdifferentiableAt (by simp))
    let RicMat : Matrix (Fin 3) (Fin 3) ℝ :=
      fun i j => metricRicciAt (I := I3) (M := M) g x (vec2 (basis i) (basis j))
    let hMat : Matrix (Fin 3) (Fin 3) ℝ :=
      fun i j => W.h (s + tstar) x (vec2 (basis i) (basis j))
    let nablaH := metricNabla0S (I := I3) g (W.hField (s + tstar))
    let gradh2 : ℝ := ∑ e : Fin 3, normSq0S (I := I3) (M := M) g x 2
      (tensor0SCurry (I := I3) (𝕜 := ℝ) (M := M) 2 x (nablaH x) (basis e))
    let grad_d := gradientAt (I := I3) G' s (d s) x
    let grad_q := gradientAt (I := I3) G' s (q s) x
    let grad_u := gradientAt (I := I3) G' s (u s) x
    let graddd : ℝ := g.inner x grad_d grad_d
    let graddq : ℝ := g.inner x grad_d grad_q
    let gradud : ℝ := g.inner x grad_u grad_d
    have hgradud_rel : gradud = 2 * d s x * q s x * graddd + d2 s x * graddq := by
      dsimp [gradud, grad_u, graddd, graddq, grad_d, grad_q]
      rw [hgrad_u, hgrad_d2]
      change g.inner x (q s x • ((2 * d s x) • grad_d) + d2 s x • grad_q) grad_d = _
      rw [map_add, add_apply, map_smul, smul_apply,
        map_smul, smul_apply, map_smul, smul_apply,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, g.symm x grad_q grad_d]
      ring
    have hgrad_sq_nonneg : 0 ≤ d s x ^ 2 * gradh2 - d s x * gradud + u s x * graddd := by
      let c : Fin 3 → ℝ := fun e => g.inner x grad_d (basis e)
      have hgraddd_eq : graddd = ∑ e : Fin 3, c e ^ 2 := by
        dsimp [graddd, c]
        rw [inner_eq_sum_orthonormalBasis (M := M) g x basis horth grad_d grad_d]
        refine Finset.sum_congr rfl fun e _ => ?_
        ring
      have hgradud_eq : gradud =
          2 * ∑ e : Fin 3, c e * inner0S (I := I3) (M := M) g x 2
            (tensor0SCurry (I := I3) (𝕜 := ℝ) (M := M) 2 x (nablaH x) (basis e))
            (W.h (s + tstar) x) := by
        dsimp [gradud, grad_u]
        change g.inner x (gradFun (I := I3) g (u s) x) grad_d = _
        rw [inner_gradFun]
        have hmv : mfderiv I3 𝓘(ℝ, ℝ) (u s) x grad_d = mvfderiv (I := I3) (u s) x grad_d := rfl
        rw [hmv]
        have hu_field : u s = fun y : M =>
            normSq0S (I := I3) (M := M) g y 2 (W.hField (s + tstar) y) := by
          funext y
          exact congrArg (normSq0S (I := I3) (M := M) g y 2)
            (W.hField_eq (s + tstar) hτ_ico_s y).symm
        obtain ⟨Xsec, hXsec⟩ := ContMDiffSection.exists_eq_at
          (I := I3) (F := M3) (V := TangentSpace I3) (n := (⊤ : ℕ∞)) x grad_d
        have hnabla := normSq0S_nabla (I := I3) (metricCov (I := I3) g) g
          (leviCivitaConnection_isMetricCompatible (I := I3) g) (W.hField (s + tstar)) Xsec x
        rw [← hu_field, hXsec] at hnabla
        rw [hnabla]
        have hXreal : nabla0SFun (𝕜 := ℝ) (E := M3) (H := M3) (I := I3) (M := M) 2
            (metricCov (I := I3) g) Xsec (W.hField (s + tstar)) x =
            tensor0SCurry (I := I3) (𝕜 := ℝ) (M := M) 2 x (nablaH x) grad_d := by
          ext v
          rw [tensor0S_curry_apply_cons, ← hXsec]
          exact ((totalNabla0S_realizes 2 (metricCov (I := I3) g) (W.hField (s + tstar)) _).apply
            Xsec x v).symm
        rw [hXreal, W.hField_eq (s + tstar) hτ_ico_s x]
        have hgrad_d_exp : grad_d = ∑ e : Fin 3, c e • basis e := by
          conv_lhs => rw [(basis.sum_repr grad_d).symm]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [← basis_inner_repr (M := M) g x basis horth grad_d e]
        rw [hgrad_d_exp]
        have hcurry_sum : tensor0SCurry (I := I3) (𝕜 := ℝ) (M := M) 2 x (nablaH x)
            (∑ e : Fin 3, c e • basis e) =
            ∑ e : Fin 3, c e • tensor0SCurry (I := I3) (𝕜 := ℝ) (M := M) 2 x
              (nablaH x) (basis e) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun e _ => map_smul _ _ _
        rw [hcurry_sum]
        unfold inner0S MetricFiberData.inner
        rw [map_sum]
        simp only [LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      have hpt_e : ∀ e : Fin 3,
          normSq0S (I := I3) (M := M) g x 2
            (d s x • tensor0SCurry (I := I3) (𝕜 := ℝ) (M := M) 2 x (nablaH x) (basis e) -
              c e • W.h (s + tstar) x) =
          d s x ^ 2 * normSq0S (I := I3) (M := M) g x 2
            (tensor0SCurry (I := I3) (𝕜 := ℝ) (M := M) 2 x (nablaH x) (basis e)) -
          2 * d s x * c e * inner0S (I := I3) (M := M) g x 2
            (tensor0SCurry (I := I3) (𝕜 := ℝ) (M := M) 2 x (nablaH x) (basis e))
            (W.h (s + tstar) x) +
          c e ^ 2 * u s x := by
        intro e
        rw [normSq0S_sub, normSq0S_eq_inner, normSq0S_eq_inner,
          inner0S_smul_left, inner0S_smul_right,
          inner0S_smul_left, inner0S_smul_right,
          inner0S_smul_left, inner0S_smul_right]
        change d s x * (d s x * normSq0S (I := I3) g x 2 _) -
            2 * (d s x * (c e * inner0S (I := I3) g x 2 _ _)) +
            c e * (c e * u s x) = _
        ring
      have hsum_sq : 0 ≤ ∑ e : Fin 3, normSq0S (I := I3) (M := M) g x 2
          (d s x • tensor0SCurry (I := I3) (𝕜 := ℝ) (M := M) 2 x (nablaH x) (basis e) -
            c e • W.h (s + tstar) x) :=
        Finset.sum_nonneg fun e _ => normSq0S_nonneg (I := I3) g x 2 _
      have hident :
          (∑ e : Fin 3, normSq0S (I := I3) (M := M) g x 2
            (d s x • tensor0SCurry (I := I3) (𝕜 := ℝ) (M := M) 2 x (nablaH x) (basis e) -
              c e • W.h (s + tstar) x)) =
          d s x ^ 2 * gradh2 - d s x * gradud + u s x * graddd := by
        simp_rw [hpt_e, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        rw [hgraddd_eq, hgradud_eq]
        dsimp [gradh2]
        have hfirst_sum :
            (∑ e : Fin 3, d s x ^ 2 * normSq0S (I := I3) (M := M) g x 2
              (tensor0SCurry (I := I3) (𝕜 := ℝ) (M := M) 2 x (nablaH x) (basis e))) =
            d s x ^ 2 * ∑ e : Fin 3, normSq0S (I := I3) (M := M) g x 2
              (tensor0SCurry (I := I3) (𝕜 := ℝ) (M := M) 2 x (nablaH x) (basis e)) := by
          rw [Finset.mul_sum]
        have hcross_sum :
            (∑ e : Fin 3, 2 * d s x * c e * inner0S (I := I3) (M := M) g x 2
              (tensor0SCurry (I := I3) (𝕜 := ℝ) (M := M) 2 x (nablaH x) (basis e))
              (W.h (s + tstar) x)) =
            d s x * (2 * ∑ e : Fin 3, c e * inner0S (I := I3) (M := M) g x 2
              (tensor0SCurry (I := I3) (𝕜 := ℝ) (M := M) 2 x (nablaH x) (basis e))
              (W.h (s + tstar) x)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          ring
        have hsq_sum : (∑ e : Fin 3, c e ^ 2 * u s x) = u s x * ∑ e : Fin 3, c e ^ 2 := by
          rw [← Finset.sum_mul, mul_comm]
        rw [hfirst_sum, hcross_sum, hsq_sum]
      linarith only [hsum_sq, hident]
    have hRicSymm : IsSymm3 RicMat := by
      intro i j
      dsimp [RicMat]
      rw [metricRicciAt_apply_eq_ricciTensor, metricRicciAt_apply_eq_ricciTensor]
      exact ricciTensor_symm (I := I3) g x (basis i) (basis j)
    have hhSymm : IsSymm3 hMat := fun i j => W.symm (s + tstar) hτ_ico_s x (basis i) (basis j)
    have hC0_nonneg : 0 ≤ C0 := by
      have hrm0 := hRm (s + tstar) hτ_ico_s x
      have hnn : 0 ≤ rmNormAt g x := Real.sqrt_nonneg _
      nlinarith [hrm0.1, hrm0.2]
    have hRmSq_le : 4 * entryInner RicMat RicMat - matTrace RicMat ^ 2 ≤ (C0 * d s x) ^ 2 := by
      have hrm_le := (hRm (s + tstar) hτ_ico_s x).2
      have hrm_sq : rmNormAt g x ^ 2 ≤ (C0 * d s x) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hrm_le 2
      have hrm_val : rmNormAt g x ^ 2 =
          normSq0S (I := I3) (M := M) g x 4 (metricRm04At (I := I3) (M := M) g x) := by
        unfold rmNormAt
        exact Real.sq_sqrt (normSq0S_nonneg (I := I3) g x 4 _)
      have hric_inner : entryInner RicMat RicMat =
          normSq0S (I := I3) (M := M) g x 2 (metricRicciAt (I := I3) (M := M) g x) :=
        (normSq0S_two_orthonormal (M := M) g x basis horth _).symm
      have hscal_eq : matTrace RicMat = metricScalarAt (I := I3) (M := M) g x := by
        have htr := scalarRealizesRicciTraceAt_delta3 (I := I3) g
          (metricRicciAt (I := I3) (M := M) g x) horth
        rw [metricScalarAt_def, htr]
        unfold matTrace DifferentialGeometry.Geometry.Curvature.delta3 RicMat
        simp [Fin.sum_univ_three]
      rw [hric_inner, hscal_eq, ← ricciNormSq_eq_four_ricci_sub_scalar_sq (M := M) g x, ← hrm_val]
      exact hrm_sq
    have hd_eq_trace : d s x = matTrace RicMat + ρ := by
      dsimp [d]
      have htr := scalarRealizesRicciTraceAt_delta3 (I := I3) g
        (metricRicciAt (I := I3) (M := M) g x) horth
      have hsc : S.scalar (s + tstar) x = metricScalarAt (I := I3) (M := M) g x := rfl
      rw [hsc, metricScalarAt_def, htr]
      unfold matTrace DifferentialGeometry.Geometry.Curvature.delta3 RicMat
      simp [Fin.sum_univ_three]
    have hRicNorm : Real.sqrt (entryInner RicMat RicMat) ≤ C0 * (matTrace RicMat + ρ) := by
      rw [← hd_eq_trace]
      exact acRicciNorm_le_of_rmNorm_sq_le RicMat hRicSymm C0 (d s x)
        (hd_pos s hs x) hC0_nonneg hRmSq_le
    have hAC_reac := andersonChow_shifted_reaction RicMat hMat hRicSymm hhSymm ρ C0 hρ.le
      (by rw [← hd_eq_trace]; exact hd_pos s hs x) hRicNorm
    rw [← hd_eq_trace] at hAC_reac
    have hric_eq_norm : entryInner RicMat RicMat =
        normSq0S (I := I3) (M := M) g x 2 (S.ricci (s + tstar) x) := by
      change entryInner RicMat RicMat =
        normSq0S (I := I3) (M := M) g x 2 (metricRicciAt (I := I3) (M := M) g x)
      exact (normSq0S_two_orthonormal (M := M) g x basis horth _).symm
    have hu_eq_inner : entryInner hMat hMat = u s x :=
      (normSq0S_two_orthonormal (M := M) g x basis horth (W.h (s + tstar) x)).symm
    rw [hric_eq_norm, hu_eq_inner] at hAC_reac
    have hdpos := hd_pos s hs x
    have hdne : d s x ≠ 0 := ne_of_gt hdpos
    have hP0_q_rel :
        parabolicOperatorWithDrift (I := I3) G' T' X q s x =
          P0 q - 2 / d s x * graddq := by
      dsimp [P0, graddq, grad_d, grad_q]
      rw [parabolicOperatorWithDrift_eq, parabolicOperatorWithDrift_eq,
        heatOperatorWithDrift, heatOperatorWithDrift, driftTerm, driftTerm]
      have hG'm : G'.metric s = g := rfl
      have hX_eq : X s x = (2 / d s x) • gradientAt G' s (d s) x := rfl
      rw [hX_eq, map_smul, smul_apply, smul_eq_mul,
        map_zero, zero_apply, add_zero, hG'm]
      ring
    have hgdq : g.inner x (gradientAt (I := I3) G' s (q s) x) (gradientAt (I := I3) G' s (d2 s) x) =
        2 * d s x * graddq := by
      rw [hgrad_d2]
      change g.inner x grad_q ((2 * d s x) • grad_d) = _
      rw [g.symm x grad_q ((2 * d s x) • grad_d), map_smul, smul_apply, smul_eq_mul]
    have hmul' : d s x ^ 2 * P0 q = P0 u - (u s x / d s x ^ 2) * P0 d2 + 4 * d s x * graddq := by
      have h1 : d2 s x * P0 q = P0 u - q s x * P0 d2 +
          2 * g.inner x (gradientAt (I := I3) G' s (q s) x)
            (gradientAt (I := I3) G' s (d2 s) x) := by
        linarith only [hmul, hP0_qd2]
      rw [hgdq] at h1
      change d s x ^ 2 * P0 q = P0 u - (u s x / d s x ^ 2) * P0 d2 + 2 * (2 * d s x * graddq) at h1
      linarith only [h1]
    have hmain_eq := quotient_drift_identity (d s x) (u s x) (P0 q) (P0 u) (P0 d) (P0 d2)
      graddd graddq gradud gradh2 (curvatureQuadratic RicMat hMat)
      (normSq0S (I := I3) (M := M) g x 2 (S.ricci (s + tstar) x))
      hdne hP0_d hP0_d2 hmul' hP0_u hgradud_rel
    have hterm1 : -2 / d s x ^ 2 * (d s x ^ 2 * gradh2 - d s x * gradud + u s x * graddd) ≤ 0 := by
      have h1 : 0 ≤ 2 / d s x ^ 2 := by positivity
      rw [neg_div]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h1) hgrad_sq_nonneg
    have hd2_pos : 0 < d s x ^ 2 := sq_pos_of_pos hdpos
    have hmul_le : d s x ^ 2 * parabolicOperatorWithDrift (I := I3) G' T' X q s x ≤
        d s x ^ 2 * (12 * C0 * ρ * q s x) := by
      rw [hP0_q_rel, hmain_eq]
      have h2 : d s x ^ 2 * (4 * curvatureQuadratic RicMat hMat / d s x ^ 2 -
            4 * normSq0S (I := I3) (M := M) g x 2 (S.ricci (s + tstar) x) * u s x / d s x ^ 3) ≤
          d s x ^ 2 * (12 * C0 * ρ * (u s x / d s x ^ 2)) :=
        mul_le_mul_of_nonneg_left hAC_reac hd2_pos.le
      change -2 / d s x ^ 2 * (d s x ^ 2 * gradh2 - d s x * gradud + u s x * graddd) +
          d s x ^ 2 * (4 * curvatureQuadratic RicMat hMat / d s x ^ 2 -
            4 * normSq0S (I := I3) (M := M) g x 2 (S.ricci (s + tstar) x) * u s x / d s x ^ 3) ≤
          d s x ^ 2 * (12 * C0 * ρ * (u s x / d s x ^ 2))
      linarith only [hterm1, h2]
    have hdiv := le_of_mul_le_mul_left hmul_le hd2_pos
    linarith only [hdiv]

end AnalyticBridge

section MainTheorem

universe u

/-- **Section 13 Lemma `lem:ac-uniform-start`** (`paper/generic-type-i.tex`, lines 13202–13245):
for every `C0 : ℝ` there exists a universal constant `C = 6 * max C0 1 > 0` (chosen before the
closed 3-manifold `M`, the horizon `T`, and the Ricci flow `S`) such that under `0 < R + ρ` and
`|Rm| ≤ C0 (R + ρ)` on `[0, T)`, every smooth symmetric solution `W` of `∂_t h = Δ_L h`
satisfies `sup_M (|h| / (R + ρ))(t) ≤ exp(C ρ (t - tstar)) sup_M (|h| / (R + ρ))(tstar)`
for all `0 ≤ tstar ≤ t < T`. -/
theorem lem_ac_uniform_start : LemAcUniformStartStatement.{u} := by
  classical
  intro C0
  refine ⟨6 * max C0 1, by positivity, ?_⟩
  intro M _ _ _ _ _ _ T hT S hS ρ hρ hRm W tstar t htstar ht hle
  by_cases hM : IsEmpty M
  · simp [pinchingRatio]
  · rw [not_isEmpty_iff] at hM
    obtain ⟨x₀⟩ := hM
    have hC0 : 0 ≤ C0 := by
      have hrm0 := hRm tstar htstar x₀
      have hnn : 0 ≤ rmNormAt (S.base.metric tstar) x₀ := Real.sqrt_nonneg _
      nlinarith [hrm0.1, hrm0.2]
    have hC_ge : 6 * C0 ≤ 6 * max C0 1 := by
      linarith [le_max_left C0 1]
    rcases eq_or_lt_of_le hle with rfl | hlt
    · simp
    · let T' := t - tstar
      have hT' : 0 < T' := sub_pos.mpr hlt
      let G' := flowG (S.timeShift tstar)
      let d : ℝ → M → ℝ := fun s x => S.scalar (s + tstar) x + ρ
      let q : ℝ → M → ℝ := fun s x =>
        Tensor0SBundle.normSq0S (I := I3) (M := M) (S.base.metric (s + tstar)) x 2
          (W.h (s + tstar) x) / (d s x) ^ 2
      let X : ℝ → (x : M) → TangentSpace I3 x := fun s x =>
        (2 / d s x) • gradientAt G' s (d s) x
      have hslab_sub : Set.MapsTo (fun p : ℝ × M => (p.1 + tstar, p.2))
          (spacetimeSlab (M := M) T') (Set.Ico 0 T ×ˢ (Set.univ : Set M)) := by
        intro p hp
        exact ⟨⟨by linarith [htstar.1, hp.1.1], by linarith [ht.2, hp.1.2]⟩, Set.mem_univ _⟩
      have hmap_cont : Continuous (fun p : ℝ × M => (p.1 + tstar, p.2)) :=
        (continuous_fst.add continuous_const).prodMk continuous_snd
      have hu_cont : ContinuousOn (fun p : ℝ × M =>
          Tensor0SBundle.normSq0S (I := I3) (M := M) (S.base.metric (p.1 + tstar)) p.2 2
            (W.h (p.1 + tstar) p.2)) (spacetimeSlab (M := M) T') :=
        ContinuousOn.comp
          (g := fun p : ℝ × M => Tensor0SBundle.normSq0S (I := I3) (M := M)
            (S.base.metric p.1) p.2 2 (W.h p.1 p.2))
          (f := fun p : ℝ × M => (p.1 + tstar, p.2))
          W.normSq_continuousOn hmap_cont.continuousOn hslab_sub
      have hscal_cont : ContinuousOn (fun p : ℝ × M => S.scalar (p.1 + tstar) p.2)
          (spacetimeSlab (M := M) T') :=
        ContinuousOn.comp
          (g := fun p : ℝ × M => S.scalar p.1 p.2)
          (f := fun p : ℝ × M => (p.1 + tstar, p.2))
          hS.scalarCont hmap_cont.continuousOn hslab_sub
      have hd_cont : ContinuousOn (fun p : ℝ × M => d p.1 p.2) (spacetimeSlab (M := M) T') :=
        hscal_cont.add continuousOn_const
      have hq_cont : ContinuousOn (fun p : ℝ × M => q p.1 p.2) (spacetimeSlab (M := M) T') := by
        refine hu_cont.div (hd_cont.pow 2) fun p hp => ?_
        have hp' := hslab_sub hp
        exact pow_ne_zero 2 (ne_of_gt (hRm (p.1 + tstar) hp'.1 p.2).1)
      have hq0_cont : Continuous (fun x : M => q 0 x) := by
        have hslice : ContinuousOn (fun x : M => q 0 x) Set.univ :=
          ContinuousOn.comp (g := fun p : ℝ × M => q p.1 p.2)
            (f := fun x : M => ((0 : ℝ), x)) hq_cont
            (continuousOn_const.prodMk continuousOn_id)
            fun x _ => ⟨⟨le_rfl, hT'.le⟩, Set.mem_univ x⟩
        exact continuousOn_univ.mp hslice
      obtain ⟨y₀, _, hy₀_max⟩ :=
        isCompact_univ.exists_isMaxOn Set.univ_nonempty hq0_cont.continuousOn
      let M₀ : ℝ := q 0 y₀
      let v : ℝ → M → ℝ := fun s _ => Real.exp (12 * C0 * ρ * s) * M₀
      have hv_cont : ContinuousOn (fun p : ℝ × M => v p.1 p.2) (spacetimeSlab (M := M) T') :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
          continuous_const).continuousOn
      have hv_time : ∀ s ∈ Set.Icc 0 T', 0 < s → ∀ x : M,
          DifferentiableWithinAt ℝ (fun r => v r x) (Set.Icc 0 T') s := by
        intro s _ _ x
        exact (((differentiableAt_const (12 * C0 * ρ)).mul differentiableAt_id).exp.mul
          (differentiableAt_const M₀)).differentiableWithinAt
      have hv_mdiff : ∀ s ∈ Set.Icc 0 T', 0 < s → ∀ x : M,
          MDifferentiableAt I3 𝓘(ℝ, ℝ) (v s) x :=
        fun _ _ _ _ => mdifferentiableAt_const
      have hv_grad : ∀ s ∈ Set.Icc 0 T', 0 < s → ∀ x : M,
          MDifferentiableAt I3 (I3.prod 𝓘(ℝ, M3))
            (T% fun y : M => gradientFun (I := I3) (G'.metric s) (v s) y) x :=
        fun s _ _ x => gradientFun_mdiffAt (I := I3) (G'.metric s) contMDiff_const x
      have hv_super : ∀ s ∈ Set.Icc 0 T', 0 < s → ∀ x : M,
          0 ≤ parabolicOperatorWithDrift (I := I3) G' T' X v s x - (12 * C0 * ρ) * v s x := by
        intro s hs _ x
        have huniq : UniqueDiffWithinAt ℝ (Set.Icc 0 T') s :=
          (uniqueDiffOn_Icc hT').uniqueDiffWithinAt hs
        have hder : HasDerivAt (fun r : ℝ => Real.exp (12 * C0 * ρ * r) * M₀)
            ((12 * C0 * ρ) * (Real.exp (12 * C0 * ρ * s) * M₀)) s := by
          have h1 := ((hasDerivAt_id s).const_mul (12 * C0 * ρ)).exp.mul_const M₀
          simpa [mul_assoc, mul_comm, mul_left_comm] using h1
        have hheat : heatOperatorWithDrift (I := I3) G' s (X s) (v s) x = 0 := by
          unfold heatOperatorWithDrift laplacianAt driftTerm gradientAt
          rw [laplacian_const, gradientFun_const]
          simp
        rw [parabolicOperatorWithDrift_eq, hheat, hder.hasDerivWithinAt.derivWithin huniq]
        simp [v]
      obtain ⟨hq_time, hq_mdiff, hq_grad, hq_sub⟩ :=
        quotient_subsolution_of_lichnerowicz (M := M) S hS W hρ hRm htstar ht hlt
      have hcmp := heat_pot_comparison_with_drift (I := I3) G' X
        (fun _ _ => 12 * C0 * ρ) q v (12 * C0 * ρ)
        hq_cont hv_cont hq_time hv_time hq_mdiff hv_mdiff hq_grad hv_grad
        hq_sub hv_super (fun _ _ _ => le_rfl)
        (fun x => by simpa [v, M₀] using hy₀_max (Set.mem_univ x))
      have hT'_mem : T' ∈ Set.Icc 0 T' := ⟨hT'.le, le_rfl⟩
      have hpt : ∀ x : M, q T' x ≤ Real.exp (12 * C0 * ρ * T') * M₀ :=
        fun x => hcmp T' hT'_mem x
      refine iSup_le fun x => ?_
      have hx_sq : Real.sqrt (q T' x) ≤ Real.exp (6 * C0 * ρ * T') * Real.sqrt M₀ := by
        have hM0_nn : 0 ≤ M₀ := by
          dsimp [M₀, q]
          exact div_nonneg (normSq0S_nonneg _ _ _ _) (sq_nonneg _)
        have hle_sqrt := Real.sqrt_le_sqrt (hpt x)
        rw [Real.sqrt_mul (Real.exp_pos _).le, ← Real.exp_half] at hle_sqrt
        refine hle_sqrt.trans_eq ?_
        congr 2
        ring
      have hqt_eq : Real.sqrt (q T' x) =
          Real.sqrt (Tensor0SBundle.normSq0S (I := I3) (M := M) (S.base.metric t) x 2
            (W.h t x)) / (S.scalar t x + ρ) := by
        have hadd : T' + tstar = t := by dsimp [T']; ring
        have hd_t_pos : 0 < S.scalar t x + ρ := (hRm t ht x).1
        dsimp [q, d]
        rw [hadd, Real.sqrt_div (normSq0S_nonneg (I := I3) (S.base.metric t) x 2 _),
          Real.sqrt_sq hd_t_pos.le]
      have hq0_eq : Real.sqrt M₀ =
          Real.sqrt (Tensor0SBundle.normSq0S (I := I3) (M := M) (S.base.metric tstar) y₀ 2
            (W.h tstar y₀)) / (S.scalar tstar y₀ + ρ) := by
        have hd_0_pos : 0 < S.scalar tstar y₀ + ρ := (hRm tstar htstar y₀).1
        dsimp [M₀, q, d]
        rw [zero_add, Real.sqrt_div (normSq0S_nonneg (I := I3) (S.base.metric tstar) y₀ 2 _),
          Real.sqrt_sq hd_0_pos.le]
      have hexp_mono : Real.exp (6 * C0 * ρ * T') ≤
          Real.exp (6 * max C0 1 * ρ * (t - tstar)) := by
        apply Real.exp_le_exp.mpr
        have hfac : 0 ≤ ρ * T' := mul_nonneg hρ.le hT'.le
        dsimp [T'] at hfac ⊢
        nlinarith [hC_ge, hfac]
      have hsqrt_nn : 0 ≤ Real.sqrt M₀ := Real.sqrt_nonneg _
      have hbd : Real.sqrt (q T' x) ≤ Real.exp (6 * max C0 1 * ρ * (t - tstar)) * Real.sqrt M₀ :=
        hx_sq.trans (mul_le_mul_of_nonneg_right hexp_mono hsqrt_nn)
      rw [hqt_eq] at hbd
      calc
        ENNReal.ofReal (Real.sqrt (Tensor0SBundle.normSq0S (I := I3) (M := M)
            (S.base.metric t) x 2 (W.h t x)) / (S.scalar t x + ρ))
            ≤ ENNReal.ofReal (Real.exp (6 * max C0 1 * ρ * (t - tstar)) * Real.sqrt M₀) :=
          ENNReal.ofReal_le_ofReal hbd
        _ = ENNReal.ofReal (Real.exp (6 * max C0 1 * ρ * (t - tstar))) *
              ENNReal.ofReal (Real.sqrt M₀) :=
          ENNReal.ofReal_mul (Real.exp_pos _).le
        _ ≤ ENNReal.ofReal (Real.exp (6 * max C0 1 * ρ * (t - tstar))) *
            pinchingRatioFixed (S := S) W ρ tstar := by
          gcongr
          rw [hq0_eq]
          exact le_iSup (fun y : M => ENNReal.ofReal
            (Real.sqrt (Tensor0SBundle.normSq0S (I := I3) (M := M) (S.base.metric tstar) y 2
              (W.h tstar y)) / (S.scalar tstar y + ρ))) y₀

end MainTheorem

end GenericTypeI

end
