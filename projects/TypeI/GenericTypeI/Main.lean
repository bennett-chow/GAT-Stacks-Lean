/-
Copyright (c) 2026 GenericTypeI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GenericTypeI.Statements.Section01
public import GenericTypeI.Statements.Section05Early
public import GenericTypeI.Statements.Section05Rest
public import GenericTypeI.Statements.Section09
public import GenericTypeI.Statements.Section10
public import GenericTypeI.Statements.Section11
public import GenericTypeI.Statements.Section13
public import GenericTypeI.Statements.Section14
public import GenericTypeI.Statements.Section15
public import GenericTypeI.Blackbox.BamlerKleiner
public import GenericTypeI.Blackbox.HeatKernel
public import GenericTypeI.Category.AllHorizon
public import GenericTypeI.Category.ImmortalDecay
public import GenericTypeI.Category.SmoothDependenceClose
public import GenericTypeI.FastBranch.FastMeagre
public import GenericTypeI.FastBranch.FixedSourceCategory
public import GenericTypeI.FastBranch.FixedSourceExclusion
public import GenericTypeI.FastBranch.MarkingCover
public import GenericTypeI.FastBranch.Section14
public import GenericTypeI.FastBranch.Sec15StmtRegressions
public import GenericTypeI.SlowBranch.Section09Close
public import GenericTypeI.Section10.FastChartsClose
public import GenericTypeI.Section11.FastCurvatureClose
public import GenericTypeI.Criterion.EternalExtraction
public import GenericTypeI.Criterion.PointPicking
public import DGExt.Analysis.Measure.Wasserstein.HnCenter
public import DGExt.Geometry.Flow.RicciFlow.HeatKernel.Defs
public import DGExt.Geometry.Flow.RicciFlow.HeatKernel.Basic
public import DGExt.Geometry.Flow.RicciFlow.Extension.Maximal.SingularityType
public import DGExt.Geometry.Flow.RicciFlow.Soliton.Bryant.BlowUp
public import DGExt.Geometry.Metric.SpaceOfMetrics.Basic
public import DifferentialGeometry.Analysis.Sobolev.Embedding.CovariantDerivative.OrderDropping
public import DifferentialGeometry.Analysis.Sobolev.Embedding.Tensor.SharpC0JetSum
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Separable
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.SmoothInjectivity
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Bounds.IteratedCovariantDerivative
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Equivalence.Norm
public import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.Embedding.H2Pointwise
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ResidualCoefficient.MetricPerturbation
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Curvature.Sections
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Norm
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.RiemannRicciNorm
public import DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.CurvatureContinuity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.OpenCover
public import DifferentialGeometry.Geometry.Metric.Convergence.BackgroundJetComparison
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.ConnectionChange
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.CovariantTwoTensor
public import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.OpenTensorJets
public import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness
public import DifferentialGeometry.Geometry.Metric.Family.UniformBounds
public import DifferentialGeometry.Geometry.Metric.Coordinates.OpenRestriction
public import DifferentialGeometry.Geometry.Metric.Pullback.DerivativeNorm
public import DifferentialGeometry.Geometry.Operator.Gradient.LipschitzBound
public import DifferentialGeometry.Geometry.Operator.Tensor.NormBridge
public import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.CrossTensorPullback
public import DifferentialGeometry.Geometry.TensorField.Mixed.CovariantTwoTensor
public import DifferentialGeometry.Topology.Covering.SmoothLift
public import DifferentialGeometry.Topology.FundamentalGroup.Sphere
public import DifferentialGeometry.Topology.Homology.ClosedManifold
public import DifferentialGeometry.Topology.Manifold.AddCircle.Circle
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Product
public import DifferentialGeometry.Topology.Manifold.OrientationCoverDeck
public import DifferentialGeometry.Topology.ProjectiveSpace.AntipodalCylinderOrientation
public import DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotientSmoothModels
public import DifferentialGeometry.Topology.StandardModel
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Top-down deduction of `thm:main` on `s20-73cfbfb`

Prototyping new bridge eliminations before porting remaining unconditional theorems and
wiring `thmMain_of` and `thmMain_of_l1_wired`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter MeasureTheory Set Topology
open DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.SpaceOfMetrics
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open scoped ENNReal Topology BigOperators Manifold ContDiff Simplicial DirectSum

namespace GenericTypeI

universe u

/-- Ambient Euclidean model space `ℝ³` for closed 3-manifolds. -/
abbrev MainE3 := EuclideanSpace ℝ (Fin 3)

/-- Ambient smooth model with corners on `ℝ³`. -/
abbrev MainI3 : ModelWithCorners ℝ MainE3 MainE3 := 𝓘(ℝ, MainE3)

private lemma mainE3_finrank : Module.finrank ℝ MainE3 = 3 := by simp

private lemma mainTangent_finrank {M : Type u} [TopologicalSpace M]
    [ChartedSpace MainE3 M] [IsManifold MainI3 ∞ M] (x : M) :
    Module.finrank ℝ (TangentSpace MainI3 x) = 3 :=
  finrank_euclideanSpace_fin

section ThreeDimCurvatureBounds

private def finSuccProdEquiv (n : ℕ) : (Fin (n + 1) → Fin 3) ≃ Fin 3 × (Fin n → Fin 3) where
  toFun f := (f 0, Fin.tail f)
  invFun p := Fin.cons p.1 p.2
  left_inv f := Fin.cons_self_tail f
  right_inv p := by ext <;> simp

private lemma sum_fin_succ {n : ℕ} (F : (Fin (n + 1) → Fin 3) → ℝ) :
    (∑ s : Fin (n + 1) → Fin 3, F s) = ∑ a : Fin 3, ∑ t : Fin n → Fin 3, F (Fin.cons a t) := by
  rw [← Equiv.sum_comp (finSuccProdEquiv n).symm F]
  exact Fintype.sum_prod_type (fun p : Fin 3 × (Fin n → Fin 3) => F (Fin.cons p.1 p.2))

private lemma normSq0S_five_eq_sum_orthonormal
    {M : Type u} [TopologicalSpace M] [ChartedSpace MainE3 M] [IsManifold MainI3 ∞ M]
    [T2Space M]
    (g : SmoothRiemannianMetric MainI3 M) (x : M)
    (basis : Module.Basis (Fin 3) ℝ (TangentSpace MainI3 x))
    (horth : OrthonormalBasisAt (I := MainI3) g x basis)
    (T : Tensor0SSpace (𝕜 := ℝ) (I := MainI3) 5 x) :
    normSq0S (I := MainI3) g x 5 T =
      ∑ a : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        (T (Fin.cons (basis a) (vec4 (I := MainI3) (basis i) (basis j) (basis k) (basis l))))
          ^ 2 := by
  have hinv : MetricInverseInBasis (I := MainI3) g x basis
      (identityInvMetric (Idx := Fin 3)) := by
    intro u v
    have h := orthonormal_invBasis3 (I := MainI3) g basis horth u v
    simpa only [identityInvMetric, diagonalInvMetric, delta3] using h
  rw [normSq0S_identity_eq_sum_sq (I := MainI3) g x 5 basis hinv T]
  rw [sum_fin_succ (n := 4)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_fin_succ (n := 3)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_fin_succ (n := 2)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sum_fin_succ (n := 1)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sum_fin_succ (n := 0)]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Fintype.sum_unique]
  refine congrArg (· ^ 2) (congrArg T ?_)
  funext q; fin_cases q <;> rfl

private lemma normSq0S_six_eq_sum_orthonormal
    {M : Type u} [TopologicalSpace M] [ChartedSpace MainE3 M] [IsManifold MainI3 ∞ M]
    [T2Space M]
    (g : SmoothRiemannianMetric MainI3 M) (x : M)
    (basis : Module.Basis (Fin 3) ℝ (TangentSpace MainI3 x))
    (horth : OrthonormalBasisAt (I := MainI3) g x basis)
    (T : Tensor0SSpace (𝕜 := ℝ) (I := MainI3) 6 x) :
    normSq0S (I := MainI3) g x 6 T =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        (T (Fin.cons (basis a) (vec5 (I := MainI3) (basis b)
          (basis i) (basis j) (basis k) (basis l)))) ^ 2 := by
  have hinv : MetricInverseInBasis (I := MainI3) g x basis
      (identityInvMetric (Idx := Fin 3)) := by
    intro u v
    have h := orthonormal_invBasis3 (I := MainI3) g basis horth u v
    simpa only [identityInvMetric, diagonalInvMetric, delta3] using h
  rw [normSq0S_identity_eq_sum_sq (I := MainI3) g x 6 basis hinv T]
  rw [sum_fin_succ (n := 5)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_fin_succ (n := 4)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sum_fin_succ (n := 3)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_fin_succ (n := 2)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sum_fin_succ (n := 1)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sum_fin_succ (n := 0)]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Fintype.sum_unique]
  refine congrArg (· ^ 2) (congrArg T ?_)
  funext q; fin_cases q <;> rfl

private lemma normSq0S_three_eq_sum_orthonormal
    {M : Type u} [TopologicalSpace M] [ChartedSpace MainE3 M] [IsManifold MainI3 ∞ M]
    [T2Space M]
    (g : SmoothRiemannianMetric MainI3 M) (x : M)
    (basis : Module.Basis (Fin 3) ℝ (TangentSpace MainI3 x))
    (horth : OrthonormalBasisAt (I := MainI3) g x basis)
    (T : Tensor0SSpace (𝕜 := ℝ) (I := MainI3) 3 x) :
    normSq0S (I := MainI3) g x 3 T =
      ∑ a : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
        (T (vec3 (I := MainI3) (basis a) (basis i) (basis j))) ^ 2 := by
  have hinv : MetricInverseInBasis (I := MainI3) g x basis
      (identityInvMetric (Idx := Fin 3)) := by
    intro u v
    have h := orthonormal_invBasis3 (I := MainI3) g basis horth u v
    simpa only [identityInvMetric, diagonalInvMetric, delta3] using h
  rw [normSq0S_identity_eq_sum_sq (I := MainI3) g x 3 basis hinv T]
  rw [sum_fin_succ (n := 2)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_fin_succ (n := 1)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_fin_succ (n := 0)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fintype.sum_unique]
  refine congrArg (· ^ 2) (congrArg T ?_)
  funext q; fin_cases q <;> rfl

private lemma normSq0S_four_eq_sum_orthonormal
    {M : Type u} [TopologicalSpace M] [ChartedSpace MainE3 M] [IsManifold MainI3 ∞ M]
    [T2Space M]
    (g : SmoothRiemannianMetric MainI3 M) (x : M)
    (basis : Module.Basis (Fin 3) ℝ (TangentSpace MainI3 x))
    (horth : OrthonormalBasisAt (I := MainI3) g x basis)
    (T : Tensor0SSpace (𝕜 := ℝ) (I := MainI3) 4 x) :
    normSq0S (I := MainI3) g x 4 T =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
        (T (vec4 (I := MainI3) (basis a) (basis b) (basis i) (basis j))) ^ 2 := by
  have hinv : MetricInverseInBasis (I := MainI3) g x basis
      (identityInvMetric (Idx := Fin 3)) := by
    intro u v
    have h := orthonormal_invBasis3 (I := MainI3) g basis horth u v
    simpa only [identityInvMetric, diagonalInvMetric, delta3] using h
  rw [normSq0S_identity_eq_sum_sq (I := MainI3) g x 4 basis hinv T]
  rw [sum_fin_succ (n := 3)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_fin_succ (n := 2)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sum_fin_succ (n := 1)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_fin_succ (n := 0)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fintype.sum_unique]
  refine congrArg (· ^ 2) (congrArg T ?_)
  funext q; fin_cases q <;> rfl

/-- Pointwise 3D control of `|∇Rm|` and `|∇²Rm|` by `|∇Ric|` and `|∇²Ric|` (`Weyl = 0`),
eliminating `CurvDerivControlledByRicciDeriv`. Constant is `63`. -/
theorem curvDerivControlledByRicciDeriv_proved
    {M : Type u} [TopologicalSpace M] [ChartedSpace MainE3 M] [IsManifold MainI3 ∞ M]
    [IsManifold MainI3 1 M] [SigmaCompactSpace M] [T2Space M] [T3Space M]
    (g : SmoothRiemannianMetric MainI3 M) (x : M) :
    CheegerGromovCompactness.curvDerivNorm (I := MainI3) (M := M) 1 g x ≤
      63 * ricciGradNormG g x ∧
    CheegerGromovCompactness.curvDerivNorm (I := MainI3) (M := M) 2 g x ≤
      63 * ricciHessNormG g x := by
  classical
  have _ : IsManifold MainI3 2 M :=
    IsManifold.of_le (I := MainI3) (M := M) (n := (∞ : ℕ∞ω)) (by decide : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  obtain ⟨basis, horth⟩ := exists_orthonormalBasisAt g x (mainTangent_finrank x)
  have hinv : MetricInverseInBasis (I := MainI3) g x basis
      (identityInvMetric (Idx := Fin 3)) := by
    intro u v
    have h := orthonormal_invBasis3 (I := MainI3) g basis horth u v
    simpa only [identityInvMetric, diagonalInvMetric, delta3] using h
  constructor
  · -- First covariant derivative: `|∇Rm| ≤ 63 |∇Ric|`
    have hbid := levi_civita_bianchi_trace_identities (I := MainI3) (M := M) g basis
      (identityInvMetric (Idx := Fin 3)) hinv
    have hsymm := hbid.2.1
    have htrace := hbid.2.2
    let R1 : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ := fun a i j k l =>
      CheegerGromovCompactness.curvCovDeriv (I := MainI3) (M := M) g 1 x
        (Fin.cons (basis a) (vec4 (I := MainI3) (basis i) (basis j) (basis k) (basis l)))
    have hAlg1 (a : Fin 3) : AlgebraicCurvatureSymmetries3 (R1 a) := by
      constructor
      · intro i j k l
        have hs := hsymm.2.1 (basis a) (basis i) (basis j) (basis k) (basis l)
        have hv1 : vec5 (I := MainI3) (basis a) (basis j) (basis i) (basis k) (basis l) =
            Fin.cons (basis a) (vec4 (I := MainI3) (basis j) (basis i) (basis k) (basis l)) := by
          funext q; fin_cases q <;> rfl
        have hv2 : vec5 (I := MainI3) (basis a) (basis i) (basis j) (basis k) (basis l) =
            Fin.cons (basis a) (vec4 (I := MainI3) (basis i) (basis j) (basis k) (basis l)) := by
          funext q; fin_cases q <;> rfl
        rw [hv1, hv2] at hs
        exact hs
      · intro i j k l
        have hs := hsymm.1 (basis a) (basis i) (basis j) (basis l) (basis k)
        have hv1 : vec5 (I := MainI3) (basis a) (basis i) (basis j) (basis l) (basis k) =
            Fin.cons (basis a) (vec4 (I := MainI3) (basis i) (basis j) (basis l) (basis k)) := by
          funext q; fin_cases q <;> rfl
        have hv2 : vec5 (I := MainI3) (basis a) (basis i) (basis j) (basis k) (basis l) =
            Fin.cons (basis a) (vec4 (I := MainI3) (basis i) (basis j) (basis k) (basis l)) := by
          funext q; fin_cases q <;> rfl
        rw [hv1, hv2] at hs
        exact hs
      · intro i j k l
        have hs := hsymm.2.2 (basis a) (basis i) (basis j) (basis k) (basis l)
        have hv1 : vec5 (I := MainI3) (basis a) (basis k) (basis l) (basis i) (basis j) =
            Fin.cons (basis a) (vec4 (I := MainI3) (basis k) (basis l) (basis i) (basis j)) := by
          funext q; fin_cases q <;> rfl
        have hv2 : vec5 (I := MainI3) (basis a) (basis i) (basis j) (basis k) (basis l) =
            Fin.cons (basis a) (vec4 (I := MainI3) (basis i) (basis j) (basis k) (basis l)) := by
          funext q; fin_cases q <;> rfl
        rw [hv1, hv2] at hs
        exact hs.symm
    have hRic1 (a i k : Fin 3) :
        standardRicci3 (R1 a) i k =
          - metricNablaRic (I := MainI3) (M := M) g x
            (vec3 (I := MainI3) (basis a) (basis i) (basis k)) := by
      have ht := htrace (basis a) (basis i) (basis k)
      change metricNablaRic (I := MainI3) (M := M) g x
          (vec3 (I := MainI3) (basis a) (basis i) (basis k)) =
        ∑ u : Fin 3, ∑ v : Fin 3,
          identityInvMetric (Idx := Fin 3) u v *
            CheegerGromovCompactness.curvCovDeriv (I := MainI3) (M := M) g 1 x
              (vec5 (I := MainI3) (basis a) (basis u) (basis i) (basis k) (basis v)) at ht
      have hdiag : (∑ u : Fin 3, ∑ v : Fin 3,
            identityInvMetric (Idx := Fin 3) u v *
              CheegerGromovCompactness.curvCovDeriv (I := MainI3) (M := M) g 1 x
                (vec5 (I := MainI3) (basis a) (basis u) (basis i) (basis k) (basis v))) =
          -(R1 a 0 i 0 k + R1 a 1 i 1 k + R1 a 2 i 2 k) := by
        have hterm (u : Fin 3) :
            CheegerGromovCompactness.curvCovDeriv (I := MainI3) (M := M) g 1 x
                (vec5 (I := MainI3) (basis a) (basis u) (basis i) (basis k) (basis u)) =
              -R1 a u i u k := by
          have hv : vec5 (I := MainI3) (basis a) (basis u) (basis i) (basis k) (basis u) =
              Fin.cons (basis a) (vec4 (I := MainI3) (basis u) (basis i) (basis k) (basis u)) := by
            funext q; fin_cases q <;> rfl
          rw [hv]
          exact (hAlg1 a).anti_last u i u k
        simp only [identityInvMetric, diagonalInvMetric]
        rw [Fin.sum_univ_three]
        simp [hterm]
        ring
      rw [hdiag] at ht
      unfold standardRicci3
      linarith
    have hpiece (a : Fin 3) :
        (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, (R1 a i j k l) ^ 2) ≤
          63 ^ 2 * ∑ i : Fin 3, ∑ k : Fin 3,
            (metricNablaRic (I := MainI3) (M := M) g x
              (vec3 (I := MainI3) (basis a) (basis i) (basis k))) ^ 2 := by
      have hnb := norm_rm_le_ricci_of_finrank_three (hAlg1 a)
      have hsq := sq_le_sq₀ (Real.sqrt_nonneg _)
        (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) |>.mpr hnb
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
      refine hsq.trans_eq ?_
      congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      rw [hRic1 a i k, neg_sq]
    have hsum :
        normSq0S (I := MainI3) g x 5
            (CheegerGromovCompactness.curvCovDeriv (I := MainI3) (M := M) g 1 x) ≤
          63 ^ 2 * normSq0S (I := MainI3) g x 3 (metricNablaRic (I := MainI3) (M := M) g x) := by
      rw [normSq0S_five_eq_sum_orthonormal g x basis horth,
        normSq0S_three_eq_sum_orthonormal g x basis horth, Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ => hpiece a
    unfold CheegerGromovCompactness.curvDerivNorm CheegerGromovCompactness.curvDerivNormSq
      ricciGradNormG
    calc Real.sqrt (normSq0S (I := MainI3) g x (1 + 4)
            (CheegerGromovCompactness.curvCovDeriv (I := MainI3) (M := M) g 1 x))
        ≤ Real.sqrt (63 ^ 2 *
            normSq0S (I := MainI3) g x 3 (metricNablaRic (I := MainI3) (M := M) g x)) :=
          Real.sqrt_le_sqrt hsum
      _ = 63 * Real.sqrt
          (normSq0S (I := MainI3) g x 3 (metricNablaRic (I := MainI3) (M := M) g x)) := by
          rw [Real.sqrt_mul (sq_nonneg 63), Real.sqrt_sq (by norm_num)]
  · -- Second covariant derivative: `|∇²Rm| ≤ 63 |∇²Ric|`
    have hsymm := levi_civita_second_covariant_riemann_symmetries (I := MainI3) (M := M) g (x := x)
    let R2 : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ := fun a b i j k l =>
      CheegerGromovCompactness.curvCovDeriv (I := MainI3) (M := M) g 2 x
        (Fin.cons (basis a) (vec5 (I := MainI3) (basis b)
          (basis i) (basis j) (basis k) (basis l)))
    have hAlg2 (a b : Fin 3) : AlgebraicCurvatureSymmetries3 (R2 a b) := by
      constructor
      · intro i j k l
        exact hsymm.2.1 (basis a) (basis b) (basis i) (basis j) (basis k) (basis l)
      · intro i j k l
        exact hsymm.1 (basis a) (basis b) (basis i) (basis j) (basis l) (basis k)
      · intro i j k l
        exact (hsymm.2.2 (basis a) (basis b) (basis i) (basis j) (basis k) (basis l)).symm
    have hRic2 (a b i k : Fin 3) :
        standardRicci3 (R2 a b) i k =
          - metricNabla2Ric (I := MainI3) (M := M) g x
            (vec4 (I := MainI3) (basis a) (basis b) (basis i) (basis k)) := by
      have ht := levi_civita_second_covariant_ricci_eq_riemann_trace (I := MainI3) (M := M) g
        basis (identityInvMetric (Idx := Fin 3)) hinv (basis a) (basis b) (basis i) (basis k)
      change metricNabla2Ric (I := MainI3) (M := M) g x
          (vec4 (I := MainI3) (basis a) (basis b) (basis i) (basis k)) =
        ∑ u : Fin 3, ∑ v : Fin 3,
          identityInvMetric (Idx := Fin 3) u v *
            CheegerGromovCompactness.curvCovDeriv (I := MainI3) (M := M) g 2 x
              (Fin.cons (basis a) (vec5 (I := MainI3) (basis b)
                (basis u) (basis i) (basis k) (basis v))) at ht
      have hdiag : (∑ u : Fin 3, ∑ v : Fin 3,
            identityInvMetric (Idx := Fin 3) u v *
              CheegerGromovCompactness.curvCovDeriv (I := MainI3) (M := M) g 2 x
                (Fin.cons (basis a) (vec5 (I := MainI3) (basis b)
                  (basis u) (basis i) (basis k) (basis v)))) =
          -(R2 a b 0 i 0 k + R2 a b 1 i 1 k + R2 a b 2 i 2 k) := by
        have hterm (u : Fin 3) :
            CheegerGromovCompactness.curvCovDeriv (I := MainI3) (M := M) g 2 x
                (Fin.cons (basis a) (vec5 (I := MainI3) (basis b)
                  (basis u) (basis i) (basis k) (basis u))) =
              -R2 a b u i u k :=
          (hAlg2 a b).anti_last u i u k
        simp only [identityInvMetric, diagonalInvMetric]
        rw [Fin.sum_univ_three]
        simp [hterm]
        ring
      rw [hdiag] at ht
      unfold standardRicci3
      linarith
    have hpiece (a b : Fin 3) :
        (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, (R2 a b i j k l) ^ 2) ≤
          63 ^ 2 * ∑ i : Fin 3, ∑ k : Fin 3,
            (metricNabla2Ric (I := MainI3) (M := M) g x
              (vec4 (I := MainI3) (basis a) (basis b) (basis i) (basis k))) ^ 2 := by
      have hnb := norm_rm_le_ricci_of_finrank_three (hAlg2 a b)
      have hsq := sq_le_sq₀ (Real.sqrt_nonneg _)
        (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) |>.mpr hnb
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
      refine hsq.trans_eq ?_
      congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      rw [hRic2 a b i k, neg_sq]
    have hsum :
        normSq0S (I := MainI3) g x 6
            (CheegerGromovCompactness.curvCovDeriv (I := MainI3) (M := M) g 2 x) ≤
          63 ^ 2 * normSq0S (I := MainI3) g x 4 (metricNabla2Ric (I := MainI3) (M := M) g x) := by
      rw [normSq0S_six_eq_sum_orthonormal g x basis horth,
        normSq0S_four_eq_sum_orthonormal g x basis horth, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun b _ => hpiece a b
    unfold CheegerGromovCompactness.curvDerivNorm CheegerGromovCompactness.curvDerivNormSq
      ricciHessNormG
    calc Real.sqrt (normSq0S (I := MainI3) g x (2 + 4)
            (CheegerGromovCompactness.curvCovDeriv (I := MainI3) (M := M) g 2 x))
        ≤ Real.sqrt (63 ^ 2 *
            normSq0S (I := MainI3) g x 4 (metricNabla2Ric (I := MainI3) (M := M) g x)) :=
          Real.sqrt_le_sqrt hsum
      _ = 63 * Real.sqrt
          (normSq0S (I := MainI3) g x 4 (metricNabla2Ric (I := MainI3) (M := M) g x)) := by
          rw [Real.sqrt_mul (sq_nonneg 63), Real.sqrt_sq (by norm_num)]

end ThreeDimCurvatureBounds

section DensityAndTangentElimination

/-- `SmoothConvergesOn` on `[0, 1) × M` implies uniform convergence of `y ↦ K (x i) (t i) y s`
to `terminalKernelDensity z s y` on `M` for each fixed `s ∈ [0, 1)`. -/
theorem tendsto_uniform_of_smoothConvergesOn
    {M : Type u} [TopologicalSpace M] [ChartedSpace MainE3 M] [IsManifold MainI3 ∞ M]
    [CompactSpace M] [T2Space M]
    {U : Set (ℝ × M)} {f : ℕ → ℝ × M → ℝ} {flim : ℝ × M → ℝ}
    (hsm : SmoothConvergesOn (I' := 𝓘(ℝ, ℝ).prod MainI3) U f flim)
    {s : ℝ} (hs : ∀ y : M, (s, y) ∈ U) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ y : M, |f i (s, y) - flim (s, y)| ≤ ε := by
  classical
  intro ε hε
  let Iprod := 𝓘(ℝ, ℝ).prod MainI3
  have hcover_pt : ∀ y : M, ∃ (K : Set (ℝ × MainE3)),
      IsCompact K ∧ extChartAt Iprod (s, y) (s, y) ∈ interior K ∧
        K ⊆ (extChartAt Iprod (s, y)).target := by
    intro y
    have hopen := isOpen_extChartAt_target (I := Iprod) (s, y)
    have hmem := mem_extChartAt_target (I := Iprod) (s, y)
    obtain ⟨L, hLc, hLi, hLs⟩ := exists_compact_between isCompact_singleton hopen
      (Set.singleton_subset_iff.mpr hmem)
    exact ⟨L, hLc, hLi (Set.mem_singleton _), hLs⟩
  choose Ky hKy_comp hKy_int hKy_sub using hcover_pt
  let Wy : M → Set M := fun y =>
    (fun w => (s, w)) ⁻¹' ((extChartAt Iprod (s, y)).source ∩
      (extChartAt Iprod (s, y)) ⁻¹' interior (Ky y))
  have hWy_open : ∀ y : M, IsOpen (Wy y) := fun y => by
    refine Continuous.isOpen_preimage (continuous_const.prodMk continuous_id) _ ?_
    exact (continuousOn_extChartAt (I := Iprod) (s, y)).isOpen_inter_preimage
      (isOpen_extChartAt_source (I := Iprod) (s, y)) isOpen_interior
  have hWy_mem : ∀ y : M, y ∈ Wy y := fun y =>
    ⟨mem_extChartAt_source (I := Iprod) (s, y), hKy_int y⟩
  have hVy_pt : ∀ y : M, ∃ V : Set M, IsOpen V ∧ y ∈ V ∧ closure V ⊆ Wy y := by
    intro y
    obtain ⟨K0, hK0m, hK0s⟩ := (compact_basis_nhds y).mem_iff.mp ((hWy_open y).mem_nhds (hWy_mem y))
    exact ⟨interior K0, isOpen_interior, mem_interior_iff_mem_nhds.mpr hK0m.1,
      (hK0m.2.isClosed.closure_subset_iff.mpr interior_subset).trans hK0s⟩
  choose Vy hVy_open hVy_mem hVy_sub using hVy_pt
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover Vy hVy_open
    fun y _ => Set.mem_iUnion.mpr ⟨y, hVy_mem y⟩
  have h_one : ∀ y : M, ∀ᶠ i in atTop, ∀ w ∈ Vy y, |f i (s, w) - flim (s, w)| ≤ ε := by
    intro y
    have hmc := hsm (s, y) (hs y) (Ky y) (hKy_comp y) (hKy_sub y) (hKy_int y)
    let K_M : Set (ℝ × M) := {s} ×ˢ closure (Vy y)
    have hKM_comp : IsCompact K_M := isCompact_singleton.prod isClosed_closure.isCompact
    have hKM_src : K_M ⊆ (extChartAt Iprod (s, y)).source := by
      rintro ⟨u, w⟩ ⟨hu, hw⟩
      have hus : u = s := hu
      subst hus
      exact (hVy_sub y hw).1
    let KE : Set (ℝ × MainE3) := extChartAt Iprod (s, y) '' K_M
    have hKE_comp : IsCompact KE :=
      hKM_comp.image_of_continuousOn ((continuousOn_extChartAt (I := Iprod) (s, y)).mono hKM_src)
    have hKE_sub : KE ⊆ Ky y ∩ (extChartAt Iprod (s, y)) '' U := by
      rintro z ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
      have hus : u = s := hu
      rw [hus] at hw ⊢
      exact ⟨interior_subset (hVy_sub y hw).2, ⟨(s, w), hs w, rfl⟩⟩
    obtain ⟨k0, hk0⟩ := hmc KE hKE_comp hKE_sub 0 ε hε
    rw [eventually_atTop]
    refine ⟨k0, fun i hi w hw => ?_⟩
    have hw_cl : (s, w) ∈ K_M := ⟨Set.mem_singleton s, subset_closure hw⟩
    have hz_mem : extChartAt Iprod (s, y) (s, w) ∈ KE := ⟨(s, w), hw_cl, rfl⟩
    have hbound := hk0 i hi 0 le_rfl (extChartAt Iprod (s, y) (s, w)) hz_mem
    have hnorm : CheegerGromovCompactness.mapDerivNorm 0
        (fun z => f i ((extChartAt Iprod (s, y)).symm z))
        (fun z => flim ((extChartAt Iprod (s, y)).symm z))
        (extChartAt Iprod (s, y) (s, w)) = |f i (s, w) - flim (s, w)| := by
      unfold CheegerGromovCompactness.mapDerivNorm
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      dsimp only
      rw [(extChartAt Iprod (s, y)).left_inv (hKM_src hw_cl)]
    rwa [hnorm] at hbound
  have hall : ∀ᶠ i in atTop, ∀ y ∈ t, ∀ w ∈ Vy y, |f i (s, w) - flim (s, w)| ≤ ε :=
    t.eventually_all.mpr fun y _ => h_one y
  refine hall.mono fun i hi w => ?_
  obtain ⟨y, hy_t, hw_V⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ w))
  exact hi y hy_t w hw_V

/-- Derives `RegularPolesConvergeTo`, `PoleKernelLimit`, and spacetime convergence
`Tendsto (Sum.inl ...) (𝓝 (Sum.inr z))` unconditionally from `(a₁)`'s `HasSmoothDensity` and
`densityConvergesOnSpacetime`. -/
theorem poleLimits_of_densityConvergesOnSpacetime
    {M : Type u} [TopologicalSpace M] [ChartedSpace MainE3 M] [IsManifold MainI3 ∞ M]
    [IsManifold MainI3 1 M] [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] [T2Space M]
    {S : SolutionOn (I := MainI3) (M := M) (RealTimeInterval.closedOpen 0 1 one_pos)}
    {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel S K}
    (hclosed : IsClosedRicciFlowHeatKernel (S := S) (K := K))
    {x : ℕ → M} {t : ℕ → ℝ} (ht : ∀ i, t i ∈ Set.Ico (0 : ℝ) 1)
    (ht_lim : Tendsto t atTop (𝓝 1))
    (hz_sm : HasSmoothDensity (S := S) (K := K) z)
    (hz_conv : densityConvergesOnSpacetime (S := S) (K := K) x t z) :
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    RegularPolesConvergeTo (S := S) (K := K) (T := 1) (hT := one_pos) hclosed x t z ∧
    PoleKernelLimit (S := S) (K := K) z x t ∧
    Tendsto (fun i : ℕ => Sum.inl (x i, (⟨t i, ht i⟩ : Set.Ico (0 : ℝ) 1)))
      atTop (𝓝 (Sum.inr z)) := by
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  have hpole : PoleKernelLimit (S := S) (K := K) z x t := fun _ _ => hz_conv
  have hreg : RegularPolesConvergeTo (S := S) (K := K) (T := 1) (hT := one_pos) hclosed x t z := by
    refine ⟨ht, ht_lim, fun s hs u => ?_⟩
    let _ : IsFiniteMeasure (riemannianVolumeMeasure (I := MainI3) (M := M) (S.base.metric s)) :=
      riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (S.base.metric s)
    have hz_at : HasSmoothDensityAt (S := S) (K := K) z s := hz_sm s hs
    let ρ := terminalKernelDensity (S := S) (K := K) z s
    have hρ_cd : ContMDiff MainI3 𝓘(ℝ, ℝ) ∞ ρ := terminalKernelDensity_contMDiff z hz_at
    have hρ_nn : ∀ y : M, 0 ≤ ρ y := fun y => (terminalKernelDensity_pos z hz_at y).le
    have hz_eq : (z.measureVal s : Measure M) =
        (riemannianVolumeMeasure (I := MainI3) (M := M) (S.base.metric s)).withDensity
          (fun y => ENNReal.ofReal (ρ y)) :=
      terminalKernelDensity_measure_eq z hz_at
    have hRHS : ∫ y, u y ∂(z.measureVal s : Measure M) =
        ∫ y, u y * ρ y ∂riemannianVolumeMeasure (I := MainI3) (M := M) (S.base.metric s) := by
      rw [hz_eq]
      have hρ_meas : Measurable (fun y => ENNReal.ofReal (ρ y)) :=
        ENNReal.measurable_ofReal.comp hρ_cd.continuous.measurable
      rw [integral_withDensity_eq_integral_toReal_smul₀ hρ_meas.aemeasurable]
      · refine integral_congr_ae (ae_of_all _ fun y => ?_)
        dsimp only
        rw [ENNReal.toReal_ofReal (hρ_nn y), smul_eq_mul, mul_comm]
      · exact ae_of_all _ fun y => ENNReal.ofReal_lt_top
    have hLHS_ev : ∀ᶠ i in atTop,
        ∫ y, u y ∂conjHeatKernelMeasure (S := S) (K := K) (x i) (t i) s =
          ∫ y, u y * K (x i) (t i) y s
            ∂riemannianVolumeMeasure (I := MainI3) (M := M) (S.base.metric s) := by
      filter_upwards [(tendsto_order.1 ht_lim).1 s hs.2] with i hi
      rw [conjHeatKernelMeasure_of_lt S K (x i) hi]
      have hK_cont : Continuous (fun y => K (x i) (t i) y s) :=
        continuousOn_univ.mp ((hclosed.2.2.2.1.jointCont_right (x i) (t i) (ht i)).comp
          (continuous_const.prodMk continuous_id).continuousOn
          fun _ _ => ⟨⟨hs, hi⟩, Set.mem_univ _⟩)
      have hK_nn : ∀ y : M, 0 ≤ K (x i) (t i) y s := fun y =>
        (hclosed.2.2.2.2.1 (x i) (t i) (ht i) y s hs hi).le
      have hK_meas : Measurable (fun y => ENNReal.ofReal (K (x i) (t i) y s)) :=
        ENNReal.measurable_ofReal.comp hK_cont.measurable
      rw [integral_withDensity_eq_integral_toReal_smul₀ hK_meas.aemeasurable]
      · refine integral_congr_ae (ae_of_all _ fun y => ?_)
        dsimp only
        rw [ENNReal.toReal_ofReal (hK_nn y), smul_eq_mul, mul_comm]
      · exact ae_of_all _ fun y => ENNReal.ofReal_lt_top
    have htend_int : Tendsto
        (fun i => ∫ y, u y * K (x i) (t i) y s
          ∂riemannianVolumeMeasure (I := MainI3) (M := M) (S.base.metric s))
        atTop
        (𝓝 (∫ y, u y * ρ y
          ∂riemannianVolumeMeasure (I := MainI3) (M := M) (S.base.metric s))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let Mv : ℝ :=
        (riemannianVolumeMeasure (I := MainI3) (M := M) (S.base.metric s) Set.univ).toReal
      have hMv_nn : 0 ≤ Mv := ENNReal.toReal_nonneg
      let Cu : ℝ := ‖u‖
      have hCu_nn : 0 ≤ Cu := norm_nonneg u
      let δ : ℝ := ε / ((Cu + 1) * (Mv + 1))
      have hδ_pos : 0 < δ := by positivity
      have hunif := tendsto_uniform_of_smoothConvergesOn
        (U := (RealTimeInterval.closedOpen 0 1 one_pos).carrier ×ˢ Set.univ)
        (f := fun i p => K (x i) (t i) p.2 p.1)
        (flim := fun p => terminalKernelDensity z p.1 p.2)
        hz_conv (fun y => ⟨by simpa only [RealTimeInterval.closedOpen] using hs, Set.mem_univ y⟩)
        δ hδ_pos
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hunif.and ((tendsto_order.1 ht_lim).1 s hs.2))
      refine ⟨N, fun i hi => ?_⟩
      obtain ⟨hbd, hsti⟩ := hN i hi
      have hKi_cont : Continuous (fun y => K (x i) (t i) y s) :=
        continuousOn_univ.mp ((hclosed.2.2.2.1.jointCont_right (x i) (t i) (ht i)).comp
          (continuous_const.prodMk continuous_id).continuousOn
          fun _ _ => ⟨⟨hs, hsti⟩, Set.mem_univ _⟩)
      have hi1 : Integrable (fun y => u y * K (x i) (t i) y s)
          (riemannianVolumeMeasure (I := MainI3) (M := M) (S.base.metric s)) :=
        (u.continuous.mul hKi_cont).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable (fun y => u y * ρ y)
          (riemannianVolumeMeasure (I := MainI3) (M := M) (S.base.metric s)) :=
        (u.continuous.mul hρ_cd.continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hsub_le : ∫ y, ‖u y * K (x i) (t i) y s - u y * ρ y‖
            ∂riemannianVolumeMeasure (I := MainI3) (M := M) (S.base.metric s) ≤
          (Cu * δ) * Mv := by
        calc ∫ y, ‖u y * K (x i) (t i) y s - u y * ρ y‖
              ∂riemannianVolumeMeasure (I := MainI3) (M := M) (S.base.metric s)
            ≤ ∫ _y, (Cu * δ)
                ∂riemannianVolumeMeasure (I := MainI3) (M := M) (S.base.metric s) := by
              refine integral_mono (hi1.sub hi2).norm (integrable_const _) fun y => ?_
              have hsub : u y * K (x i) (t i) y s - u y * ρ y =
                  u y * (K (x i) (t i) y s - ρ y) := by ring
              rw [hsub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
              exact mul_le_mul (u.norm_coe_le_norm y) (hbd y) (abs_nonneg _) hCu_nn
          _ = (Cu * δ) * Mv := by simp [Mv, Measure.real_def, smul_eq_mul, mul_comm]
      have h_lt : (Cu * δ) * Mv < ε := by
        dsimp [δ]
        have hden : (0 : ℝ) < (Cu + 1) * (Mv + 1) := by positivity
        calc (Cu * (ε / ((Cu + 1) * (Mv + 1)))) * Mv
            = ε * ((Cu * Mv) / ((Cu + 1) * (Mv + 1))) := by ring
          _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one hden).mpr (by nlinarith)) hε
          _ = ε := mul_one ε
      rw [Real.dist_eq, ← integral_sub hi1 hi2]
      exact (norm_integral_le_integral_norm _).trans_lt (hsub_le.trans_lt h_lt)
    rw [hRHS]
    exact htend_int.congr' (hLHS_ev.mono fun i hi => hi.symm)
  have hterm : Tendsto (fun i : ℕ => Sum.inl (x i, (⟨t i, ht i⟩ : Set.Ico (0 : ℝ) 1)))
      atTop (𝓝 (Sum.inr z)) := by
    rw [SpacetimeWithTerminalKernels.tendsto_regular_to_terminal_iff_of_closed hclosed z x t ht]
    refine ⟨ht_lim, fun s hs => ?_⟩
    rw [MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro u
    have hev : ∀ᶠ i in atTop,
        ∫ y, (u : M → ℝ) y ∂((⟨conjHeatKernelMeasure S K (x i) (t i) s,
            SpacetimeWithTerminalKernels.closedProb hclosed (x i) (t i) s
              (ht i) hs⟩ : ProbabilityMeasure M) : Measure M) =
          ∫ y, (u : M → ℝ) y ∂conjHeatKernelMeasure (S := S) (K := K) (x i) (t i) s := by
      filter_upwards with i
      rfl
    have hweak := hreg.2.2 s hs u
    have hmv : z.measureVal s = z.measure ⟨s, hs⟩ := by
      unfold TerminalKernel.measureVal
      split_ifs
      rfl
    rw [hmv] at hweak
    exact hweak.congr' (hev.mono fun i hi => hi.symm)
  exact ⟨hreg, hpole, hterm⟩

/-- Derives `SlowBranch.HasCylindricalTangent` from `prop:br-qualitative-entry`'s
`IsStandardWeightedCylinderPair` and `EveryScaleHasCylindricalSubsequence`. -/
theorem hasCylindricalTangent_of_everyScale
    {M : Type u} [TopologicalSpace M] [ChartedSpace MainE3 M] [IsManifold MainI3 ∞ M]
    [IsManifold MainI3 1 M] [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] [T2Space M]
    {g0 : SmoothRiemannianMetric MainI3 M}
    (F : FlowTo (I := MainI3) (M := M) g0 1) (K : M → ℝ → M → ℝ → ℝ)
    (z : TerminalKernel F.S K)
    (kindQ : CylinderKind) (Q : MetricFlowPair.{u})
    (hQ : IsStandardWeightedCylinderPair kindQ Q)
    (hEvery : EveryScaleHasCylindricalSubsequence (S := F.S) (K := K) (T := 1) z kindQ Q) :
    HasCylindricalTangent F K z := by
  let τseq : ℕ → ℝ := fun n => (1 : ℝ) / ((n : ℝ) + 2)
  have hτ : ∀ n, 0 < τseq n ∧ τseq n < 1 := fun n => by
    dsimp [τseq]
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]
    linarith
  have htend_τ : Tendsto τseq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨φ, P_seq, P_lim, C, hφ_mono, hres, hPI, hPXI, hFconv, hIso, _⟩ :=
    hEvery τseq hτ htend_τ
  refine ⟨kindQ.toCylinderQuotient, ?_⟩
  change Sec05RestHasCylindricalTangent (S := F.S) (K := K) (T := 1) (hT := F.time_pos) z
    kindQ.toCylinderQuotient.toCylinderKind
  rw [CylinderKind.toCylinderQuotient_toCylinderKind]
  refine ⟨Q, hQ, P_lim, ⟨hPI, hPXI, fun k => (τseq (φ k))⁻¹,
    fun k => inv_pos.mpr (hτ (φ k)).1, fun k => P_seq (φ k), ?_, hres, C, hFconv⟩, hIso⟩
  have hlam : (fun k => (τseq (φ k))⁻¹) = fun k => (φ k : ℝ) + 2 := by
    funext k
    dsimp [τseq]
    rw [one_div, inv_inv]
  rw [hlam]
  exact (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds

end DensityAndTangentElimination

section TopologicalCountabilityElimination

/-- Embeds `SymmTensor02Field MainI3 M` linearly into `SmoothCcTensor g₀ 0 2` on compact `M`. -/
private def symmTensorCcTensor
    {M : Type u} [TopologicalSpace M] [ChartedSpace MainE3 M] [IsManifold MainI3 ∞ M]
    [IsManifold MainI3 1 M] [SigmaCompactSpace M] [T2Space M] [CompactSpace M]
    (g₀ : SmoothRiemannianMetric MainI3 M) (A : SymmTensor02Field MainI3 M) :
    DifferentialGeometry.Integral.L2.SmoothCcTensor g₀ 0 2 where
  toSection :=
    DifferentialGeometry.MixedSection.fromMultilinearSection (𝕜 := ℝ) (F := MainE3) (IB := MainI3)
      (E := (TangentSpace MainI3 : M → Type _)) ∞ A.toTensor0SField
  hasCompactSupport := HasCompactSupport.of_compactSpace _

private lemma symmTensorCcTensor_add
    {M : Type u} [TopologicalSpace M] [ChartedSpace MainE3 M] [IsManifold MainI3 ∞ M]
    [IsManifold MainI3 1 M] [SigmaCompactSpace M] [T2Space M] [CompactSpace M]
    (g₀ : SmoothRiemannianMetric MainI3 M) (A B : SymmTensor02Field MainI3 M) :
    symmTensorCcTensor g₀ (A + B) = symmTensorCcTensor g₀ A + symmTensorCcTensor g₀ B := by
  let _ := Tensor0SBundle.tensor0SBundleTopology (𝕜 := ℝ) (E := MainE3) (H := MainE3)
    (I := MainI3) (M := M) 2
  apply DifferentialGeometry.Integral.L2.SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro (c : Bundle.continuousMultilinearMap ℝ 0 MainE3 (TangentSpace MainI3) x)
  change ((DifferentialGeometry.MixedSection.eval₀ (𝕜 := ℝ) (F := MainE3)
      (E := (TangentSpace MainI3 : M → Type _)) x).smulRight
      (A.toTensor0SField x + B.toTensor0SField x)) c =
    ((DifferentialGeometry.MixedSection.eval₀ (𝕜 := ℝ) (F := MainE3)
      (E := (TangentSpace MainI3 : M → Type _)) x).smulRight (A.toTensor0SField x)) c +
    ((DifferentialGeometry.MixedSection.eval₀ (𝕜 := ℝ) (F := MainE3)
      (E := (TangentSpace MainI3 : M → Type _)) x).smulRight (B.toTensor0SField x)) c
  rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smulRight_apply, smul_add]

private lemma symmTensorCcTensor_smul
    {M : Type u} [TopologicalSpace M] [ChartedSpace MainE3 M] [IsManifold MainI3 ∞ M]
    [IsManifold MainI3 1 M] [SigmaCompactSpace M] [T2Space M] [CompactSpace M]
    (g₀ : SmoothRiemannianMetric MainI3 M) (c : ℝ) (A : SymmTensor02Field MainI3 M) :
    symmTensorCcTensor g₀ (c • A) = c • symmTensorCcTensor g₀ A := by
  let _ := Tensor0SBundle.tensor0SBundleTopology (𝕜 := ℝ) (E := MainE3) (H := MainE3)
    (I := MainI3) (M := M) 2
  apply DifferentialGeometry.Integral.L2.SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro (u : Bundle.continuousMultilinearMap ℝ 0 MainE3 (TangentSpace MainI3) x)
  change ((DifferentialGeometry.MixedSection.eval₀ (𝕜 := ℝ) (F := MainE3)
      (E := (TangentSpace MainI3 : M → Type _)) x).smulRight (c • A.toTensor0SField x)) u =
    c • ((DifferentialGeometry.MixedSection.eval₀ (𝕜 := ℝ) (F := MainE3)
      (E := (TangentSpace MainI3 : M → Type _)) x).smulRight (A.toTensor0SField x)) u
  rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply, smul_comm]

private lemma iterCovGrad_unit_eq_iterCov_symmTensor
    {M : Type u} [TopologicalSpace M] [ChartedSpace MainE3 M] [IsManifold MainI3 ∞ M]
    [IsManifold MainI3 1 M] [SigmaCompactSpace M] [T2Space M] [CompactSpace M]
    (g₀ : SmoothRiemannianMetric MainI3 M) (A : SymmTensor02Field MainI3 M) (j : ℕ) :
    (fun x : M => (show Tensor0SSpace 0 MainI3 x →L[ℝ] Tensor0SSpace (2 + j) MainI3 x from
        (iteratedCovGrad (I := MainI3) g₀ 0 2 j (symmTensorCcTensor g₀ A)).toSection x)
        (unitZeroSec (I := MainI3) (M := M) x)) =
      (fun x : M => CheegerGromovCompactness.iterCov (I := MainI3) g₀ 2
        A.toTensor0SField j x) := by
  induction j with
  | zero =>
    funext x
    change (symmTensorCcTensor g₀ A).toSection x (unitZeroSec (I := MainI3) (M := M) x) =
      A.toTensor0SField x
    unfold symmTensorCcTensor DifferentialGeometry.MixedSection.fromMultilinearSection
    change (DifferentialGeometry.MixedSection.eval₀ (𝕜 := ℝ) (F := MainE3)
        (E := (TangentSpace MainI3 : M → Type _)) x).smulRight (A.toTensor0SField x)
        (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => TangentSpace MainI3 x) 1) =
      A.toTensor0SField x
    rw [ContinuousLinearMap.smulRight_apply, DifferentialGeometry.MixedSection.eval₀_apply,
      ContinuousMultilinearMap.constOfIsEmpty_apply, one_smul]
  | succ j ih =>
    funext x
    set Tj := iteratedCovGrad (I := MainI3) g₀ 0 2 j (symmTensorCcTensor g₀ A)
    change (show Tensor0SSpace 0 MainI3 x →L[ℝ] Tensor0SSpace ((2 + j) + 1) MainI3 x from
        (covGrad (I := MainI3) (M := M) g₀ 0 (2 + j) Tj).toSection x)
        (unitZeroSec (I := MainI3) (M := M) x) =
      CheegerGromovCompactness.iterCov (I := MainI3) g₀ 2 A.toTensor0SField (j + 1) x
    apply Tensor0SBundle.tensor0SSpace_ext (I := MainI3) (2 + j + 1) x
    intro v
    change Tensor0SSpace.eval
        ((show Tensor0SSpace 0 MainI3 x →L[ℝ] Tensor0SSpace ((2 + j) + 1) MainI3 x from
          (covGrad (I := MainI3) (M := M) g₀ 0 (2 + j) Tj).toSection x)
          (unitZeroSec (I := MainI3) (M := M) x)) v =
      Tensor0SSpace.eval
        (CheegerGromovCompactness.iterCov (I := MainI3) g₀ 2 A.toTensor0SField (j + 1) x) v
    obtain ⟨X, hXx⟩ := ContMDiffSection.exists_eq_at (I := MainI3) (n := (⊤ : ℕ∞))
      (F := MainE3) (V := (TangentSpace MainI3 : M → Type _)) x (v 0)
    have hcons : v = Fin.cons (v 0) (Matrix.vecTail v) := by
      funext i
      refine Fin.cases (by simp) (fun _ => by simp [Matrix.vecTail]) i
    rw [covGrad_apply_unit_eval (I := MainI3) (M := M) g₀ (2 + j) Tj x v]
    rw [tensorCovDerivAt_def (I := MainI3) (M := M) g₀ 0 (2 + j) Tj x
      (tangentSpaceModelContinuousLinearEquiv (I := MainI3) x (v 0)),
      ContinuousLinearEquiv.symm_apply_apply]
    rw [covDeriv_unit_eval_eq (I := MainI3) (M := M) g₀ (2 + j) Tj.toSection x (v 0)]
    rw [ih, ← hXx]
    rw [← nabla0SFun_eq_tensor0SCovariantDerivative (I := MainI3) g₀ (2 + j) X
      (CheegerGromovCompactness.iterCov (I := MainI3) g₀ 2 A.toTensor0SField j) x]
    rw [CheegerGromovCompactness.iterCov_succ, CheegerGromovCompactness.covStep_apply]
    have hcons2 : v = Fin.cons (X x) (Matrix.vecTail v) := by rw [hXx]; exact hcons
    conv_rhs => rw [hcons2]
    rw [totalNabla0SFun_eval_section (𝕜 := ℝ) (E := MainE3) (H := MainE3) (I := MainI3) (M := M)
      (2 + j) (leviCivitaConnection (I := MainI3) g₀) X
      (CheegerGromovCompactness.iterCov (I := MainI3) g₀ 2 A.toTensor0SField j) x
      (Matrix.vecTail v)]

private lemma riemannianFiberNormSq_iteratedCovGrad_eq_tensor02CovDerivNormWith
    {M : Type u} [TopologicalSpace M] [ChartedSpace MainE3 M] [IsManifold MainI3 ∞ M]
    [IsManifold MainI3 1 M] [SigmaCompactSpace M] [T2Space M] [CompactSpace M]
    (g₀ : SmoothRiemannianMetric MainI3 M) (A : SymmTensor02Field MainI3 M) (j : ℕ) (x : M) :
    Real.sqrt (DifferentialGeometry.TensorMetric.riemannianFiberNormSq (I := MainI3) (M := M)
        g₀ 0 (2 + j) x
        ((iteratedCovGrad (I := MainI3) g₀ 0 2 j (symmTensorCcTensor g₀ A)).toSection x)) =
      CheegerGromovCompactness.tensor02CovDerivNormWith (I := MainI3) j A.toTensor0SField
        g₀ g₀ x := by
  rw [DifferentialGeometry.RicciFlow.riemannianFiberNormSq_eq_normSq0S_unit
    (I := MainI3) g₀ (2 + j) x _]
  rw [congrFun (iterCovGrad_unit_eq_iterCov_symmTensor g₀ A j) x]
  obtain ⟨basis, hON⟩ := Tensor0SBundle.exists_orthonormal_basis (I := MainI3) g₀ x
  have hinv := Tensor0SBundle.metricInverseInBasis_of_orthonormal (I := MainI3) g₀ basis hON
  exact (CheegerGromovCompactness.tensor02CovDerivNormWith_eq_iterCov
    A.toTensor0SField g₀ j basis hinv).symm

/-- **Unconditional separability of `SymmTensor02Field MainI3 M`** (eliminating the first half
of `TopologicalCountabilityHyp`) via Sobolev embedding into a countable product of separable
Hilbert spaces `TensorHs g₀ 0 2 (2 * k)`. -/
theorem exists_countable_dense_symmTensor02Field
    (M : Type u) [TopologicalSpace M] [ChartedSpace MainE3 M] [IsManifold MainI3 ∞ M]
    [CompactSpace M] [T2Space M] :
    ∃ V : Set (SymmTensor02Field MainI3 M), Dense V ∧ Countable V := by
  classical
  let _ : SigmaCompactSpace M := inferInstance
  let _ : IsManifold MainI3 1 M := IsManifold.of_le (I := MainI3) (M := M) (n := (∞ : ℕ∞ω))
    (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  have _ : BoundarylessManifold MainI3 M := inferInstance
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  obtain ⟨g₀⟩ := exists_smoothRiemannianMetric (I := MainI3) (M := M)
  let Φ : SymmTensor02Field MainI3 M →ₗ[ℝ]
      (∀ k : ℕ, TensorHs (I := MainI3) (M := M) g₀ 0 2 ((2 * k : ℕ) : ℝ)) :=
    { toFun := fun A k =>
        DifferentialGeometry.Analysis.Spectral.smoothCcToTensorHs (I := MainI3) (M := M) g₀
          ((2 * k : ℕ) : ℝ) (symmTensorCcTensor g₀ A)
      map_add' := fun A B => by
        funext k
        simp only [symmTensorCcTensor_add, Pi.add_apply]
        exact DifferentialGeometry.Analysis.Spectral.smoothCcToTensorHs_add _ _ _ _
      map_smul' := fun c A => by
        funext k
        simp only [RingHom.id_apply, symmTensorCcTensor_smul, Pi.smul_apply]
        exact DifferentialGeometry.Analysis.Spectral.smoothCcToTensorHs_smul _ _ _ _ }
  let _ : IsFiniteMeasure (riemannianVolumeMeasure (I := MainI3) (M := M) g₀) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g₀
  let Mv : ℝ := Real.sqrt (riemannianVolumeMeasure (I := MainI3) (M := M) g₀ Set.univ).toReal
  have hMv_nn : 0 ≤ Mv := Real.sqrt_nonneg _
  have hL2_le : ∀ (m j : ℕ) (_hjm : j ≤ m) (A : SymmTensor02Field MainI3 M),
      ‖iteratedCovGrad (I := MainI3) g₀ 0 2 j (symmTensorCcTensor g₀ A)‖ ≤
        Mv * tensor02CompactSeminormFamily (I := MainI3) (M := M) g₀ m A := by
    intro m j hjm A
    let T := iteratedCovGrad (I := MainI3) g₀ 0 2 j (symmTensorCcTensor g₀ A)
    let S : ℝ := tensor02CompactSeminormFamily (I := MainI3) (M := M) g₀ m A
    have hS_nn : 0 ≤ S := by
      dsimp [S, tensor02CompactSeminormFamily]
      exact tensor02SeminormFun_nonneg _ _ _ _
    have hnorm_sq : ‖T‖ ^ 2 = ∫ x, DifferentialGeometry.TensorMetric.riemannianFiberNormSq
        (I := MainI3) (M := M) g₀ 0 (2 + j) x (T.toSection x)
        ∂(riemannianVolumeMeasure (I := MainI3) (M := M) g₀) := by
      rw [DifferentialGeometry.Integral.L2.SmoothCcTensor.norm_def T]
      open DifferentialGeometry.Analysis.Elliptic in
      exact tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq g₀ (2 + j) T
    have hpt_le : ∀ x : M, DifferentialGeometry.TensorMetric.riemannianFiberNormSq
        (I := MainI3) (M := M) g₀ 0 (2 + j) x (T.toSection x) ≤ S ^ 2 := by
      intro x
      have hsq : Real.sqrt (DifferentialGeometry.TensorMetric.riemannianFiberNormSq
          (I := MainI3) (M := M) g₀ 0 (2 + j) x (T.toSection x)) ≤ S := by
        rw [riemannianFiberNormSq_iteratedCovGrad_eq_tensor02CovDerivNormWith g₀ A j x]
        dsimp [S, tensor02CompactSeminormFamily]
        exact tensor02CovDerivNormWith_le_tensor02SeminormFun g₀ isCompact_univ hjm
          (Set.mem_univ x) A
      calc DifferentialGeometry.TensorMetric.riemannianFiberNormSq
            (I := MainI3) (M := M) g₀ 0 (2 + j) x (T.toSection x)
          = (Real.sqrt (DifferentialGeometry.TensorMetric.riemannianFiberNormSq
              (I := MainI3) (M := M) g₀ 0 (2 + j) x (T.toSection x))) ^ 2 :=
            (Real.sq_sqrt (DifferentialGeometry.TensorMetric.riemannianFiberNormSq_nonneg
              g₀ 0 (2 + j) x _)).symm
        _ ≤ S ^ 2 := sq_le_sq₀ (Real.sqrt_nonneg _) hS_nn |>.mpr hsq
    have hint_f :=
      DifferentialGeometry.Analysis.Elliptic.integrable_riemannianFiberNormSq_toSection
        g₀ 0 (2 + j) T
    have hint_le : ‖T‖ ^ 2 ≤ S ^ 2 *
        (riemannianVolumeMeasure (I := MainI3) (M := M) g₀ Set.univ).toReal := by
      rw [hnorm_sq]
      calc ∫ x, DifferentialGeometry.TensorMetric.riemannianFiberNormSq (I := MainI3) (M := M)
            g₀ 0 (2 + j) x (T.toSection x)
            ∂(riemannianVolumeMeasure (I := MainI3) (M := M) g₀)
          ≤ ∫ _x, S ^ 2 ∂(riemannianVolumeMeasure (I := MainI3) (M := M) g₀) :=
            integral_mono hint_f (integrable_const _) hpt_le
        _ = S ^ 2 * (riemannianVolumeMeasure (I := MainI3) (M := M) g₀ Set.univ).toReal := by
            simp [Measure.real_def, smul_eq_mul, mul_comm]
    calc ‖T‖ = Real.sqrt (‖T‖ ^ 2) := (Real.sqrt_sq (norm_nonneg T)).symm
      _ ≤ Real.sqrt (S ^ 2 *
            (riemannianVolumeMeasure (I := MainI3) (M := M) g₀ Set.univ).toReal) :=
          Real.sqrt_le_sqrt hint_le
      _ = Mv * S := by
          rw [Real.sqrt_mul (sq_nonneg S), Real.sqrt_sq hS_nn]
          dsimp [Mv]; ring
  have hΦ_cont : Continuous Φ := by
    refine continuous_pi fun k => ?_
    let L_k : SymmTensor02Field MainI3 M →ₗ[ℝ]
        TensorHs (I := MainI3) (M := M) g₀ 0 2 ((2 * k : ℕ) : ℝ) :=
      LinearMap.proj k ∘ₗ Φ
    change Continuous L_k
    refine WithSeminorms.continuous_of_isBounded
      (withSeminorms_tensor02CompactSeminormFamily (I := MainI3) (M := M) g₀)
      (norm_withSeminorms ℝ _) L_k fun _ => ?_
    obtain ⟨Ck, hCk_nn, hCk⟩ :=
      DifferentialGeometry.Analysis.Spectral.exists_smoothCcToTensorHs_even_le_iteratedCovGrad_sum
        (I := MainI3) (M := M) g₀ k
    let C : ℝ := Ck * ((2 * k + 1 : ℕ) : ℝ) * Mv
    have hC_nn : 0 ≤ C := by positivity
    refine ⟨{2 * k}, ⟨C, hC_nn⟩, fun A => ?_⟩
    simp only [Finset.sup_singleton, Seminorm.comp_apply]
    have h1 := hCk (symmTensorCcTensor g₀ A)
    have hsum : (∑ j ∈ Finset.range (2 * k + 1),
        ‖iteratedCovGrad (I := MainI3) g₀ 0 2 j (symmTensorCcTensor g₀ A)‖) ≤
        ((2 * k + 1 : ℕ) : ℝ) * (Mv * tensor02CompactSeminormFamily g₀ (2 * k) A) := by
      calc ∑ j ∈ Finset.range (2 * k + 1),
            ‖iteratedCovGrad (I := MainI3) g₀ 0 2 j (symmTensorCcTensor g₀ A)‖
          ≤ ∑ _j ∈ Finset.range (2 * k + 1),
              (Mv * tensor02CompactSeminormFamily g₀ (2 * k) A) :=
            Finset.sum_le_sum fun j hj =>
              hL2_le (2 * k) j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) A
        _ = ((2 * k + 1 : ℕ) : ℝ) * (Mv * tensor02CompactSeminormFamily g₀ (2 * k) A) := by
            simp [Finset.card_range, nsmul_eq_mul]
    calc ‖L_k A‖
        = ‖DifferentialGeometry.Analysis.Spectral.smoothCcToTensorHs (I := MainI3) (M := M) g₀
            ((2 * k : ℕ) : ℝ) (symmTensorCcTensor g₀ A)‖ := rfl
      _ ≤ Ck * ∑ j ∈ Finset.range (2 * k + 1),
            ‖iteratedCovGrad (I := MainI3) g₀ 0 2 j (symmTensorCcTensor g₀ A)‖ := h1
      _ ≤ Ck * (((2 * k + 1 : ℕ) : ℝ) * (Mv * tensor02CompactSeminormFamily g₀ (2 * k) A)) :=
          mul_le_mul_of_nonneg_left hsum hCk_nn
      _ = C * tensor02CompactSeminormFamily g₀ (2 * k) A := by dsimp [C]; ring
  have hlower : ∀ p : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ A : SymmTensor02Field MainI3 M,
      tensor02CompactSeminormFamily (I := MainI3) (M := M) g₀ p A ≤ C * ‖Φ A (p + 3)‖ := by
    intro p
    have hw_eq : Module.finrank ℝ MainE3 / 2 + 2 = 3 := by
      rw [mainE3_finrank]
    have hper : ∀ a : ℕ, ∃ Ca : ℝ, 0 ≤ Ca ∧ ∀ (A : SymmTensor02Field MainI3 M) (x : M),
        CheegerGromovCompactness.tensor02CovDerivNormWith (I := MainI3) a A.toTensor0SField
          g₀ g₀ x ≤
        Ca * ∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := MainI3) g₀ 0 2 (a + j) (symmTensorCcTensor g₀ A)‖ := by
      intro a
      obtain ⟨Ca, hCa_nn, hCa⟩ :=
        exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical
          (I := MainI3) (M := M) g₀ 0 (2 + a)
      refine ⟨Ca, hCa_nn, fun A x => ?_⟩
      have hfib := hCa (iteratedCovGrad (I := MainI3) g₀ 0 2 a (symmTensorCcTensor g₀ A)) x
      rw [hw_eq] at hfib
      have hsq : ∑ j ∈ Finset.range 3,
            ‖iteratedCovGrad (I := MainI3) g₀ 0 (2 + a) j
              (iteratedCovGrad (I := MainI3) g₀ 0 2 a (symmTensorCcTensor g₀ A))‖ ^ 2 ≤
          (∑ j ∈ Finset.range 3,
            ‖iteratedCovGrad (I := MainI3) g₀ 0 2 (a + j) (symmTensorCcTensor g₀ A)‖) ^ 2 := by
        have hcomp : ∀ j ∈ Finset.range 3,
            ‖iteratedCovGrad (I := MainI3) g₀ 0 (2 + a) j
              (iteratedCovGrad (I := MainI3) g₀ 0 2 a (symmTensorCcTensor g₀ A))‖ =
            ‖iteratedCovGrad (I := MainI3) g₀ 0 2 (a + j) (symmTensorCcTensor g₀ A)‖ := by
          intro j _
          exact DifferentialGeometry.Analysis.Spectral.iteratedCovGrad_comp_norm_rs
            (I := MainI3) (M := M) (r := 0) g₀ 2 a j (symmTensorCcTensor g₀ A)
        rw [Finset.sum_congr rfl fun j hj => by rw [hcomp j hj]]
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _
      have hrt := Real.sqrt_le_sqrt (hfib.trans (mul_le_mul_of_nonneg_left hsq (sq_nonneg Ca)))
      rw [Real.sqrt_mul (sq_nonneg Ca), Real.sqrt_sq hCa_nn,
        Real.sqrt_sq (Finset.sum_nonneg fun _ _ => norm_nonneg _),
        riemannianFiberNormSq_iteratedCovGrad_eq_tensor02CovDerivNormWith g₀ A a x] at hrt
      exact hrt
    choose Ca hCa_nn hCa using hper
    let Cmax : ℝ := ∑ a ∈ Finset.range (p + 1), Ca a
    have hCmax_nn : 0 ≤ Cmax := Finset.sum_nonneg fun a _ => hCa_nn a
    obtain ⟨Csob, hCsob_nn, hCsob⟩ :=
      DifferentialGeometry.Analysis.Spectral.exists_iteratedCovGrad_sum_le_smoothCcToTensorHs
        (I := MainI3) (M := M) g₀ (2 * (p + 3))
    refine ⟨Cmax * Csob + 1, by positivity, fun A => ?_⟩
    dsimp [tensor02CompactSeminormFamily]
    refine tensor02SeminormFun_le_of_forall g₀ Set.univ p A
      (mul_nonneg (by positivity) (norm_nonneg _)) fun a ha x _ => ?_
    have hCa_le : Ca a ≤ Cmax :=
      Finset.single_le_sum (fun b _ => hCa_nn b) (Finset.mem_range.mpr (Nat.lt_succ_of_le ha))
    have hsum_sub : ∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := MainI3) g₀ 0 2 (a + j) (symmTensorCcTensor g₀ A)‖ ≤
        ∑ m ∈ Finset.range (2 * (p + 3) + 1),
          ‖iteratedCovGrad (I := MainI3) g₀ 0 2 m (symmTensorCcTensor g₀ A)‖ := by
      have hinj : ∀ j ∈ Finset.range 3, a + j ∈ Finset.range (2 * (p + 3) + 1) := by
        intro j hj
        rw [Finset.mem_range] at hj ⊢
        omega
      calc ∑ j ∈ Finset.range 3,
            ‖iteratedCovGrad (I := MainI3) g₀ 0 2 (a + j) (symmTensorCcTensor g₀ A)‖
          = ∑ m ∈ (Finset.range 3).image (a + ·),
              ‖iteratedCovGrad (I := MainI3) g₀ 0 2 m (symmTensorCcTensor g₀ A)‖ := by
            rw [Finset.sum_image]
            intro j₁ _ j₂ _ heq
            exact add_left_cancel heq
        _ ≤ ∑ m ∈ Finset.range (2 * (p + 3) + 1),
              ‖iteratedCovGrad (I := MainI3) g₀ 0 2 m (symmTensorCcTensor g₀ A)‖ := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_)
              (fun _ _ _ => norm_nonneg _)
            rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
            exact hinj j hj
    have hSob := hCsob (symmTensorCcTensor g₀ A)
    have hΦ_eq : DifferentialGeometry.Analysis.Spectral.smoothCcToTensorHs (I := MainI3) (M := M)
        g₀ ((2 * (p + 3) : ℕ) : ℝ) (symmTensorCcTensor g₀ A) = Φ A (p + 3) := rfl
    rw [hΦ_eq] at hSob
    calc CheegerGromovCompactness.tensor02CovDerivNormWith (I := MainI3) a A.toTensor0SField
          g₀ g₀ x
        ≤ Ca a * ∑ j ∈ Finset.range 3,
            ‖iteratedCovGrad (I := MainI3) g₀ 0 2 (a + j) (symmTensorCcTensor g₀ A)‖ := hCa a A x
      _ ≤ Cmax * ∑ m ∈ Finset.range (2 * (p + 3) + 1),
            ‖iteratedCovGrad (I := MainI3) g₀ 0 2 m (symmTensorCcTensor g₀ A)‖ :=
          mul_le_mul hCa_le hsum_sub (Finset.sum_nonneg fun _ _ => norm_nonneg _) hCmax_nn
      _ ≤ Cmax * (Csob * ‖Φ A (p + 3)‖) := mul_le_mul_of_nonneg_left hSob hCmax_nn
      _ = (Cmax * Csob) * ‖Φ A (p + 3)‖ := by ring
      _ ≤ (Cmax * Csob + 1) * ‖Φ A (p + 3)‖ :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
  choose Clow hClow_pos hClow using hlower
  have hΦ_ind : Topology.IsInducing Φ := by
    rw [Topology.isInducing_iff_nhds]
    intro A₀
    refine le_antisymm hΦ_cont.continuousAt.le_comap fun U hU => ?_
    rw [(withSeminorms_tensor02CompactSeminormFamily (I := MainI3) (M := M) g₀).mem_nhds_iff] at hU
    rcases hU with ⟨s, ε, hε_pos, hs_sub⟩
    let Csup : ℝ := Finset.sup' (insert 0 s) (Finset.insert_nonempty 0 s) Clow
    have hCsup_pos : 0 < Csup := lt_of_lt_of_le (hClow_pos 0)
      (Finset.le_sup' Clow (Finset.mem_insert_self 0 s))
    let K_idx : Finset ℕ := s.image (· + 3)
    let V : Set (∀ k : ℕ, TensorHs (I := MainI3) (M := M) g₀ 0 2 ((2 * k : ℕ) : ℝ)) :=
      Set.pi K_idx fun k => Metric.ball (Φ A₀ k) (ε / (2 * Csup))
    have hV_open : IsOpen V := isOpen_set_pi K_idx.finite_toSet fun _ _ => Metric.isOpen_ball
    have hV_mem : Φ A₀ ∈ V := fun k _ => Metric.mem_ball_self (by positivity)
    refine Filter.mem_comap.mpr ⟨V, hV_open.mem_nhds hV_mem, fun A hA => hs_sub ?_⟩
    rw [Seminorm.mem_ball, Seminorm.finset_sup_apply]
    refine lt_of_le_of_lt ?_ (half_lt_self hε_pos)
    rw [← NNReal.coe_mk (ε / 2) (half_pos hε_pos).le, NNReal.coe_le_coe]
    refine Finset.sup_le fun p hp => Subtype.mk_le_mk.mpr ?_
    change tensor02CompactSeminormFamily g₀ p (A - A₀) ≤ ε / 2
    have hk : p + 3 ∈ K_idx := Finset.mem_image_of_mem _ hp
    have hball : ‖Φ (A - A₀) (p + 3)‖ < ε / (2 * Csup) := by
      rw [map_sub, Pi.sub_apply, ← dist_eq_norm]
      exact hA (p + 3) hk
    have hCp_pos : 0 < Clow p := hClow_pos p
    have hCp_le : Clow p ≤ Csup :=
      Finset.le_sup' Clow (Finset.mem_insert_of_mem hp)
    have hlt : tensor02CompactSeminormFamily g₀ p (A - A₀) < ε / 2 := by
      calc tensor02CompactSeminormFamily g₀ p (A - A₀)
          ≤ Clow p * ‖Φ (A - A₀) (p + 3)‖ := hClow p (A - A₀)
        _ < Clow p * (ε / (2 * Csup)) := mul_lt_mul_of_pos_left hball hCp_pos
        _ = (ε / 2) * (Clow p / Csup) := by ring
        _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left ((div_le_one hCsup_pos).mpr hCp_le)
            (half_pos hε_pos).le
        _ = ε / 2 := mul_one (ε / 2)
    exact hlt.le
  have _ : SecondCountableTopology
      (∀ k : ℕ, TensorHs (I := MainI3) (M := M) g₀ 0 2 ((2 * k : ℕ) : ℝ)) := by
    have : ∀ k : ℕ, SecondCountableTopology
        (TensorHs (I := MainI3) (M := M) g₀ 0 2 ((2 * k : ℕ) : ℝ)) := fun k =>
      UniformSpace.secondCountable_of_separable _
    exact inferInstance
  have _ : SecondCountableTopology (SymmTensor02Field MainI3 M) :=
    hΦ_ind.secondCountableTopology
  obtain ⟨V, hV_cnt, hV_dense⟩ :=
    TopologicalSpace.exists_countable_dense (SymmTensor02Field MainI3 M)
  exact ⟨V, hV_dense, hV_cnt⟩

private lemma small_zero_of_compact_charted
    (M : Type u) [TopologicalSpace M] [ChartedSpace MainE3 M] [CompactSpace M] :
    Small.{0} M := by
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun y : M => (chartAt MainE3 y).source)
    (fun y => (chartAt MainE3 y).open_source)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, mem_chart_source MainE3 x⟩)
  have hx_mem : ∀ x : M, ∃ y : s, x ∈ (chartAt MainE3 y.1).source := fun x => by
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact ⟨⟨y, hy⟩, hxy⟩
  choose idx hidx using hx_mem
  let e_fin : s ≃ Fin s.card := Finset.equivFin s
  let f : M → Fin s.card × MainE3 := fun x => (e_fin (idx x), chartAt MainE3 (idx x).1 x)
  have hf_inj : Function.Injective f := by
    intro x₁ x₂ h
    have h1 : e_fin (idx x₁) = e_fin (idx x₂) := congrArg Prod.fst h
    have hidx_eq : idx x₁ = idx x₂ := e_fin.injective h1
    have h2 : chartAt MainE3 (idx x₁).1 x₁ = chartAt MainE3 (idx x₂).1 x₂ := congrArg Prod.snd h
    have hx₂ : x₂ ∈ (chartAt MainE3 (idx x₁).1).source := hidx_eq ▸ hidx x₂
    rw [← hidx_eq] at h2
    exact (chartAt MainE3 (idx x₁).1).injOn (hidx x₁) hx₂ h2
  exact small_of_injective hf_inj

section ModTwoCountability

open CategoryTheory

/-- **Unconditional countability of `ModTwoClass M 2`** (eliminating the second half of
`TopologicalCountabilityHyp`) by shrinking `M` to `Type 0` via `small_zero_of_compact_charted`,
applying `finiteHomologyType_of_compact_boundaryless_manifold (ZMod 2) MainI3`, and transferring
`H₂` across universes via `ModuleCat.uliftFunctor` and `HomologicalComplex.Hom.isoOfComponents`. -/
theorem countable_modTwoClass_two
    (M : Type u) [TopologicalSpace M] [ChartedSpace MainE3 M] [IsManifold MainI3 ∞ M]
    [CompactSpace M] [T2Space M] :
    Countable (ModTwoClass M 2) := by
  classical
  have _ : Small.{0} M := small_zero_of_compact_charted M
  let M₀ : Type := Shrink.{0} M
  let e₀ : M₀ ≃ M := (equivShrink.{0} M).symm
  let _ : TopologicalSpace M₀ := TopologicalSpace.induced e₀ inferInstance
  let eH : M₀ ≃ₜ M :=
    { toEquiv := e₀
      continuous_toFun := continuous_induced_dom
      continuous_invFun := continuous_induced_rng.mpr (by
        change Continuous (e₀ ∘ e₀.symm)
        simpa [Equiv.comp_symm_eq] using continuous_id) }
  let _ : CompactSpace M₀ := eH.symm.compactSpace
  let _ : T2Space M₀ := eH.isEmbedding.t2Space
  let _ : ChartedSpace MainE3 M₀ :=
    { atlas := Set.range fun q : M₀ => eH.toOpenPartialHomeomorph.trans (chartAt MainE3 (eH q))
      chartAt := fun q => eH.toOpenPartialHomeomorph.trans (chartAt MainE3 (eH q))
      mem_chart_source := fun q => ⟨Set.mem_univ q, mem_chart_source MainE3 (eH q)⟩
      chart_mem_atlas := fun q => ⟨q, rfl⟩ }
  have _ : IsManifold MainI3 ∞ M₀ := by
    refine IsManifold.mk' (gr := ?_)
    constructor
    rintro _ _ ⟨q₁, rfl⟩ ⟨q₂, rfl⟩
    let c₁ := eH.toOpenPartialHomeomorph.trans (chartAt MainE3 (eH q₁))
    let c₂ := eH.toOpenPartialHomeomorph.trans (chartAt MainE3 (eH q₂))
    let d := (chartAt MainE3 (eH q₁)).symm.trans (chartAt MainE3 (eH q₂))
    have hd : d ∈ contDiffGroupoid ∞ MainI3 :=
      (contDiffGroupoid ∞ MainI3).compatible (chart_mem_atlas MainE3 (eH q₁))
        (chart_mem_atlas MainE3 (eH q₂))
    have hsrc : (c₁.symm.trans c₂).source = d.source := by
      ext z
      simp [c₁, c₂, d]
    have htgt : (c₁.symm.trans c₂).target = d.target := by
      ext z
      simp [c₁, c₂, d]
    have hfun : ∀ z ∈ d.source, (c₁.symm.trans c₂) z = d z := fun z _ => by
      simp [c₁, c₂, d]
    have hinv : ∀ z ∈ d.target, (c₁.symm.trans c₂).symm z = d.symm z := fun z _ => by
      simp [c₁, c₂, d]
    refine (mem_groupoid_of_pregroupoid.mpr ⟨?_, ?_⟩)
    · rw [hsrc]
      have hloc := (mem_groupoid_of_pregroupoid.mp hd).1
      exact hloc.congr fun z hz => congrArg MainI3 (hfun _ hz.1)
    · rw [htgt]
      have hloc := (mem_groupoid_of_pregroupoid.mp hd).2
      exact hloc.congr fun z hz => congrArg MainI3 (hinv _ hz.1)
  have _ : BoundarylessManifold MainI3 M₀ := inferInstance
  have hfin := DifferentialGeometry.Homology.finiteHomologyType_of_compact_boundaryless_manifold
    MainI3 (ZMod 2) (M := M₀)
  have hfd : FiniteDimensional (ZMod 2)
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 2).obj
        (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of M₀)) := hfin.1 2
  have hfin0 : Finite
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 2).obj
        (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of M₀)) := by
    let b := Module.finBasis (ZMod 2)
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 2).obj
        (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of M₀))
    exact (b.repr.toEquiv.trans Finsupp.equivFunOnFinite).finite_iff.mpr inferInstance
  let X₀ : SSet.{0} := TopCat.toSSet.obj (TopCat.of M₀)
  let X : SSet.{u} := TopCat.toSSet.obj (TopCat.of M)
  let R₀ : ModuleCat.{0} (ZMod 2) := ModuleCat.of (ZMod 2) (ZMod 2)
  let R : ModuleCat.{u} (ZMod 2) := modTwoCoeff
  let F := ModuleCat.uliftFunctor.{u, 0} (ZMod 2)
  let C₀ : ChainComplex (ModuleCat.{u} (ZMod 2)) ℕ :=
    (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj (X₀.chainComplex R₀)
  let C : ChainComplex (ModuleCat.{u} (ZMod 2)) ℕ := X.chainComplex R
  let eMap (n : ℕ) :
      C(Convexity.StdSimplex ℝ (Fin (n + 1)), M₀) ≃
        C(Convexity.StdSimplex ℝ (Fin (n + 1)), M) :=
    { toFun := fun f => ContinuousMap.comp ⟨eH, eH.continuous⟩ f
      invFun := fun g => ContinuousMap.comp ⟨eH.symm, eH.symm.continuous⟩ g
      left_inv := fun f => by ext t; simp
      right_inv := fun g => by ext t; simp }
  let eσ (n : ℕ) : X₀ _⦋n⦌ ≃ X _⦋n⦌ :=
    (TopCat.toSSetObjEquiv (TopCat.of M₀) (.op ⦋n⦌)).trans
      ((eMap n).trans (TopCat.toSSetObjEquiv (TopCat.of M) (.op ⦋n⦌)).symm)
  have heσ_d {n : ℕ} (i : Fin (n + 2)) (x : X _⦋n + 1⦌) :
      (eσ n).symm (X.δ i x) = X₀.δ i ((eσ (n + 1)).symm x) := by
    apply (TopCat.toSSetObjEquiv (TopCat.of M₀) (.op ⦋n⦌)).injective
    ext t
    rfl
  let uHom : R ⟶ F.obj R₀ := ModuleCat.ofHom LinearMap.id
  let fwd (n : ℕ) : C.X n ⟶ C₀.X n :=
    CategoryTheory.Limits.Sigma.desc fun x =>
      uHom ≫ F.map (X₀.ιChainComplex (R := R₀) ((eσ n).symm x))
  let bwdDown (n : ℕ) : ULift.{u} (⨁ (_ : X₀ _⦋n⦌), R₀) →ₗ[ZMod 2] (⨁ (_ : X₀ _⦋n⦌), R₀) :=
    { toFun := ULift.down
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let bwdLM (n : ℕ) : ULift.{u} (⨁ (_ : X₀ _⦋n⦌), R₀) →ₗ[ZMod 2] C.X n :=
    (DirectSum.toModule (ZMod 2) (X₀ _⦋n⦌) (C.X n) fun y =>
      { toFun := fun r => (X.ιChainComplex (R := R) (eσ n y)).hom (ULift.up r)
        map_add' := fun r₁ r₂ =>
          map_add (X.ιChainComplex (R := R) (eσ n y)).hom (ULift.up r₁) (ULift.up r₂)
        map_smul' := fun a r =>
          map_smul (X.ιChainComplex (R := R) (eσ n y)).hom a (ULift.up r) }).comp
      (bwdDown n)
  let bwdHom (n : ℕ) : F.obj (ModuleCat.of (ZMod 2) (⨁ (_ : X₀ _⦋n⦌), R₀)) ⟶ C.X n :=
    ModuleCat.ofHom (bwdLM n)
  let bwd (n : ℕ) : C₀.X n ⟶ C.X n :=
    F.map (ModuleCat.coprodIsoDirectSum (fun _ : X₀ _⦋n⦌ => R₀)).hom ≫ bwdHom n
  have hIsoC : C ≅ C₀ :=
    HomologicalComplex.Hom.isoOfComponents
      (fun n =>
        { hom := fwd n
          inv := bwd n
          hom_inv_id := by
            apply Limits.Sigma.hom_ext
            intro x
            rw [← Category.assoc]
            change ((X.ιChainComplex (R := R) x ≫ fwd n) ≫ bwd n) =
              X.ιChainComplex (R := R) x ≫ 𝟙 (C.X n)
            have hfl : X.ιChainComplex (R := R) x ≫ fwd n =
                uHom ≫ F.map (X₀.ιChainComplex (R := R₀) ((eσ n).symm x)) :=
              Limits.Sigma.ι_comp_desc _ x
            rw [hfl, Category.comp_id]
            ext ⟨r⟩
            change (DirectSum.toModule (ZMod 2) _ _ _)
                (((ModuleCat.coprodIsoDirectSum _).hom.hom)
                  ((Limits.Sigma.ι (fun _ : X₀ _⦋n⦌ => R₀) ((eσ n).symm x)).hom r)) =
              (X.ιChainComplex (R := R) x).hom (ULift.up r)
            have hcol := congrArg (fun φ : R₀ ⟶ ModuleCat.of (ZMod 2) (⨁ (_ : X₀ _⦋n⦌), R₀) =>
              φ.hom r) (ModuleCat.ι_coprodIsoDirectSum_hom (fun _ : X₀ _⦋n⦌ => R₀) ((eσ n).symm x))
            simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at hcol
            rw [hcol]
            dsimp [R₀]
            rw [DirectSum.toModule_lof]
            simp only [Equiv.apply_symm_apply]
            rfl
          inv_hom_id := by
            dsimp [bwd]
            have hcomp : bwdHom n ≫ fwd n =
                F.map (ModuleCat.coprodIsoDirectSum (fun _ : X₀ _⦋n⦌ => R₀)).inv := by
              let lift (w : ⨁ (_ : X₀ _⦋n⦌), R₀) :
                  F.obj (ModuleCat.of (ZMod 2) (⨁ (_ : X₀ _⦋n⦌), R₀)) := ULift.up w
              have hfun : ∀ z : ⨁ (_ : X₀ _⦋n⦌), R₀,
                  (bwdHom n ≫ fwd n).hom (lift z) =
                    (F.map (ModuleCat.coprodIsoDirectSum
                      (fun _ : X₀ _⦋n⦌ => R₀)).inv).hom (lift z) := by
                intro z
                refine DirectSum.induction_on z ?_ (fun y r => ?_) (fun a b ha hb => ?_)
                · change (bwdHom n ≫ fwd n).hom 0 =
                    (F.map (ModuleCat.coprodIsoDirectSum (fun _ : X₀ _⦋n⦌ => R₀)).inv).hom 0
                  rw [map_zero, map_zero]
                · have hl := Limits.Sigma.ι_comp_desc
                    (fun x : X _⦋n⦌ => uHom ≫
                      F.map (X₀.ιChainComplex (R := R₀) ((eσ n).symm x))) (eσ n y)
                  have hl' : X.ιChainComplex (R := R) (eσ n y) ≫ fwd n =
                      uHom ≫ F.map (X₀.ιChainComplex (R := R₀) y) := by
                    simp [SSet.ιChainComplex, fwd]
                  have hfl : (bwdHom n ≫ fwd n).hom
                        (lift (DirectSum.lof (ZMod 2) (X₀ _⦋n⦌) (fun _ => R₀) y r)) =
                      (fwd n).hom ((X.ιChainComplex (R := R) (eσ n y)).hom
                        (ULift.up r : R)) := by
                    change (fwd n).hom
                        ((bwdLM n) (ULift.up (DirectSum.lof (ZMod 2) (X₀ _⦋n⦌)
                          (fun _ => R₀) y r))) = _
                    dsimp [bwdLM, bwdDown]
                    rw [DirectSum.toModule_lof]
                    rfl
                  change (bwdHom n ≫ fwd n).hom
                        (lift (DirectSum.lof (ZMod 2) (X₀ _⦋n⦌) (fun _ => R₀) y r)) =
                      (F.map (ModuleCat.coprodIsoDirectSum (fun _ : X₀ _⦋n⦌ => R₀)).inv).hom
                        (lift (DirectSum.lof (ZMod 2) (X₀ _⦋n⦌) (fun _ => R₀) y r))
                  rw [hfl]
                  calc (fwd n).hom ((X.ιChainComplex (R := R) (eσ n y)).hom (ULift.up r : R))
                      = (X.ιChainComplex (R := R) (eσ n y) ≫ fwd n).hom
                          (ULift.up r : R) := rfl
                    _ = (uHom ≫ F.map (X₀.ιChainComplex (R := R₀) y)).hom
                          (ULift.up r : R) := by rw [hl']
                    _ = (F.map (ModuleCat.coprodIsoDirectSum
                          (fun _ : X₀ _⦋n⦌ => R₀)).inv).hom
                          (lift (DirectSum.lof (ZMod 2) (X₀ _⦋n⦌) (fun _ => R₀) y r)) := by
                        have hinv := congrArg (fun φ : R₀ ⟶ _ => φ.hom r)
                          (ModuleCat.lof_coprodIsoDirectSum_inv (fun _ : X₀ _⦋n⦌ => R₀) y)
                        exact congrArg ULift.up hinv.symm
                · have hadd : lift (a + b) = lift a + lift b := rfl
                  rw [hadd, map_add, map_add, ha, hb]
              apply ModuleCat.hom_ext
              apply LinearMap.ext
              rintro ⟨z⟩
              exact hfun z
            rw [Category.assoc, hcomp, ← F.map_comp, Iso.hom_inv_id, F.map_id]
            rfl })
      (fun i j hij => by
        rcases hij with rfl
        apply Limits.Sigma.hom_ext
        intro x
        dsimp only
        rw [← Category.assoc, ← Category.assoc]
        change (X.ιChainComplex (R := R) x ≫ fwd (j + 1)) ≫ C₀.d (j + 1) j =
          (X.ιChainComplex (R := R) x ≫ C.d (j + 1) j) ≫ fwd j
        have hd1 := SSet.ιChainComplex_d (R := R) (X := X) (n := j) x
        have hd0 := SSet.ιChainComplex_d (R := R₀) (X := X₀) (n := j) ((eσ (j + 1)).symm x)
        have hl : X.ιChainComplex (R := R) x ≫ fwd (j + 1) =
            uHom ≫ F.map (X₀.ιChainComplex (R := R₀) ((eσ (j + 1)).symm x)) :=
          Limits.Sigma.ι_comp_desc _ x
        rw [hd1, Preadditive.sum_comp, hl, Category.assoc]
        change uHom ≫ (F.map (X₀.ιChainComplex (R := R₀) ((eσ (j + 1)).symm x)) ≫
            F.map ((X₀.chainComplex R₀).d (j + 1) j)) =
          ∑ i : Fin (j + 2), ((-1) ^ i.val • X.ιChainComplex (R := R) (X.δ i x)) ≫ fwd j
        rw [← F.map_comp, hd0, F.map_sum, Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Preadditive.zsmul_comp, F.map_zsmul, Preadditive.comp_zsmul]
        congr 1
        have hdk : (eσ j).symm (X.δ k x) = X₀.δ k ((eσ (j + 1)).symm x) := heσ_d k x
        have hk : X.ιChainComplex (R := R) (X.δ k x) ≫ fwd j =
            uHom ≫ F.map (X₀.ιChainComplex (R := R₀) ((eσ j).symm (X.δ k x))) :=
          Limits.Sigma.ι_comp_desc _ (X.δ k x)
        rw [hk, hdk])
  let isoH : ((HomologicalComplex.homologyFunctor (ModuleCat.{u} (ZMod 2))
        (ComplexShape.down ℕ) 2).obj C) ≅
      F.obj (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 2).obj
        R₀).obj (TopCat.of M₀)) :=
    ((HomologicalComplex.homologyFunctor (ModuleCat.{u} (ZMod 2))
        (ComplexShape.down ℕ) 2).mapIso hIsoC) ≪≫
      ((ShortComplex.mapHomologyIso ((X₀.chainComplex R₀).sc 2) F))
  have hEqv : ModTwoClass M 2 ≃
      ULift.{u} (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 2).obj
        R₀).obj (TopCat.of M₀)) :=
    { toFun := isoH.hom.hom
      invFun := isoH.inv.hom
      left_inv := fun z => congrArg (fun φ => φ.hom z) isoH.hom_inv_id
      right_inv := fun z => congrArg (fun φ => φ.hom z) isoH.inv_hom_id }
  have hfinU : Finite
      (ULift.{u} (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 2).obj
        R₀).obj (TopCat.of M₀))) := Equiv.ulift.finite_iff.mpr hfin0
  have : Finite (ModTwoClass M 2) := hEqv.finite_iff.mpr hfinU
  exact inferInstance

end ModTwoCountability

/-- **Unconditional proof of `TopologicalCountabilityHyp M`** (separable smooth symmetric
`(0,2)`-tensors + countable `H₂(M; ZMod 2)`). -/
theorem topologicalCountabilityHyp_proved
    (M : Type u) [TopologicalSpace M] [ChartedSpace MainE3 M] [IsManifold MainI3 ∞ M]
    [CompactSpace M] [T2Space M] :
    (∃ V : Set (SymmTensor02Field MainI3 M), Dense V ∧ Countable V) ∧
      Countable (ModTwoClass M 2) :=
  ⟨exists_countable_dense_symmTensor02Field M, countable_modTwoClass_two M⟩

end TopologicalCountabilityElimination

/-! ## H₃-centers, Section 10 / 11 correspondences, and IntrinsicCurvatureBounds elimination -/

section H3CenterAndSec10Bridges

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.CheegerGromovCompactness

private lemma sectionalCurvature_add_smul_right
    {M : Type u} [TopologicalSpace M] [ChartedSpace MainE3 M]
    [IsManifold MainI3 (∞ : ℕ∞ω) M] [T2Space M]
    (g : SmoothRiemannianMetric MainI3 M) (x : M) (v w : TangentSpace MainI3 x) (c : ℝ) :
    sectionalCurvature (I := MainI3) g x v (w + c • v) =
      sectionalCurvature (I := MainI3) g x v w := by
  let _ : IsManifold MainI3 1 M := IsManifold.of_le (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  let _ : CompleteSpace MainE3 := inferInstance
  rw [sectionalCurvature_eq_metricRm04StandardAt_div,
      sectionalCurvature_eq_metricRm04StandardAt_div]
  let R := riemannOp (leviCivitaConnection (I := MainI3) g) x
  have hnum : metricRm04StandardAt (I := MainI3) g x v (w + c • v) (w + c • v) v =
      metricRm04StandardAt (I := MainI3) g x v w w v := by
    rw [metricRm04StandardAt_eq_inner_riemannOp, metricRm04StandardAt_eq_inner_riemannOp]
    have hRvv : ∀ a : TangentSpace MainI3 x, R v v a = 0 := fun a => by
      have hs : R v v a = -(R v v a) :=
        riemannOp_swap (leviCivitaConnection (I := MainI3) g) x v v a
      have h2 : R v v a + R v v a = 0 := by
        conv_lhs => rhs; rw [hs]
        exact add_neg_cancel _
      calc R v v a = ((1 / 2 : ℝ) * 2) • R v v a := by norm_num
        _ = (1 / 2 : ℝ) • (R v v a + R v v a) := by rw [mul_smul, two_smul]
        _ = (1 / 2 : ℝ) • 0 := by rw [h2]
        _ = 0 := smul_zero _
    have hskew : ∀ a : TangentSpace MainI3 x, g.inner x v (R v a v) = 0 := fun a => by
      have hk := riemannOp_metric_skew (I := MainI3) g x v a v v
      have hs := g.symm x (R v a v) v
      dsimp only [R] at hk hs ⊢
      linarith
    calc g.inner x v (R v (w + c • v) (w + c • v))
        = g.inner x v (R v (w + c • v) w + c • R v (w + c • v) v) := by
            simp only [map_add, map_smul]
      _ = g.inner x v (R v (w + c • v) w) + c * g.inner x v (R v (w + c • v) v) := by
            simp only [map_add, map_smul, smul_eq_mul]
      _ = g.inner x v (R v w w + c • R v v w) + c * 0 := by
            rw [hskew (w + c • v)]
            simp only [map_add, map_smul, FunLike.coe_add, FunLike.coe_smul,
              Pi.add_apply, Pi.smul_apply]
      _ = g.inner x v (R v w w) + c * g.inner x v (R v v w) := by
            simp only [mul_zero, add_zero, map_add, map_smul, smul_eq_mul]
      _ = g.inner x v (R v w w) := by
            rw [hRvv w, map_zero, mul_zero, add_zero]
  have hden : sectionalCurvatureDenominator (I := MainI3) g x v (w + c • v) =
      sectionalCurvatureDenominator (I := MainI3) g x v w := by
    rw [sectionalCurvatureDenominator_def, sectionalCurvatureDenominator_def]
    simp only [map_add, map_smul, FunLike.coe_add, FunLike.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, g.symm x w v]
    ring
  rw [← sectionalCurvatureDenominator_def, ← sectionalCurvatureDenominator_def, hnum, hden]

/-- **Equivalence of orthonormal and linearly independent supremum of sectional curvatures.** -/
theorem maxSectionalCurvatureAt_eq_maxSectionalAtG
    {M : Type u} [TopologicalSpace M] [ChartedSpace MainE3 M]
    [IsManifold MainI3 (∞ : ℕ∞ω) M] [T2Space M]
    (g : SmoothRiemannianMetric MainI3 M) (x : M) :
    maxSectionalCurvatureAt (I := MainI3) g x = maxSectionalAtG (M := M) g x := by
  unfold maxSectionalCurvatureAt maxSectionalAtG
  congr 1
  ext r
  constructor
  · rintro ⟨v, w, hv, hw, hvw, rfl⟩
    refine ⟨v, w, ?_, rfl⟩
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have ha' : a = 0 := by
      have h1 := congrArg (g.inner x v) hab
      simp only [map_add, map_smul, map_zero, smul_eq_mul, hv, hvw, mul_one, mul_zero,
        add_zero] at h1
      exact h1
    have hb' : b = 0 := by
      have h2 := congrArg (g.inner x w) hab
      simp only [map_add, map_smul, map_zero, smul_eq_mul, g.symm x w v, hw, hvw,
        mul_one, mul_zero, zero_add] at h2
      exact h2
    exact ⟨ha', hb'⟩
  · rintro ⟨v, w, hLI, rfl⟩
    have hv0 : v ≠ 0 := by simpa using hLI.ne_zero 0
    have hvv_pos : 0 < g.inner x v v := g.pos x v hv0
    let c1 : ℝ := (Real.sqrt (g.inner x v v))⁻¹
    have hc1 : c1 ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hvv_pos).ne'
    let u1 : TangentSpace MainI3 x := c1 • v
    have hu1 : g.inner x u1 u1 = 1 := by
      dsimp [u1, c1]
      simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [mul_left_comm, ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hvv_pos.le,
        inv_mul_cancel₀ hvv_pos.ne']
    let α : ℝ := g.inner x u1 w
    let w' : TangentSpace MainI3 x := w + (-α) • u1
    have hw'0 : w' ≠ 0 := by
      intro h0
      have hsub : w = (α * c1) • v := by
        have h1 : w + (-α) • (c1 • v) = 0 := h0
        have h2 : w = -((-α) • (c1 • v)) := eq_neg_of_add_eq_zero_left h1
        rw [h2, neg_smul, neg_neg, smul_smul]
      rw [LinearIndependent.pair_iff] at hLI
      have hcoeff := hLI (α * c1) (-1) (by rw [← hsub, neg_one_smul, add_neg_cancel])
      norm_num at hcoeff
    have hw'_pos : 0 < g.inner x w' w' := g.pos x w' hw'0
    let c2 : ℝ := (Real.sqrt (g.inner x w' w'))⁻¹
    have hc2 : c2 ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hw'_pos).ne'
    let u2 : TangentSpace MainI3 x := c2 • w'
    have hu2 : g.inner x u2 u2 = 1 := by
      dsimp [u2, c2]
      simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [mul_left_comm, ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hw'_pos.le,
        inv_mul_cancel₀ hw'_pos.ne']
    have hu12 : g.inner x u1 u2 = 0 := by
      dsimp [u2, w', α]
      simp only [map_add, map_smul, smul_eq_mul, hu1]
      ring
    refine ⟨u1, u2, hu1, hu2, hu12, ?_⟩
    symm
    calc sectionalCurvature (I := MainI3) g x u1 u2
        = sectionalCurvature (I := MainI3) g x u1 w' :=
            sectionalCurvature_smul_right (I := MainI3) g x hc2 u1 w'
      _ = sectionalCurvature (I := MainI3) g x u1 w :=
            sectionalCurvature_add_smul_right g x u1 w (-α)
      _ = sectionalCurvature (I := MainI3) g x v w :=
            sectionalCurvature_smul_left (I := MainI3) g x hc1 v w

/-- **Rescaled ball inclusion into Section 11 center balls (`s ≥ 1`).** -/
theorem rescaledBall_mem_corFastBall
    {M : Type u} [TopologicalSpace M] [ChartedSpace MainE3 M]
    [IsManifold MainI3 (∞ : ℕ∞ω) M] [CompactSpace M] [T2Space M] [ConnectedSpace M]
    (S : SolutionOn (I := MainI3) (M := M) (RealTimeInterval.closedOpen 0 1 one_pos))
    {s : ℝ} (hs : 1 ≤ s) {o x : M} {m : ℕ}
    (hx : x ∈ rescaledBall (fun t => S.base.metric t) s o m) :
    riemannianEDistOf (I := MainI3) (S.base.metric (rescaledTime s)) o x ≤
      ENNReal.ofReal (Real.sqrt (1 - rescaledTime s) *
        (-Real.log (1 - rescaledTime s)) ^ ((m + 1 : ℕ) : ℝ)) := by
  let _ : IsManifold MainI3 1 M := IsManifold.of_le (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  have hsub : 1 - rescaledTime s = Real.exp (-s) := by simp [rescaledTime]
  have hlog : -Real.log (1 - rescaledTime s) = s := by
    rw [hsub, Real.log_exp, neg_neg]
  have hsqrt : Real.sqrt (1 - rescaledTime s) = (Real.sqrt (Real.exp s))⁻¹ := by
    rw [hsub, Real.exp_neg, Real.sqrt_inv]
  have hx0 : riemannianEDistOf (I := MainI3)
      (scaleMetric (Real.exp s) (Real.exp_pos s) (S.base.metric (rescaledTime s))) x o <
      ENNReal.ofReal (s ^ (m + 1)) := hx
  have hx' : riemannianEDistOf (I := MainI3)
      (scaleMetric (Real.exp s) (Real.exp_pos s) (S.base.metric (rescaledTime s))) o x <
      ENNReal.ofReal (s ^ (m + 1)) := by
    rwa [riemannianEDistOf_comm]
  rw [edistOf_scale] at hx'
  have hspos : 0 < s := by linarith
  have hsqrt_pos : 0 < Real.sqrt (Real.exp s) := Real.sqrt_pos.mpr (Real.exp_pos s)
  have hle : riemannianEDistOf (I := MainI3) (S.base.metric (rescaledTime s)) o x ≤
      ENNReal.ofReal ((Real.sqrt (Real.exp s))⁻¹ * s ^ (m + 1)) := by
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hsqrt_pos.le)]
    calc riemannianEDistOf (I := MainI3) (S.base.metric (rescaledTime s)) o x
        = ENNReal.ofReal (Real.sqrt (Real.exp s))⁻¹ *
            (ENNReal.ofReal (Real.sqrt (Real.exp s)) *
              riemannianEDistOf (I := MainI3) (S.base.metric (rescaledTime s)) o x) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hsqrt_pos.le),
              inv_mul_cancel₀ hsqrt_pos.ne', ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal (Real.sqrt (Real.exp s))⁻¹ * ENNReal.ofReal (s ^ (m + 1)) := by
            gcongr
  rw [hsqrt, hlog, Real.rpow_natCast]
  exact hle

/-- **Exact equivalence of `Marking.IsH3Center` and `Section10.Sec10IsH3CenterAt`.** -/
theorem isH3Center_iff_sec10IsH3CenterAt
    {M : Type u} [TopologicalSpace M] [ChartedSpace MainE3 M]
    [IsManifold MainI3 (∞ : ℕ∞ω) M] [CompactSpace M] [T2Space M] [ConnectedSpace M]
    {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := MainI3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} (z : TerminalKernel S K) {t : ℝ} (ht : t ≤ T) (o : M) :
    let _ : MeasurableSpace M := borel M
    let _ : BorelSpace M := ⟨rfl⟩
    IsH3Center (S := S) (K := K) z t o ↔ Sec10IsH3CenterAt (S := S) (K := K) z t o := by
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let _ : IsManifold MainI3 1 M := IsManifold.of_le (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  let _ : MetricSpace M := inducedMetricSpace (S.base.metric t)
  have hvar : variance (diracProba o) (z.measureVal t) =
      ∫⁻ y, ENNReal.ofReal ((riemannianEDistOf (I := MainI3) (S.base.metric t) o y).toReal ^ 2)
        ∂(z.measureVal t : Measure M) := by
    rw [variance_dirac_left]
    refine lintegral_congr fun y => ?_
    simp only [distSqKernel, inducedMetricSpace_dist]
  have hcontReal : Continuous (fun y : M =>
      (riemannianEDistOf (I := MainI3) (S.base.metric t) o y).toReal) :=
    continuous_iff_continuousAt.mpr fun y =>
      (ENNReal.continuousAt_toReal
        (riemannianEDistOf_ne_top (I := MainI3) (S.base.metric t) o y)).comp
        (continuous_riemannianEDist (S.base.metric t) o).continuousAt
  have hcont : Continuous (fun y : M =>
      (riemannianEDistOf (I := MainI3) (S.base.metric t) o y).toReal ^ 2) := hcontReal.pow 2
  obtain ⟨C, hC⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set M)).exists_bound_of_continuousOn hcont.continuousOn
  have hint : MeasureTheory.Integrable (fun y : M =>
      (riemannianEDistOf (I := MainI3) (S.base.metric t) o y).toReal ^ 2)
      (z.measureVal t : Measure M) :=
    MeasureTheory.Integrable.of_bound hcont.aestronglyMeasurable C
      (MeasureTheory.ae_of_all _ fun y => hC y (Set.mem_univ y))
  have hofReal : ENNReal.ofReal
      (∫ y, (riemannianEDistOf (I := MainI3) (S.base.metric t) o y).toReal ^ 2
        ∂(z.measureVal t : Measure M)) = variance (diracProba o) (z.measureVal t) := by
    rw [hvar]
    exact MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
      (MeasureTheory.ae_of_all _ fun _ => sq_nonneg _)
  have hrhs : 0 ≤ H3Const * (T - t) :=
    mul_nonneg (le_of_lt H3Const_pos) (sub_nonneg.mpr ht)
  unfold IsH3Center Sec10IsH3CenterAt Sec10IsH3CenterFor
  rw [← hofReal, ENNReal.ofReal_le_ofReal_iff hrhs]

/-- **Every terminal kernel slice `t ∈ [0, T)` on a nonempty manifold has an `H₃`-center.** -/
theorem exists_isH3Center_of_terminalKernel
    {M : Type u} [TopologicalSpace M] [ChartedSpace MainE3 M]
    [IsManifold MainI3 (∞ : ℕ∞ω) M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [Nonempty M]
    {T : ℝ} {hT : 0 < T}
    (S : SolutionOn (I := MainI3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel S K) {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    let _ : MeasurableSpace M := borel M
    let _ : BorelSpace M := ⟨rfl⟩
    ∃ o : M, IsH3Center (S := S) (K := K) z t o := by
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let _ : IsManifold MainI3 1 M := IsManifold.of_le (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  let _ : MetricSpace M := inducedMetricSpace (S.base.metric t)
  have _ : SecondCountableTopology M := inferInstance
  have hvar : varianceSelf (z.measure ⟨t, ht⟩) ≤ ENNReal.ofReal (H3Const * (T - t)) :=
    z.variance_bound ⟨t, ht⟩
  obtain ⟨o, ho⟩ := exists_variance_dirac_le_of_varianceSelf_le
    (z.measure ⟨t, ht⟩) (ENNReal.ofReal_ne_top) hvar
  refine ⟨o, (isH3Center_iff_sec10IsH3CenterAt z ht.2.le o).mpr ?_⟩
  unfold Sec10IsH3CenterAt Sec10IsH3CenterFor
  simpa only [TerminalKernel.measureVal_of_mem z ht] using ho

/-- **`Marking.HasFastEntropyDecay` implies `Section10.Sec10RapidEntropyDecay`.** -/
theorem hasFastEntropyDecay_to_sec10
    {M : Type u} [TopologicalSpace M] [ChartedSpace MainE3 M]
    [IsManifold MainI3 (∞ : ℕ∞ω) M] [CompactSpace M] [T2Space M] [ConnectedSpace M]
    {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := MainI3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel S K}
    (h : HasFastEntropyDecay (S := S) (K := K) z) :
    Sec10RapidEntropyDecay (S := S) (K := K) z := by
  intro N
  obtain ⟨C, hC⟩ := h N
  refine ⟨max 0 C, le_max_left 0 C, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with s hs
  refine ⟨by linarith, le_trans (hC s hs) ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_right 0 C) (Real.rpow_nonneg (by linarith) _)

private lemma metricCkError_mono_k
    {Q : SmoothRiemannianMetric Sec10CylModel Sec10Cyl} {k k' : ℕ} {K : Set Sec10Cyl}
    (hk : k ≤ k') :
    metricCkError Q k K ≤ metricCkError Q k' K := by
  unfold metricCkError
  refine iSup_le fun a => iSup_le fun ha => ?_
  have ha' : a ∈ Finset.range (k' + 1) :=
    Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp ha) (Nat.succ_le_succ hk))
  exact le_iSup_of_le a (le_iSup_of_le ha' le_rfl)

/-- **`Section10.SurvivorFastChartConclusion` implies `Section10.Sec10HasCylindricalTangent`.** -/
theorem survivorFastChartConclusion_to_sec10
    {M : Type u} [TopologicalSpace M] [ChartedSpace MainE3 M]
    [IsManifold MainI3 (∞ : ℕ∞ω) M] [CompactSpace M] [T2Space M] [ConnectedSpace M]
    {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := MainI3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel S K}
    (h : SurvivorFastChartConclusion (S := S) (K := K) z) :
    Sec10HasCylindricalTangent (S := S) (K := K) z := by
  obtain ⟨_q, C, _V, _Vf, _hTan, _hq, _hSm, _hMat, _hVel, hAll⟩ := h
  refine ⟨C, ?_, ?_⟩
  · intro k R hR
    obtain ⟨s0, Cb, hCb, _hLoc, hMV, _⟩ := hAll 1 1 (max k 2) one_pos one_pos (le_max_right _ _)
    refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
    obtain ⟨δ, hδnn, hδpos, hδlt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
    have hδpos' : 0 < δ := ENNReal.ofReal_pos.mp hδpos
    obtain ⟨s1, hs1_ge, hs1_prop⟩ : ∃ s1 : ℝ, 1 ≤ s1 ∧ ∀ s ≥ s1, Cb * s ^ (-(1 : ℝ)) < δ := by
      have htend : Tendsto (fun s : ℝ => Cb * s ^ (-(1 : ℝ))) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := Cb)).mul (tendsto_rpow_neg_atTop one_pos)
      obtain ⟨s1', hs1'⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hδpos'))
      exact ⟨max 1 s1', le_max_left _ _, fun s hs => hs1' s (le_trans (le_max_right _ _) hs)⟩
    filter_upwards [Filter.eventually_ge_atTop (max (max s0 s1) (max 1 R))] with s hs
    have hs_s0 : s0 ≤ s := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hs)
    have hs_s1 : s1 ≤ s := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hs)
    have hs1_le : 1 ≤ s := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hs)
    have hRs : R ≤ s := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hs)
    have htube : tube R ⊆ tube (s ^ (1 : ℝ)) := by
      intro y hy
      simp only [tube, Set.mem_ofPred_eq, Real.rpow_one] at hy ⊢
      linarith
    have hle_k : metricCkError
        (scaledChartMetric (C s) (S.base.metric (T - Real.exp (-s))) s) k (tube R) ≤
        metricCkError
          (scaledChartMetric (C s) (S.base.metric (T - Real.exp (-s))) s) (max k 2)
          (tube (s ^ (1 : ℝ))) :=
      le_trans (metricCkError_mono_tube htube) (metricCkError_mono_k (le_max_left k 2))
    exact le_trans hle_k (le_trans (hMV s hs_s0).2.1
      (le_trans (ENNReal.ofReal_le_ofReal (hs1_prop s hs_s1).le) hδlt.le))
  · obtain ⟨s0, Cb, hCb, _hLoc, _hMV, hCent⟩ := hAll 1 1 2 one_pos one_pos le_rfl
    exact ⟨Cb, hCb, Filter.eventually_atTop.mpr ⟨s0, fun s hs => hCent s hs⟩⟩

/-- **Unconditional elimination of `IntrinsicCurvatureBounds` in `s20`.**
Using `s20`'s `(d)` `CorFastCenterBallsStatement` (which already carries the sharp exponent
`1 / 9216`), `curvDerivControlledByRicciDeriv_proved` (pointwise constant `63`),
`maxSectionalCurvatureAt_eq_maxSectionalAtG`, and `rescaledBall_mem_corFastBall`, we obtain
`IntrinsicCurvatureBounds` directly for `X.beta < 1 / 9216`. -/
theorem intrinsicCurvatureBounds_of_corFastCenterBalls
    {M : Type u} [TopologicalSpace M] [ChartedSpace MainE3 M]
    [IsManifold MainI3 (∞ : ℕ∞ω) M] [CompactSpace M] [T2Space M] [ConnectedSpace M]
    (X : CylinderExponents)
    (S : SolutionOn (I := MainI3) (M := M) (RealTimeInterval.closedOpen 0 1 one_pos))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel S K)
    (hClosed : IsClosedRicciFlowHeatKernel (S := S) (K := K))
    (hSol : IsSolutionOn (I := MainI3) S)
    (hSmooth : HasSmoothDensity (S := S) (K := K) z)
    (hFast : IsFastEndpoint (S := S) (K := K) z)
    (hBalls : CorFastCenterBallsStatement (M := M) S K z) :
    let _ : MeasurableSpace M := borel M
    let _ : BorelSpace M := ⟨rfl⟩
    ∃ J C : ℝ, 1 ≤ J ∧ 0 < C ∧ IntrinsicCurvatureBounds X S K z J C := by
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let _ : IsManifold MainI3 1 M := IsManifold.of_le (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  let _ : T3Space M := inferInstance
  obtain ⟨Cd, hCd_nn, hEv⟩ := hBalls hClosed hSol hSmooth hFast ((X.m + 1 : ℕ) : ℝ) (by positivity)
  have htend_res : Tendsto (fun s : ℝ => rescaledTime s) atTop (𝓝[<] (1 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall fun s => ?_⟩
    · have h0 : Tendsto (fun s : ℝ => (1 : ℝ) - Real.exp (-s)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (Real.tendsto_exp_neg_atTop_nhds_zero)
      simpa [rescaledTime] using h0
    · simp only [Set.mem_Iio, rescaledTime]
      linarith [Real.exp_pos (-s)]
  obtain ⟨s0, hs0⟩ := Filter.eventually_atTop.mp (htend_res.eventually hEv)
  refine ⟨max 1 s0, max 1 (63 * Cd), le_max_left _ _, by positivity, ?_⟩
  intro s hs o ho x hx
  have hs1 : 1 ≤ s := le_trans (le_max_left 1 s0) hs
  have hss0 : s0 ≤ s := le_trans (le_max_right 1 s0) hs
  have hlt1 : rescaledTime s < 1 := by
    simp only [rescaledTime]
    linarith [Real.exp_pos (-s)]
  have ho' : Sec10IsH3CenterAt (S := S) (K := K) z (rescaledTime s) o :=
    (isH3Center_iff_sec10IsH3CenterAt z hlt1.le o).mp ho
  have hx' := rescaledBall_mem_corFastBall S hs1 hx
  have hfive := (hs0 s hss0).1 o ho' x hx'
  have hcurv1 : curvDerivNorm (I := MainI3) (M := M) 1 (S.base.metric (rescaledTime s)) x ≤
      63 * ricciGradNormG (S.base.metric (rescaledTime s)) x :=
    (curvDerivControlledByRicciDeriv_proved (S.base.metric (rescaledTime s)) x).1
  have hcurv2 : curvDerivNorm (I := MainI3) (M := M) 2 (S.base.metric (rescaledTime s)) x ≤
      63 * ricciHessNormG (S.base.metric (rescaledTime s)) x :=
    (curvDerivControlledByRicciDeriv_proved (S.base.metric (rescaledTime s)) x).2
  have hexp1 : 1 - rescaledTime s = Real.exp (-s) := by simp [rescaledTime]
  have hexp32 : Real.exp (-(3 * s / 2)) = (1 - rescaledTime s) ^ (3 / 2 : ℝ) := by
    rw [hexp1, ← Real.exp_mul]; congr 1; ring
  have hexp2 : Real.exp (-(2 * s)) = (1 - rescaledTime s) ^ (2 : ℝ) := by
    rw [hexp1, ← Real.exp_mul]; congr 1; ring
  have hpow_le : (1 - rescaledTime s) ^ (1 / 9216 : ℝ) ≤ Real.exp (-(X.beta * s)) := by
    rw [hexp1, ← Real.exp_mul, Real.exp_le_exp]
    have hblt : X.beta ≤ 1 / 9216 := X.beta_lt.le
    nlinarith [hs1]
  have hsum_nonneg1 : 0 ≤ abs ((1 - rescaledTime s) * S.scalar (rescaledTime s) x - 1) :=
    abs_nonneg _
  have hsum_nonneg5 : 0 ≤ abs ((1 - rescaledTime s) ^ 2 *
      deriv (fun u => S.scalar u x) (rescaledTime s) - 1) := abs_nonneg _
  have hsum_d : abs (2 * (1 - rescaledTime s) *
        maxSectionalAtG (M := M) (S.base.metric (rescaledTime s)) x - 1) +
      (1 - rescaledTime s) ^ (3 / 2 : ℝ) * ricciGradNormG (S.base.metric (rescaledTime s)) x +
      (1 - rescaledTime s) ^ 2 * ricciHessNormG (S.base.metric (rescaledTime s)) x ≤
      Cd * (1 - rescaledTime s) ^ (1 / 9216 : ℝ) := by
    linarith [hfive]
  have habs_nn : 0 ≤ abs (2 * (1 - rescaledTime s) *
      maxSectionalAtG (M := M) (S.base.metric (rescaledTime s)) x - 1) := abs_nonneg _
  have hg1 : 0 ≤ (1 - rescaledTime s) ^ (3 / 2 : ℝ) :=
    Real.rpow_nonneg (sub_nonneg.mpr hlt1.le) _
  have hg2 : 0 ≤ (1 - rescaledTime s) ^ (2 : ℝ) := by positivity
  have hpow2 : (1 - rescaledTime s) ^ (2 : ℝ) = (1 - rescaledTime s) ^ 2 := by norm_num
  have h63_step : abs (2 * (1 - rescaledTime s) *
          maxSectionalAtG (M := M) (S.base.metric (rescaledTime s)) x - 1) +
        (1 - rescaledTime s) ^ (3 / 2 : ℝ) *
          curvDerivNorm (I := MainI3) (M := M) 1 (S.base.metric (rescaledTime s)) x +
        (1 - rescaledTime s) ^ (2 : ℝ) *
          curvDerivNorm (I := MainI3) (M := M) 2 (S.base.metric (rescaledTime s)) x ≤
      63 * (abs (2 * (1 - rescaledTime s) *
            maxSectionalAtG (M := M) (S.base.metric (rescaledTime s)) x - 1) +
          (1 - rescaledTime s) ^ (3 / 2 : ℝ) *
            ricciGradNormG (S.base.metric (rescaledTime s)) x +
          (1 - rescaledTime s) ^ 2 * ricciHessNormG (S.base.metric (rescaledTime s)) x) := by
    rw [hpow2]
    have hmul1 : (1 - rescaledTime s) ^ (3 / 2 : ℝ) *
        curvDerivNorm (I := MainI3) (M := M) 1 (S.base.metric (rescaledTime s)) x ≤
        63 * ((1 - rescaledTime s) ^ (3 / 2 : ℝ) *
          ricciGradNormG (S.base.metric (rescaledTime s)) x) := by
      calc (1 - rescaledTime s) ^ (3 / 2 : ℝ) *
            curvDerivNorm (I := MainI3) (M := M) 1 (S.base.metric (rescaledTime s)) x
          ≤ (1 - rescaledTime s) ^ (3 / 2 : ℝ) *
              (63 * ricciGradNormG (S.base.metric (rescaledTime s)) x) :=
              mul_le_mul_of_nonneg_left hcurv1 hg1
        _ = 63 * ((1 - rescaledTime s) ^ (3 / 2 : ℝ) *
              ricciGradNormG (S.base.metric (rescaledTime s)) x) := by ring
    have hmul2 : (1 - rescaledTime s) ^ 2 *
        curvDerivNorm (I := MainI3) (M := M) 2 (S.base.metric (rescaledTime s)) x ≤
        63 * ((1 - rescaledTime s) ^ 2 *
          ricciHessNormG (S.base.metric (rescaledTime s)) x) := by
      calc (1 - rescaledTime s) ^ 2 *
            curvDerivNorm (I := MainI3) (M := M) 2 (S.base.metric (rescaledTime s)) x
          ≤ (1 - rescaledTime s) ^ 2 *
              (63 * ricciHessNormG (S.base.metric (rescaledTime s)) x) :=
              mul_le_mul_of_nonneg_left hcurv2 (by positivity)
        _ = 63 * ((1 - rescaledTime s) ^ 2 *
              ricciHessNormG (S.base.metric (rescaledTime s)) x) := by ring
    linarith
  calc abs (2 * Real.exp (-s) * maxSectionalCurvatureAt (S.base.metric (rescaledTime s)) x - 1) +
        Real.exp (-(3 * s / 2)) *
          curvDerivNorm (I := MainI3) (M := M) 1 (S.base.metric (rescaledTime s)) x +
        Real.exp (-(2 * s)) *
          curvDerivNorm (I := MainI3) (M := M) 2 (S.base.metric (rescaledTime s)) x
      = abs (2 * (1 - rescaledTime s) *
            maxSectionalAtG (M := M) (S.base.metric (rescaledTime s)) x - 1) +
          (1 - rescaledTime s) ^ (3 / 2 : ℝ) *
            curvDerivNorm (I := MainI3) (M := M) 1 (S.base.metric (rescaledTime s)) x +
          (1 - rescaledTime s) ^ (2 : ℝ) *
            curvDerivNorm (I := MainI3) (M := M) 2 (S.base.metric (rescaledTime s)) x := by
          rw [maxSectionalCurvatureAt_eq_maxSectionalAtG, ← hexp1, hexp32, hexp2]
    _ ≤ 63 * (abs (2 * (1 - rescaledTime s) *
            maxSectionalAtG (M := M) (S.base.metric (rescaledTime s)) x - 1) +
          (1 - rescaledTime s) ^ (3 / 2 : ℝ) *
            ricciGradNormG (S.base.metric (rescaledTime s)) x +
          (1 - rescaledTime s) ^ 2 * ricciHessNormG (S.base.metric (rescaledTime s)) x) :=
          h63_step
    _ ≤ 63 * (Cd * (1 - rescaledTime s) ^ (1 / 9216 : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hsum_d (by norm_num)
    _ = (63 * Cd) * (1 - rescaledTime s) ^ (1 / 9216 : ℝ) := by ring
    _ ≤ max 1 (63 * Cd) * Real.exp (-(X.beta * s)) := by
          exact mul_le_mul (le_max_right _ _) hpow_le
            (Real.rpow_nonneg (sub_nonneg.mpr hlt1.le) _) (by positivity)

end H3CenterAndSec10Bridges

/-! ## Minimal Remaining Explicit Bridges, Eliminated Bridges, and Vacuity Checks -/

section BridgesAndVacuityChecks

open DifferentialGeometry.RicciFlow

/-- **Refutation of the pre-s20 `Function.Injective (F s)` hypothesis on quotient cylinders.**
If `kind ≠ CylinderType.product`, deck invariance `∀ s p, F s (kind.deck p) = F s p`
contradicts global injectivity `∀ s, Function.Injective (F s)`. Snapshot `s20` repaired
`Statements/Section14.lean:133` to quotient injectivity
`F s p = F s q ↔ p = q ∨ p = kind.deck q`. -/
theorem nonproduct_injective_hemb_absurd
    {M : Type u} (kind : CylinderType) (hk : kind ≠ CylinderType.product)
    (F : ℝ → Cylinder → M)
    (hdeck : ∀ s p, F s (kind.deck p) = F s p)
    (hinj : ∀ s, Function.Injective (F s)) : False := by
  let q0vec : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 0, 0]
  have hq0_mem : q0vec ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    simp [q0vec, Fin.sum_univ_three]
  let q0 : CylinderSphere := ⟨q0vec, hq0_mem⟩
  let p0 : Cylinder := (q0, 0)
  have hEq : kind.deck p0 = p0 := hinj 0 (hdeck 0 p0)
  have hq0_ne : -q0 ≠ q0 := by
    intro hneg
    have hcoord := congrArg (fun v : CylinderSphere => (v : EuclideanSpace ℝ (Fin 3)) 0) hneg
    have hneg0 : (↑(-q0) : EuclideanSpace ℝ (Fin 3)) 0 =
        -((q0 : EuclideanSpace ℝ (Fin 3)) 0) := rfl
    have h1 : (q0 : EuclideanSpace ℝ (Fin 3)) 0 = 1 := rfl
    linarith
  cases kind with
  | product => exact hk rfl
  | projective =>
      have h1 := congrArg Prod.fst hEq
      exact hq0_ne h1
  | reflected =>
      have h1 := congrArg Prod.fst hEq
      exact hq0_ne h1

/-- **(1/4) Rapid entropy decay vs. fast entropy decay.**
`Section09.RapidEntropyDecay` gives a one-sided asymptotic upper bound (`∀ᶠ s, D(s) ≤ C s^(-B)`),
whereas `Marking.HasFastEntropyDecay` asks for the two-sided bound `|D(s)| ≤ C s^(-N)` for
all `s ≥ 1`. -/
def RapidToFastEntropyDecayBridge (M : Type u) [TopologicalSpace M] [ChartedSpace MainE3 M]
    [IsManifold MainI3 (∞ : ℕ∞ω) M] [CompactSpace M] [T2Space M] [ConnectedSpace M] : Prop :=
  let _ : IsManifold MainI3 1 M := IsManifold.of_le (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  ∀ (b : SmoothRiemannianMetric MainI3 M) (F : FlowTo b 1)
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel F.S K),
    IsClosedRicciFlowHeatKernel (S := F.S) (K := K) →
    RapidEntropyDecay (F := F) (K := K) z →
    HasFastEntropyDecay (S := F.S) (K := K) z

/-- **(2/4) Survivor fast charts to `FastChartBounds` + scalar/center for THAT SAME chart `C`.**
Translates Section 10's `SurvivorFastChartConclusion` (`(q, C, V, Vf)`) into the `Marking.lean`
`FastChartBounds`, `IntrinsicCenterBounds`, and `IntrinsicScalarBounds` for **the exact same
chart family** `F s p = (C s).toFun p` (no fresh `F` is returned).  Joint spacetime smoothness
`HasJointChartSmoothness`, quotient-tube embedding `IsQuotientTubeEmbedding`, deck invariance,
and `Sec05RestHasUniqueCylindricalTangent` are proved **unconditionally** directly from
Section 10 (`Section10.lean:592--596`) and Section 5 (`PropBrQualitativeEntryStatement`), while
`IntrinsicCurvatureBounds` is proved unconditionally from `(d)` via
`intrinsicCurvatureBounds_of_corFastCenterBalls`. -/
def SurvivorToFastChartBridge (M : Type u) [TopologicalSpace M] [ChartedSpace MainE3 M]
    [IsManifold MainI3 (∞ : ℕ∞ω) M] [CompactSpace M] [T2Space M] [ConnectedSpace M] : Prop :=
  let _ : IsManifold MainI3 1 M := IsManifold.of_le (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  ∀ (X : CylinderExponents)
    (S : SolutionOn (I := MainI3) (M := M) (RealTimeInterval.closedOpen 0 1 one_pos))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel S K)
    (q : Sec10CylinderQuotient) (C : ℝ → Sec10CylChart M)
    (V : ℝ → (y : Sec10Cyl) → TangentSpace Sec10CylModel y)
    (Vf : ℝ → CylinderTensor 1),
    IsClosedRicciFlowHeatKernel (S := S) (K := K) →
    HasFastEntropyDecay (S := S) (K := K) z →
    Sec05RestHasCylindricalTangent (S := S) (K := K) (T := 1) (hT := one_pos)
      z q.toCylinderKind →
    (∀ s : ℝ, (C s).quotient = q) →
    SmoothChartFamily C → IsMaterialVelocity (fun v => (C v).toFun) V →
    (∀ (s : ℝ) (y : Sec10Cyl) (w : TangentSpace Sec10CylModel y),
      Vf s y (fun _ => w) =
        (scaledChartMetric (C s) (S.base.metric (1 - Real.exp (-s))) s).inner y
          (V s y - modelVelocity y) w) →
    (∀ (m N : ℝ) (k : ℕ), 0 < m → 0 < N → 2 ≤ k →
      ∃ (s0 Cb : ℝ), 0 ≤ Cb ∧
        (∃ U : Set (ℝ × Sec10Cyl), IsOpen U ∧
          Set.ofPred (fun p : ℝ × Sec10Cyl => s0 ≤ p.1 ∧ p.2 ∈ tube (p.1 ^ m)) ⊆ U ∧
          SmoothChartFamilyOn C U) ∧
        (∀ s ≥ s0,
          Sec10QuotientTubeEmbedding (C s) (s ^ m) ∧
          metricCkError
            (scaledChartMetric (C s) (S.base.metric (1 - Real.exp (-s))) s) k
            (tube (s ^ m)) ≤ ENNReal.ofReal (Cb * s ^ (-N)) ∧
          velocityCkError
            (scaledChartMetric (C s) (S.base.metric (1 - Real.exp (-s))) s) (Vf s) (k - 1)
            (tube (s ^ m)) ≤ ENNReal.ofReal (Cb * s ^ (-N))) ∧
        (∀ s ≥ s0, ∀ p : M,
          Sec10IsH3CenterAt (S := S) (K := K) z (1 - Real.exp (-s)) p →
            ∃ y : Sec10Cyl, y.2 = 0 ∧
              riemannianEDistOf (I := MainI3) (rescaledFlowMetric (S := S) s) p
                ((C s).toFun y) ≤ ENNReal.ofReal Cb)) →
    let F : ℝ → Cylinder → M := fun s p => (C s).toFun p
    let hF : ∀ s, ContMDiff CylinderModel MainI3 (∞ : ℕ∞ω) (F s) := fun s => (C s).smooth
    ∃ (hinj : ∀ s p, Function.Injective (mfderiv CylinderModel MainI3 (F s) p))
      (Zvec : ℝ → (p : Cylinder) → TangentSpace CylinderModel p)
      (Zform : ℝ → CylinderTensor 1) (J c C_b C₀ : ℝ),
      0 < J ∧ 0 < c ∧ c ≤ 1 ∧ 0 < C_b ∧ 0 ≤ C₀ ∧
      FastChartBounds X (fun t => S.base.metric t) F hF hinj Zvec Zform J c C_b ∧
      IntrinsicCenterBounds F S K z J C₀ ∧
      IntrinsicScalarBounds X S K z J C_b

/-- **(3/4) Early seed bridge.**
Extracts `(e₃)` `ProperEarlySeedData` at `z` (whose `exists_shape` now directly supplies a
smooth symmetric divergence-free variation `vField` with `𝓣(v) = 0` and `Λ(v) > 0`, consumed
without extra symmetry assumptions by `exists_symmetric_shape_variation_of_properEarlySeedData`),
approximates it inside the dense subset `V ⊆ SymmTensor02Field`, and supplies the
`ChartFunctionals` normalizing `g / T` (`func_time = T`, `func_shape = 0`), bounded by `Creg`
on the background metric, and tied to `F` via `IsChartResponseFunctionals`. -/
def EarlySeedBridge (M : Type u) [TopologicalSpace M] [ChartedSpace MainE3 M]
    [IsManifold MainI3 (∞ : ℕ∞ω) M] [CompactSpace M] [T2Space M] [ConnectedSpace M] : Prop :=
  let _ : IsManifold MainI3 1 M := IsManifold.of_le (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  ∀ (X : CylinderExponents)
    (T : ℝ) (hT : 0 < T) (g : Met MainI3 M)
    (S : SolutionOn (I := MainI3) (M := M) (RealTimeInterval.closedOpen 0 1 one_pos))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel S K)
    (kind : CylinderType) (F : ℝ → Cylinder → M)
    (hF : ∀ s, ContMDiff CylinderModel MainI3 (∞ : ℕ∞ω) (F s))
    (hinj : ∀ s p, Function.Injective (mfderiv CylinderModel MainI3 (F s) p))
    (Zvec : ℝ → (p : Cylinder) → TangentSpace CylinderModel p)
    (Zform : ℝ → CylinderTensor 1) (J c C C₀ : ℝ),
    HasCoherentChartFamilyData X S K z F hF hinj Zvec Zform J c C C₀ kind →
    S.base.metric 0 = scaleMetric T⁻¹ (inv_pos.mpr hT) g.toMetric →
    ∀ (gRef : SmoothRiemannianMetric MainI3 M)
      (V : Set (SymmTensor02Field MainI3 M)), Dense V →
      ∃ (v : SymmTensor02Field MainI3 M) (_ : v ∈ V)
        (func : ChartFunctionals MainI3 M) (Creg n : ℕ),
        v ≠ 0 ∧ 0 < Creg ∧ 0 < n ∧
        func.time g.toMetric.toSymmTensor02Field = T ∧
        func.shape g.toMetric.toSymmTensor02Field = 0 ∧
        IsChartResponseFunctionals X S kind F hF hinj c standardCutoffProfile func ∧
        1 / (n : ℝ) < |func.shape v| ∧
        FunctionalBoundedBy gRef func.time (Creg : ℝ) ∧
        FunctionalBoundedBy gRef func.shape (Creg : ℝ)

/-- **Material-graph chart bridge (separate constants/onsets, no lifted homology class).**
Packages the late-tail material graph, `C²` bound, scalar-equation coefficient bound, forced-axis
estimate, and exact deck parity with their **own** onsets and constants `(J_graph, J_coeff,
J_forced, C_graph, C_coeff, C_forced)` (`paper/generic-type-i.tex:15274--15279`).
`freeMaterialGraphChartBridge_of_lemFreeMaterialGraph` below discharges this directly from
`LemFreeMaterialGraphStatement`; the lifted reflected homology class is supplied separately by
`LemReflectedPlaneClassStatement` (`table (e)` at `paper:18141`). -/
def FreeMaterialGraphChartBridge (M : Type u) [TopologicalSpace M] [ChartedSpace MainE3 M]
    [IsManifold MainI3 (∞ : ℕ∞ω) M] [CompactSpace M] [T2Space M] [ConnectedSpace M] : Prop :=
  let _ : IsManifold MainI3 1 M := IsManifold.of_le (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  ∀ (X : CylinderExponents)
    (S : SolutionOn (I := MainI3) (M := M) (RealTimeInterval.closedOpen 0 1 one_pos))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel S K) (F : ℝ → Cylinder → M)
    (hF : ∀ s, ContMDiff CylinderModel MainI3 (∞ : ℕ∞ω) (F s))
    (hinj : ∀ s p, Function.Injective (mfderiv CylinderModel MainI3 (F s) p))
    (Zvec : ℝ → (p : Cylinder) → TangentSpace CylinderModel p)
    (Zform : ℝ → CylinderTensor 1)
    (J0 c0 C0 C1 : ℝ) (kind : CylinderType),
    0 < J0 → 0 < c0 → 0 ≤ C0 → 0 ≤ C1 →
    HasCoherentChartFamilyData X S K z F hF hinj Zvec Zform J0 c0 C0 C1 kind →
    ∃ (J_graph J_coeff J_forced C_graph C_coeff C_forced : ℝ) (φ : ℝ → SphereTensor 0),
      J0 ≤ J_graph ∧ J0 ≤ J_coeff ∧ J0 ≤ J_forced ∧
      0 ≤ C_graph ∧ 0 ≤ C_coeff ∧ 0 ≤ C_forced ∧
      (∀ J' : ℝ, J_graph ≤ J' → IsMaterialGraph X F J' c0 φ C_graph) ∧
      GraphC2Bound X J_graph φ C_graph ∧
      ScalarCoeffBound X J_coeff c0 Zvec φ C_coeff ∧
      ForcedAxisBound X J_forced c0 (fun s p => dilationVec p + Zvec s p) φ C_forced ∧
      (kind = CylinderType.projective →
        ∀ (s : ℝ), J_graph ≤ s → ∀ (q : CylinderSphere),
          tensor0Fun (φ s) (sphereAntipode q) = tensor0Fun (φ s) q) ∧
      (kind = CylinderType.reflected →
        ∀ (s : ℝ), J_graph ≤ s → ∀ (q : CylinderSphere),
          tensor0Fun (φ s) (sphereAntipode q) = -tensor0Fun (φ s) q)

/-- **Direct discharge of `FreeMaterialGraphChartBridge` from `LemFreeMaterialGraphStatement`**
with separate graph/coefficient/forced-path constants and onsets (`s36`–`s37`), preserving
`ScalarCoeffBound X J_coeff c0 Zvec φ C_coeff` and without packing `ReflectedPlaneClass` into
the graph lemma. -/
theorem freeMaterialGraphChartBridge_of_lemFreeMaterialGraph
    (hLem : LemFreeMaterialGraphStatement.{u})
    (M : Type u) [TopologicalSpace M] [ChartedSpace MainE3 M]
    [IsManifold MainI3 (∞ : ℕ∞ω) M] [CompactSpace M] [T2Space M] [ConnectedSpace M] :
    FreeMaterialGraphChartBridge M := by
  let _ : IsManifold MainI3 1 M := IsManifold.of_le (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  intro X S K z F hF hinj Zvec Zform J0 c0 C0 C1 kind hJ0 hc0 hC0 hC1 hcoh
  obtain ⟨J_graph, J_coeff, J_forced, C_graph, C_coeff, C_forced, SigmaSet, φ,
    hJg, hJc, hJf, hCg, hCc, hCf, hSig, _, hTube, hMem, hUniq, hC2, hCoeff, hForced,
    _, _, _, hProj, hReflOdd, _⟩ :=
    hLem M X S K z F hF hinj Zvec Zform J0 c0 C0 C1 kind hJ0 hc0 hC0 hC1 hcoh
  refine ⟨J_graph, J_coeff, J_forced, C_graph, C_coeff, C_forced, φ,
    hJg, hJc, hJf, hCg, hCc, hCf, ?_, hC2, hCoeff, hForced, hProj, hReflOdd⟩
  intro J' hJ'
  have hSig' : SigmaSet = materialSurface X F J' c0 := hSig J' hJ'
  refine ⟨fun s hs q => ⟨hTube s (hJ'.trans hs) q, hSig' ▸ hMem s (hJ'.trans hs) q⟩,
    fun s hs p hp q hq hFq => ?_⟩
  have hax : axial q = tensor0Fun (φ s) q.1 :=
    hUniq s (hJ'.trans hs) p (hSig'.symm ▸ hp) q hq hFq
  rw [hax, sub_self, abs_zero]
  have hs_pos : 0 < s := lt_of_lt_of_le (lt_of_lt_of_le hJ0 hJg) (hJ'.trans hs)
  exact mul_nonneg hCg (Real.rpow_nonneg hs_pos.le _)

/-- **Unconditional shrinking of chart tube radius (`c' ≤ c` monotonicity).** -/
theorem shrinkChartTubeRadius_proved
    {M : Type u} [TopologicalSpace M] [ChartedSpace MainE3 M]
    [IsManifold MainI3 (∞ : ℕ∞ω) M] [T2Space M]
    (X : CylinderExponents) (g : ℝ → SmoothRiemannianMetric MainI3 M)
    (F : ℝ → Cylinder → M) (hF : ∀ s, ContMDiff CylinderModel MainI3 (∞ : ℕ∞ω) (F s))
    (hinj : ∀ s p, Function.Injective (mfderiv CylinderModel MainI3 (F s) p))
    (Zvec : ℝ → (p : Cylinder) → TangentSpace CylinderModel p)
    (Zform : ℝ → CylinderTensor 1) {J c C c' : ℝ}
    (hc'pos : 0 < c') (hc'le : c' ≤ c)
    (hbounds : FastChartBounds X g F hF hinj Zvec Zform J c C) :
    FastChartBounds X g F hF hinj Zvec Zform J c' C := by
  let _ : IsManifold MainI3 1 M := IsManifold.of_le (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  have hcpos : 0 < c := lt_of_lt_of_le hc'pos hc'le
  have hspow_pos : ∀ s : ℝ, J ≤ s → 0 < s ^ X.m := fun s hs =>
    pos_of_mul_pos_right (hbounds.1 s hs) hcpos.le
  have hsub : ∀ s : ℝ, J ≤ s → axialTube c' X.m s ⊆ axialTube c X.m s := by
    intro s hs p hp
    simp only [axialTube, Set.mem_ofPred_eq] at hp ⊢
    exact lt_of_lt_of_le hp (mul_le_mul_of_nonneg_right hc'le (hspow_pos s hs).le)
  have hsub_slab : ∀ s : ℝ, J ≤ s → axialTube c X.m s ⊆ cylinderSlab (c * s ^ X.m) := by
    intro s _ p hp
    simp only [axialTube, cylinderSlab, Set.mem_ofPred_eq] at hp ⊢
    exact hp.le
  refine ⟨fun s hs => mul_pos hc'pos (hspow_pos s hs), hbounds.2.1, ?_, ?_, ?_⟩
  · intro s hs
    refine le_trans ?_ (hbounds.2.2.1 s hs)
    apply Real.sSup_le
    · rintro r ⟨a, ha, x, hx, rfl⟩
      have hx_big : x ∈ axialTube c X.m s := hsub s hs hx
      refine le_csSup ?_ ⟨a, ha, x, hx_big, rfl⟩
      refine ⟨CheegerGromovCompactness.metricDerivNormSupOn (I := CylinderModel) (M := Cylinder)
        (cylinderSlab (c * s ^ X.m)) X.k
        (chartPullback (I := MainI3) (M := M) g (F s) (hF s) (hinj s) s)
        cylinderMetric cylinderMetric, ?_⟩
      rintro y ⟨b, hb, z, hz, rfl⟩
      exact CheegerGromovCompactness.derivNorm_le_sup (isCompact_cylinderSlab (c * s ^ X.m)) hb
        (chartPullback (I := MainI3) (M := M) g (F s) (hF s) (hinj s) s)
        cylinderMetric cylinderMetric (hsub_slab s hs hz)
    · exact CheegerGromovCompactness.metricDerivNormSupOn_nonneg _ _ _ _ _
  · intro s hs
    refine le_trans ?_ (hbounds.2.2.2.1 s hs)
    apply Real.sSup_le
    · rintro r ⟨x, hx, rfl⟩
      have hx_big : x ∈ axialTube c X.m s := hsub s hs hx
      have hcont : Continuous (fun y : Cylinder => oneFormCNorm (X.k - 1) (Zform s) y) := by
        unfold oneFormCNorm
        refine continuous_finsetSum _ fun a _ => Real.continuous_sqrt.comp ?_
        exact DifferentialGeometry.Tensor0SBundle.normSq0S_cont cylinderMetric
          (CheegerGromovCompactness.iterCov cylinderMetric 1 (Zform s) a)
      obtain ⟨B, hB⟩ := (isCompact_cylinderSlab (c * s ^ X.m)).exists_bound_of_continuousOn
        hcont.continuousOn
      refine le_csSup ⟨B, ?_⟩ ⟨x, hx_big, rfl⟩
      rintro y ⟨z, hz, rfl⟩
      have hnn : 0 ≤ oneFormCNorm (X.k - 1) (Zform s) z :=
        Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
      have hle := hB z (hsub_slab s hs hz)
      rwa [Real.norm_of_nonneg hnn] at hle
    · apply Real.sSup_nonneg
      rintro r ⟨_, _, rfl⟩
      exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  · intro s hs p hp
    exact hbounds.2.2.2.2 s hs p (hsub s hs hp)

/-- **Pointwise `C^0` bound from `GraphC2Bound`.** -/
theorem graphC2_c0_bound_proved (X : CylinderExponents) (J : ℝ) (φ : ℝ → SphereTensor 0) (C : ℝ)
    (hφ : GraphC2Bound X J φ C) {s : ℝ} (hs : J ≤ s) (q : CylinderSphere) :
    abs (tensor0Fun (φ s) q) ≤ C * s ^ (-X.P) := by
  refine le_trans ?_ (hφ s hs)
  have h0 : abs (tensor0Fun (φ s) q) =
      Real.sqrt (normSq0S (I := 𝓡 2) sphereMetric q 0 (φ s q)) := by
    obtain ⟨basis, hON⟩ := DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis
      (I := 𝓡 2) sphereMetric q
    have hsum := DifferentialGeometry.Tensor0SBundle.normSq0S_identity_eq_sum_sq
      (I := 𝓡 2) sphereMetric q 0 basis
      (DifferentialGeometry.Tensor0SBundle.metricInverseInBasis_of_orthonormal
        (I := 𝓡 2) sphereMetric basis hON) (φ s q)
    have hfin : (∑ slots : Fin 0 → Fin (Module.finrank ℝ (TangentSpace (𝓡 2) q)),
        (DifferentialGeometry.Tensor0SBundle.component0S
          (I := 𝓡 2) basis (φ s q) slots) ^ 2) = (tensor0Fun (φ s) q) ^ 2 := by
      rw [Fintype.sum_unique]
      congr 1
      rw [DifferentialGeometry.Tensor0SBundle.component0S_apply]
      unfold tensor0Fun
      congr 1
      ext i
      exact Fin.elim0 i
    rw [hsum, hfin, Real.sqrt_sq_eq_abs]
  have hle_sum : Real.sqrt (normSq0S (I := 𝓡 2) sphereMetric q 0 (φ s q)) ≤
      sphereCNorm 2 (φ s) q := by
    unfold sphereCNorm
    have hmem : 0 ∈ Finset.range (2 + 1) := by decide
    have hterm : Real.sqrt (normSq0S (I := 𝓡 2) sphereMetric q 0 (φ s q)) =
        Real.sqrt (normSq0S (I := 𝓡 2) sphereMetric q (0 + 0)
          (CheegerGromovCompactness.iterCov (I := 𝓡 2) sphereMetric 0 (φ s) 0 q)) := rfl
    rw [hterm]
    exact Finset.single_le_sum
      (f := fun a : ℕ => Real.sqrt (normSq0S (I := 𝓡 2) sphereMetric q (0 + a)
        (CheegerGromovCompactness.iterCov (I := 𝓡 2) sphereMetric 0 (φ s) a q)))
      (fun _ _ => Real.sqrt_nonneg _) hmem
  have hcont : Continuous (fun z : CylinderSphere => sphereCNorm 2 (φ s) z) := by
    unfold sphereCNorm
    refine continuous_finsetSum _ fun a _ => Real.continuous_sqrt.comp ?_
    exact DifferentialGeometry.Tensor0SBundle.normSq0S_cont sphereMetric
      (CheegerGromovCompactness.iterCov (I := 𝓡 2) sphereMetric 0 (φ s) a)
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  have hbdd : BddAbove (fun r : ℝ => ∃ z : CylinderSphere, r = sphereCNorm 2 (φ s) z) := by
    refine ⟨B, ?_⟩
    rintro r ⟨z, rfl⟩
    have hnn : 0 ≤ sphereCNorm 2 (φ s) z :=
      Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    have hle := hB z (Set.mem_univ z)
    rwa [Real.norm_of_nonneg hnn] at hle
  exact le_trans h0.le (le_trans hle_sum (le_csSup hbdd ⟨q, rfl⟩))

/-- **Dense nonzero evaluation for nonzero continuous linear functionals on
`SymmTensor02Field`.** -/
theorem dense_symmTensor_nonzero_of_continuous
    {M : Type u} [TopologicalSpace M] [ChartedSpace MainE3 M]
    [IsManifold MainI3 (∞ : ℕ∞ω) M] [CompactSpace M] [T2Space M]
    (V : Set (SymmTensor02Field MainI3 M)) (hV : Dense V)
    (Lfun : SymmTensor02Field MainI3 M →ₗ[ℝ] ℝ)
    (hLcont : Continuous Lfun) (hLne : Lfun ≠ 0) :
    ∃ v ∈ V, Lfun v ≠ 0 := by
  have hne0 : ∃ w : SymmTensor02Field MainI3 M, Lfun w ≠ 0 := by
    by_contra h
    push Not at h
    exact hLne (LinearMap.ext fun x => h x)
  obtain ⟨w, hw⟩ := hne0
  let S : Set (SymmTensor02Field MainI3 M) := fun v => Lfun v ≠ 0
  have hopen : IsOpen S := isOpen_ne.preimage hLcont
  obtain ⟨v, hvS, hvV⟩ := hV.inter_open_nonempty S hopen ⟨w, hw⟩
  exact ⟨v, hvV, hvS⟩

/-- **Restriction of continuous linear `ProperEarlySeedData` functionals to `ChartFunctionals`.** -/
def chartFunctionals_of_properEarlySeedData
    {M : Type u} [TopologicalSpace M] [ChartedSpace MainE3 M]
    [IsManifold MainI3 (∞ : ℕ∞ω) M]
    [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] [T2Space M] [T3Space M]
    {T : ℝ} {hT : 0 < T}
    {S : SolutionOn (I := MainI3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel (S := S) (K := K)}
    (D : ProperEarlySeedData (M := M) (S := S) K z) : ChartFunctionals MainI3 M where
  time :=
    { toFun := fun A => D.Tfun (fun x => A.toTensor0SField x)
      map_add' := fun A B => by
        have h : (fun x => (A + B).toTensor0SField x) =
            (1 : ℝ) • (fun x => A.toTensor0SField x) +
              (1 : ℝ) • (fun x => B.toTensor0SField x) := by
          ext x; simp
        rw [h, D.T_linear, one_mul, one_mul]
      map_smul' := fun c A => by
        have h : (fun x => (c • A).toTensor0SField x) =
            c • (fun x => A.toTensor0SField x) + (0 : ℝ) • (0 : InitialTensor M) := by
          ext x; simp
        rw [h, D.T_linear, zero_mul, add_zero]
        rfl }
  shape :=
    { toFun := fun A => D.Lfun (fun x => A.toTensor0SField x)
      map_add' := fun A B => by
        have h : (fun x => (A + B).toTensor0SField x) =
            (1 : ℝ) • (fun x => A.toTensor0SField x) +
              (1 : ℝ) • (fun x => B.toTensor0SField x) := by
          ext x; simp
        rw [h, D.L_linear, one_mul, one_mul]
      map_smul' := fun c A => by
        have h : (fun x => (c • A).toTensor0SField x) =
            c • (fun x => A.toTensor0SField x) + (0 : ℝ) • (0 : InitialTensor M) := by
          ext x; simp
        rw [h, D.L_linear, zero_mul, add_zero]
        rfl }
  reflectedCoeff :=
    if D.tangent = .reflected then
      { toFun := fun A => D.cfun (fun x => A.toTensor0SField x)
        map_add' := fun A B => by
          have h : (fun x => (A + B).toTensor0SField x) =
              (1 : ℝ) • (fun x => A.toTensor0SField x) +
                (1 : ℝ) • (fun x => B.toTensor0SField x) := by
            ext x; simp
          rw [h, D.c_linear, one_mul, one_mul]
        map_smul' := fun c A => by
          have h : (fun x => (c • A).toTensor0SField x) =
              c • (fun x => A.toTensor0SField x) + (0 : ℝ) • (0 : InitialTensor M) := by
            ext x; simp
          rw [h, D.c_linear, zero_mul, add_zero]
          rfl }
    else 0

/-- Map a `CylinderType` to Section 10's `Sec10CylinderQuotient`. -/
def CylinderType.toSec10CylinderQuotient (k : CylinderType) : Sec10CylinderQuotient :=
  match k with
  | .product => .product
  | .projective => .untwisted
  | .reflected => .reflected

/-- Inverse map from Section 10's `Sec10CylinderQuotient` to `CylinderType`. -/
def Sec10CylinderQuotient.toCylinderType (q : Sec10CylinderQuotient) : CylinderType :=
  match q with
  | .product => .product
  | .untwisted => .projective
  | .reflected => .reflected

@[simp] theorem Sec10CylinderQuotient.toCylinderType_toSec10CylinderQuotient
    (q : Sec10CylinderQuotient) : q.toCylinderType.toSec10CylinderQuotient = q := by
  cases q <;> rfl

@[simp] theorem CylinderType.toSec10CylinderQuotient_toCylinderType
    (k : CylinderType) : k.toSec10CylinderQuotient.toCylinderType = k := by
  cases k <;> rfl

private lemma cylinderModelMetric_eq_cylinderMetric :
    cylinderModelMetric = cylinderMetric := by
  apply SmoothRiemannianMetric.ext_inner
  rintro ⟨y, s⟩ u w
  let u1 : TangentSpace (𝓡 2) y := u.1
  let w1 : TangentSpace (𝓡 2) y := w.1
  let u2 : ℝ := u.2
  let w2 : ℝ := w.2
  have hL : cylinderModelMetric.inner (y, s) u w =
      2 * (DifferentialGeometry.Geometry.roundMetric
        (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner y u1 w1 + u2 * w2 := by
    have heuc : (euclideanMetric (E := ℝ)).inner (y, s).2 u.2 w.2 = u2 * w2 := by
      change (euclideanMetric (E := ℝ)).inner s
        (show TangentSpace 𝓘(ℝ, ℝ) s from u2)
        (show TangentSpace 𝓘(ℝ, ℝ) s from w2) = u2 * w2
      rw [DifferentialGeometry.euclideanMetric_inner]
      change w2 * u2 = u2 * w2
      exact mul_comm w2 u2
    rw [cylinderModelMetric, DifferentialGeometry.Geometry.roundThreeCylinderShrinkerMetric,
      SmoothRiemannianMetric.prod_inner,
      DifferentialGeometry.Geometry.roundTwoSphereShrinkerMetric,
      DifferentialGeometry.Geometry.roundSphereShrinkerMetric,
      scaleMetric_inner (v := u1) (w := w1),
      DifferentialGeometry.Geometry.roundSphereShrinkerRadius_sq (by decide : 2 ≤ 2), heuc]
    norm_num
  have hR : cylinderMetric.inner (y, s) u w =
      2 * (DifferentialGeometry.Geometry.roundMetric
        (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner y u1 w1 + u2 * w2 := by
    rw [cylinderMetric, DifferentialGeometry.Geometry.Metric.roundCylinderMetric_inner]
    change 2 * inner ℝ (DifferentialGeometry.Geometry.dIncl y u1)
        (DifferentialGeometry.Geometry.dIncl y w1) + u2 * w2 = _
    rw [← DifferentialGeometry.Geometry.roundMetric_inner y u1 w1]
  exact hL.trans hR.symm

/-- Smooth pullback of a smooth `(0,2)`-tensor field along any smooth map `Cylinder → M`. -/
noncomputable def pullbackTensor02Field
    {M : Type u} [TopologicalSpace M] [ChartedSpace MainE3 M]
    [IsManifold MainI3 (∞ : ℕ∞ω) M] [IsManifold MainI3 1 M] [T2Space M]
    (f : Cylinder → M) (hf : ContMDiff CylinderModel MainI3 ∞ f)
    (A : Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := MainE3) (H := MainE3)
      (I := MainI3) (M := M) (n := (∞ : WithTop ℕ∞)) 2) :
    EarlySeedField 2 := by
  let _ : IsManifold CylinderModel 1 Cylinder :=
    IsManifold.of_le (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  let _ := Tensor0SBundle.tensor0SBundleTopology (I := CylinderModel) (M := Cylinder) 2
  refine ⟨fun y => TensorLieDeriv.mpullbackTensor0S (I := CylinderModel) (M := Cylinder)
    (I' := MainI3) (M' := M) f (fun x => A x) y, ?_⟩
  intro x0
  rw [contMDiffAt_section]
  let coords : Cylinder → Tensor0SBundle.Tensor0SModel 2 ℝ CylE := fun y =>
    ((trivializationAt (Tensor0SBundle.Tensor0SModel 2 ℝ CylE)
      (fun y : Cylinder => Tensor0SBundle.Tensor0SSpace 2 CylinderModel y) x0)
        ⟨y, TensorLieDeriv.mpullbackTensor0S (I := CylinderModel) (M := Cylinder)
          (I' := MainI3) (M' := M) f (fun x => A x) y⟩).2
  let e := trivializationAt CylE (TangentSpace CylinderModel : Cylinder → Type _) x0
  let e' := trivializationAt MainE3 (TangentSpace MainI3 : M → Type _) (f x0)
  let B : M → Tensor0SBundle.Tensor0SModel 2 ℝ MainE3 := fun z =>
    ((trivializationAt (Tensor0SBundle.Tensor0SModel 2 ℝ MainE3)
      (fun z : M => Tensor0SBundle.Tensor0SSpace 2 MainI3 z) (f x0)) ⟨z, A z⟩).2
  let D : Cylinder → (CylE →L[ℝ] MainE3) := fun y =>
    inTangentCoordinates CylinderModel MainI3 id f (mfderiv CylinderModel MainI3 f) x0 y
  have hB_at : ContMDiffAt MainI3 𝓘(ℝ, Tensor0SBundle.Tensor0SModel 2 ℝ MainE3) ∞ B (f x0) := by
    have hsec := A.contMDiff (f x0)
    rw [contMDiffAt_section] at hsec
    exact hsec
  have hBf : ContMDiffAt CylinderModel 𝓘(ℝ, Tensor0SBundle.Tensor0SModel 2 ℝ MainE3) ∞
      (fun y => B (f y)) x0 := hB_at.comp x0 (hf x0)
  have hD : ContMDiffAt CylinderModel 𝓘(ℝ, CylE →L[ℝ] MainE3) ∞ D x0 :=
    (hf x0).mfderiv_const (I := CylinderModel) (I' := MainI3) le_rfl
  let bC := DifferentialGeometry.Tensor.Coordinates.chartModelBasis CylE
  let bM := DifferentialGeometry.Tensor.Coordinates.chartModelBasis MainE3
  have hcoords : ∀ sigma : Fin 2 → Fin (Module.finrank ℝ CylE),
      ContMDiffAt CylinderModel 𝓘(ℝ, ℝ) ∞
        (fun y => DifferentialGeometry.Tensor.Coordinates.eval0SContinuousLinearEquiv
          (E := CylE) 2 (coords y) sigma) x0 := by
    intro sigma
    let w0 : CylE := bC (sigma 0)
    let w1 : CylE := bC (sigma 1)
    let gExpr : Cylinder → ℝ := fun y =>
      ∑ i : Fin (Module.finrank ℝ MainE3), ∑ j : Fin (Module.finrank ℝ MainE3),
        (bM.repr (D y w0) i) * (bM.repr (D y w1) j) *
        (B (f y) (fun k : Fin 2 => if k = 0 then bM i else bM j))
    have hg : ContMDiffAt CylinderModel 𝓘(ℝ, ℝ) ∞ gExpr x0 := by
      refine ContMDiffAt.sum fun i _ => ContMDiffAt.sum fun j _ => ?_
      have hc0 : ContMDiffAt CylinderModel 𝓘(ℝ, ℝ) ∞
          (fun y => bM.repr (D y w0) i) x0 :=
        ((bM.coord i).toContinuousLinearMap.contMDiffAt.comp x0
          ((ContinuousLinearMap.apply ℝ MainE3 w0).contMDiffAt.comp x0 hD))
      have hc1 : ContMDiffAt CylinderModel 𝓘(ℝ, ℝ) ∞
          (fun y => bM.repr (D y w1) j) x0 :=
        ((bM.coord j).toContinuousLinearMap.contMDiffAt.comp x0
          ((ContinuousLinearMap.apply ℝ MainE3 w1).contMDiffAt.comp x0 hD))
      let evIJ : Tensor0SBundle.Tensor0SModel 2 ℝ MainE3 →L[ℝ] ℝ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun T => T (fun k : Fin 2 => if k = 0 then bM i else bM j)
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
      have hT : ContMDiffAt CylinderModel 𝓘(ℝ, ℝ) ∞ (fun y => evIJ (B (f y))) x0 :=
        evIJ.contMDiffAt.comp x0 hBf
      exact (hc0.mul hc1).mul hT
    refine hg.congr_of_eventuallyEq ?_
    have hy0 : ∀ᶠ y in 𝓝 x0, y ∈ e.baseSet :=
      e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt CylE (TangentSpace CylinderModel) x0)
    have hfy0 : ∀ᶠ y in 𝓝 x0, f y ∈ e'.baseSet :=
      (hf x0).continuousAt
        (e'.open_baseSet.mem_nhds
          (mem_baseSet_trivializationAt MainE3 (TangentSpace MainI3) (f x0)))
    filter_upwards [hy0, hfy0] with y hy hfy
    rw [DifferentialGeometry.Tensor.Coordinates.eval0SContinuousLinearEquiv_apply]
    dsimp only [coords]
    rw [Tensor0SBundle.Tensor0SSpace.trivializationAt_apply (𝕜 := ℝ) (I := CylinderModel)]
    have hpull : TensorLieDeriv.mpullbackTensor0S (I := CylinderModel) (M := Cylinder)
        (I' := MainI3) (M' := M) f (fun x => A x) y
        (fun k => e.symmL ℝ y (bC (sigma k))) =
        A (f y) (fun k => mfderiv CylinderModel MainI3 f y (e.symmL ℝ y (bC (sigma k)))) := rfl
    rw [hpull]
    have hD_map : ∀ v : CylE,
        e'.symmL ℝ (f y) (D y v) = mfderiv CylinderModel MainI3 f y (e.symmL ℝ y v) := by
      intro v
      change e'.symmL ℝ (f y)
        (e'.continuousLinearMapAt ℝ (f y)
          (mfderiv CylinderModel MainI3 f y (e.symmL ℝ y v))) = _
      rw [e'.symmL_continuousLinearMapAt (R := ℝ) hfy]
    have hB_eq : ∀ u0 u1 : MainE3,
        B (f y) (fun k : Fin 2 => if k = 0 then u0 else u1) =
          A (f y) (fun k : Fin 2 => e'.symmL ℝ (f y) (if k = 0 then u0 else u1)) := by
      intro u0 u1
      exact Tensor0SBundle.Tensor0SSpace.trivializationAt_apply (𝕜 := ℝ) (I := MainI3)
        (x₀ := f x0) (x := f y) 2 (A (f y)) _
    have hleft : A (f y) (fun k => mfderiv CylinderModel MainI3 f y (e.symmL ℝ y (bC (sigma k)))) =
        B (f y) (fun k : Fin 2 => if k = 0 then D y w0 else D y w1) := by
      rw [hB_eq]
      congr 1
      funext k
      fin_cases k
      · exact (hD_map w0).symm
      · exact (hD_map w1).symm
    rw [hleft]
    let bil : MainE3 →ₗ[ℝ] MainE3 →ₗ[ℝ] ℝ :=
      { toFun := fun u =>
          { toFun := fun w => B (f y) ![u, w]
            map_add' := fun w₁ w₂ => by
              have h := (B (f y)).map_update_add ![u, w₁] 1 w₁ w₂
              have h1 : Function.update ![u, w₁] (1 : Fin 2) (w₁ + w₂) = ![u, w₁ + w₂] := by
                ext k; fin_cases k <;> rfl
              have h2 : Function.update ![u, w₁] (1 : Fin 2) w₁ = ![u, w₁] := by
                ext k; fin_cases k <;> rfl
              have h3 : Function.update ![u, w₁] (1 : Fin 2) w₂ = ![u, w₂] := by
                ext k; fin_cases k <;> rfl
              simpa [h1, h2, h3] using h
            map_smul' := fun c w => by
              have h := (B (f y)).map_update_smul ![u, w] 1 c w
              have h1 : Function.update ![u, w] (1 : Fin 2) (c • w) = ![u, c • w] := by
                ext k; fin_cases k <;> rfl
              have h2 : Function.update ![u, w] (1 : Fin 2) w = ![u, w] := by
                ext k; fin_cases k <;> rfl
              simpa [h1, h2] using h }
        map_add' := fun u₁ u₂ => by
          ext w
          have h := (B (f y)).map_update_add ![u₁, w] 0 u₁ u₂
          have h1 : Function.update ![u₁, w] (0 : Fin 2) (u₁ + u₂) = ![u₁ + u₂, w] := by
            ext k; fin_cases k <;> rfl
          have h2 : Function.update ![u₁, w] (0 : Fin 2) u₁ = ![u₁, w] := by
            ext k; fin_cases k <;> rfl
          have h3 : Function.update ![u₁, w] (0 : Fin 2) u₂ = ![u₂, w] := by
            ext k; fin_cases k <;> rfl
          change B (f y) ![u₁ + u₂, w] = B (f y) ![u₁, w] + B (f y) ![u₂, w]
          simpa [h1, h2, h3] using h
        map_smul' := fun c u => by
          ext w
          have h := (B (f y)).map_update_smul ![u, w] 0 c u
          have h1 : Function.update ![u, w] (0 : Fin 2) (c • u) = ![c • u, w] := by
            ext k; fin_cases k <;> rfl
          have h2 : Function.update ![u, w] (0 : Fin 2) u = ![u, w] := by
            ext k; fin_cases k <;> rfl
          change B (f y) ![c • u, w] = c • B (f y) ![u, w]
          simpa [h1, h2] using h }
    have hvec_eq : (fun k : Fin 2 => if k = 0 then D y w0 else D y w1) = ![D y w0, D y w1] := by
      funext k; fin_cases k <;> rfl
    rw [hvec_eq]
    change bil (D y w0) (D y w1) = gExpr y
    nth_rw 1 [← bM.sum_repr (D y w0), ← bM.sum_repr (D y w1)]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hvec : (![bM i, bM j] : Fin 2 → MainE3) =
        fun k : Fin 2 => if k = 0 then bM i else bM j := by
      funext k; fin_cases k <;> rfl
    change bM.repr (D y w1) j * (bM.repr (D y w0) i * B (f y) ![bM i, bM j]) = _
    rw [hvec]
    ring
  have hPi : ContMDiffAt CylinderModel
      𝓘(ℝ, (Fin 2 → Fin (Module.finrank ℝ CylE)) → ℝ) ∞
      (fun y => DifferentialGeometry.Tensor.Coordinates.eval0SContinuousLinearEquiv
        (E := CylE) 2 (coords y)) x0 :=
    contMDiffAt_pi_space.mpr hcoords
  have hres := (DifferentialGeometry.Tensor.Coordinates.eval0SContinuousLinearEquiv
    (E := CylE) 2).symm.toContinuousLinearMap.contMDiffAt.comp x0 hPi
  simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply] using hres

/-- Discharges the quotient compatibility `D.tangent = kind.toSec10CylinderQuotient` directly
from the endpoint certificate's `charts_quotient` and `charts_embedding` together with
`IsQuotientTubeEmbedding` whenever `(D.charts.chart s).toFun = F s` eventually. -/
theorem properEarlySeedData_tangent_eq_of_quotientTubeEmbedding
    {M : Type u} [TopologicalSpace M] [ChartedSpace MainE3 M]
    [IsManifold MainI3 (∞ : ℕ∞ω) M]
    [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] [T2Space M] [T3Space M]
    {X : CylinderExponents}
    {S : SolutionOn (I := MainI3) (M := M) (RealTimeInterval.closedOpen 0 1 one_pos)}
    {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel (S := S) (K := K)}
    (D : ProperEarlySeedData (M := M) (S := S) K z)
    {kind : CylinderType} {F : ℝ → Cylinder → M} {J c : ℝ} (hc : 0 < c)
    (h_chart : ∀ᶠ s in atTop, (D.charts.chart s).toFun = F s)
    (hQemb : IsQuotientTubeEmbedding X F J c kind) :
    D.tangent = kind.toSec10CylinderQuotient := by
  have hev : ∀ᶠ s in atTop,
      (D.charts.chart s).toFun = F s ∧
      Sec10QuotientTubeEmbedding (D.charts.chart s) (s ^ D.charts.m0) ∧
      J ≤ s ∧ 0 < s := by
    filter_upwards [h_chart, D.charts_embedding, Filter.eventually_ge_atTop J,
      Filter.eventually_gt_atTop (0 : ℝ)] with s h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨s, hfun, hEmbD, hJs, hspos⟩ := hev.exists
  have hcm_pos : 0 < c * s ^ X.m := mul_pos hc (pow_pos hspos _)
  have hdm_pos : 0 < s ^ D.charts.m0 := Real.rpow_pos_of_pos hspos _
  let R : ℝ := min ((c * s ^ X.m) / 2) (s ^ D.charts.m0)
  have hR_pos : 0 < R := lt_min (half_pos hcm_pos) hdm_pos
  have hR_lt_c : R < c * s ^ X.m :=
    lt_of_le_of_lt (min_le_left _ _) (half_lt_self hcm_pos)
  have hR_le_d : R ≤ s ^ D.charts.m0 := min_le_right _ _
  have hEmbR : Sec10QuotientTubeEmbedding (D.charts.chart s) R :=
    sec10QuotientTubeEmbedding_mono hR_le_d hEmbD
  have hQ := hQemb s hJs
  let ω0vec : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 0, 0]
  have hω0_mem : ω0vec ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    simp [ω0vec, Fin.sum_univ_three]
  let ω0 : CylinderSphere := ⟨ω0vec, hω0_mem⟩
  have hω0_ne : -ω0 ≠ ω0 := by
    intro hneg
    have hcoord := congrArg (fun v : CylinderSphere => (v : EuclideanSpace ℝ (Fin 3)) 0) hneg
    have hneg0 : (↑(-ω0) : EuclideanSpace ℝ (Fin 3)) 0 =
        -((ω0 : EuclideanSpace ℝ (Fin 3)) 0) := rfl
    have h1 : (ω0 : EuclideanSpace ℝ (Fin 3)) 0 = 1 := rfl
    linarith
  have hp0_tube : (ω0, (0 : ℝ)) ∈ tube R := by simp [tube, hR_pos.le]
  have hpR_tube : (ω0, R) ∈ tube R := by simp [tube, abs_of_pos hR_pos]
  have hact0_tube : (-ω0, (0 : ℝ)) ∈ tube R := by simp [tube, hR_pos.le]
  have hactR_tube : (-ω0, R) ∈ tube R := by simp [tube, abs_of_pos hR_pos]
  have hp0_ax : (ω0, (0 : ℝ)) ∈ axialTube c X.m s := by simp [axialTube, axial, hcm_pos]
  have hpR_ax : (ω0, R) ∈ axialTube c X.m s := by
    simp [axialTube, axial, abs_of_pos hR_pos, hR_lt_c]
  have hact0_ax : (-ω0, (0 : ℝ)) ∈ axialTube c X.m s := by simp [axialTube, axial, hcm_pos]
  have hactR_ax : (-ω0, R) ∈ axialTube c X.m s := by
    simp [axialTube, axial, abs_of_pos hR_pos, hR_lt_c]
  have hqC : (D.charts.chart s).quotient = D.tangent := D.charts_quotient s
  cases hdt : D.tangent <;> cases kind
  · rfl
  · have heq : (D.charts.chart s).toFun (-ω0, 0) = (D.charts.chart s).toFun (ω0, 0) := by
      have hc' := hQ.1 (ω0, 0) hp0_ax
      simpa [CylinderType.deck, projectiveMap, hfun] using hc'
    rcases (hEmbR (-ω0, 0) hact0_tube (ω0, 0) hp0_tube).mp heq with h | h
    · exact absurd (congrArg Prod.fst h) hω0_ne
    · rw [hqC, hdt] at h
      exact absurd (congrArg Prod.fst h) hω0_ne
  · have heq : (D.charts.chart s).toFun (-ω0, 0) = (D.charts.chart s).toFun (ω0, 0) := by
      have hc' := hQ.1 (ω0, 0) hp0_ax
      simpa [CylinderType.deck, reflectedMap, hfun] using hc'
    rcases (hEmbR (-ω0, 0) hact0_tube (ω0, 0) hp0_tube).mp heq with h | h
    · exact absurd (congrArg Prod.fst h) hω0_ne
    · rw [hqC, hdt] at h
      exact absurd (congrArg Prod.fst h) hω0_ne
  · have heq : F s (-ω0, 0) = F s (ω0, 0) := by
      have hc' := (D.charts.chart s).equivariant (ω0, 0)
      rw [hqC, hdt] at hc'
      simpa [Sec10CylinderQuotient.act, hfun] using hc'
    rcases (hQ.2.1 (-ω0, 0) hact0_ax (ω0, 0) hp0_ax).mp heq with h | h
    · exact absurd (congrArg Prod.fst h) hω0_ne
    · exact absurd (congrArg Prod.fst h) hω0_ne
  · rfl
  · have heq : F s (-ω0, R) = F s (ω0, R) := by
      have hc' := (D.charts.chart s).equivariant (ω0, R)
      rw [hqC, hdt] at hc'
      simpa [Sec10CylinderQuotient.act, hfun] using hc'
    rcases (hQ.2.1 (-ω0, R) hactR_ax (ω0, R) hpR_ax).mp heq with h | h
    · exact absurd (congrArg Prod.fst h) hω0_ne
    · have hsnd := congrArg Prod.snd h
      simp [CylinderType.deck, reflectedMap] at hsnd
      linarith
  · have heq : F s (-ω0, 0) = F s (ω0, 0) := by
      have hc' := (D.charts.chart s).equivariant (ω0, 0)
      rw [hqC, hdt] at hc'
      simpa [Sec10CylinderQuotient.act, hfun] using hc'
    rcases (hQ.2.1 (-ω0, 0) hact0_ax (ω0, 0) hp0_ax).mp heq with h | h
    · exact absurd (congrArg Prod.fst h) hω0_ne
    · exact absurd (congrArg Prod.fst h) hω0_ne
  · have heq : (D.charts.chart s).toFun (-ω0, R) = (D.charts.chart s).toFun (ω0, R) := by
      have hc' := hQ.1 (ω0, R) hpR_ax
      simpa [CylinderType.deck, projectiveMap, hfun] using hc'
    rcases (hEmbR (-ω0, R) hactR_tube (ω0, R) hpR_tube).mp heq with h | h
    · exact absurd (congrArg Prod.fst h) hω0_ne
    · rw [hqC, hdt] at h
      have hsnd := congrArg Prod.snd h
      simp [Sec10CylinderQuotient.act] at hsnd
      linarith
  · rfl

private theorem isChartResponseFunctionals_of_properEarlySeedData_aux
    {M : Type u} [TopologicalSpace M] [ChartedSpace MainE3 M]
    [IsManifold MainI3 (∞ : ℕ∞ω) M] [IsManifold MainI3 1 M]
    [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] [T2Space M] [T3Space M]
    {X : CylinderExponents}
    {S : SolutionOn (I := MainI3) (M := M) (RealTimeInterval.closedOpen 0 1 one_pos)}
    {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel (S := S) (K := K)}
    (D : ProperEarlySeedData (M := M) (S := S) K z)
    (hm : D.charts.m0 = (X.m : ℝ))
    {kind : CylinderType} (h_kind : D.tangent = kind.toSec10CylinderQuotient)
    {F : ℝ → Cylinder → M}
    (hF : ∀ s, ContMDiff CylinderModel MainI3 ∞ (F s))
    (hinj : ∀ s p, Function.Injective (mfderiv CylinderModel MainI3 (F s) p))
    (h_chart : ∀ᶠ s in atTop, (D.charts.chart s).toFun = F s) :
    IsChartResponseFunctionals X S kind F hF hinj 1 standardCutoffProfile
      (chartFunctionals_of_properEarlySeedData D) := by
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  have h_cutoff : ∀ᶠ s in atTop, D.charts.cutoff s = standardCutoffProfile.scaled X 1 s :=
    D.cutoff_eventually_eq_scaled hm
  have h_time : ∀ A : SymmTensor02Field MainI3 M,
      (chartFunctionals_of_properEarlySeedData D).time A =
        D.Tfun (fun x => A.toTensor0SField x) := fun _ => rfl
  have h_shape : ∀ A : SymmTensor02Field MainI3 M,
      (chartFunctionals_of_properEarlySeedData D).shape A =
        D.Lfun (fun x => A.toTensor0SField x) := fun _ => rfl
  have hRic_eq : (fun x : M => ((2 : ℝ) • ricciSymmTensor (S.base.metric 0)).toTensor0SField x) =
      (2 : ℝ) • metricRicci (I := MainI3) (M := M) (S.base.metric 0) := by
    ext x v; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h_time, hRic_eq, D.T_translation]
  · rw [h_shape, hRic_eq, D.L_translation]
  · intro hnot
    have hne : D.tangent ≠ .reflected := by
      rw [h_kind]
      cases kind <;> simp_all [CylinderType.isReflected, CylinderType.toSec10CylinderQuotient]
    simp [chartFunctionals_of_properEarlySeedData, hne]
  · intro Y hY hY_eq
    have hY' : ∀ (x : M) (u w : TangentSpace MainI3 x),
        (fun z => hY.toTensor0SField z) x (vec2 u w) =
          DifferentialGeometry.RicciFlow.Linearized.brendleH
            (I := MainI3) (S.base.metric 0) Y x u w := by
      intro x u w
      have hY_apply_eq : hY.toTensor0SField x (vec2 u w) = hY.apply x u w := by
        dsimp [SymmTensor02Field.apply]
        congr 1
        funext i
        fin_cases i <;> rfl
      exact hY_apply_eq.trans (hY_eq x u w)
    exact ⟨(h_time hY).trans (D.T_lie Y _ hY'), (h_shape hY).trans (D.L_lie Y _ hY')⟩
  · intro v W hW0
    let W13 : LinRicDeTurckSolution (S := S) (fun x => v.toTensor0SField x) :=
      { h := W.h
        hField := W.hField
        hField_eq := fun t ht x => W.hField_eq t ht.2 x
        symm := W.symm
        normSq_continuousOn := W.normSq_continuousOn
        frameCompSmooth := W.frameCompSmooth
        equation := W.equation
        initial := funext fun x => hW0 x
        pullbackField := fun C s =>
          Real.exp s • pullbackTensor02Field C.toFun C.smooth (W.hField (1 - Real.exp (-s)))
        pullbackField_eq := fun C s y => by
          change Real.exp s • TensorLieDeriv.mpullbackTensor0S (I := CylinderModel) (M := Cylinder)
              (I' := MainI3) (M' := M) C.toFun (fun x => W.hField (1 - Real.exp (-s)) x) y =
            Real.exp s • TensorLieDeriv.mpullbackTensor0S (I := Sec10CylModel) (M := Sec10Cyl)
              (I' := I3) (M' := M) C.toFun (fun x => W.h (1 - Real.exp (-s)) x) y
          have hlt : 1 - Real.exp (-s) < 1 := sub_lt_self 1 (Real.exp_pos (-s))
          have hfeq : (fun x : M => W.hField (1 - Real.exp (-s)) x) =
              fun x : M => W.h (1 - Real.exp (-s)) x := funext (W.hField_eq _ hlt)
          rw [hfeq] }
    have hQ : ∀ᶠ s in atTop,
        scaledChartMetric (D.charts.chart s) (S.base.metric (1 - Real.exp (-s))) s =
          chartPullback (I := MainI3) (M := M) (fun t => S.base.metric t)
            (F s) (hF s) (hinj s) s := by
      filter_upwards [h_chart] with s hc
      apply SmoothRiemannianMetric.ext_inner
      intro y u w
      rw [scaledChartMetric, scaleMetric_inner, chartMetric,
        DifferentialGeometry.localPullMetric_inner,
        chartPullback, Bundle.ContMDiffRiemannianMetric.pullback_inner,
        rescaledMetric, scaleMetric_inner, hc]
      rfl
    have hK : ∀ᶠ s in atTop,
        earlySeedPullbackOf (S := S) W13.toSolvesLichnerowiczHeat (D.charts.chart s) s =
          cylPullbackTensor (M := M) W.h (F s) s := by
      filter_upwards [h_chart] with s hc
      funext y
      simp only [earlySeedPullbackOf, earlySeedPullback, cylPullbackTensor, rescaledTime, hc]
      rfl
    have h_l2 : earlySeedL2Inner = cylL2Inner := by
      funext A B
      simp only [earlySeedL2Inner, cylL2Inner, cylinderModelMetric_eq_cylinderMetric]
    have h_e0 : earlySeedE0 = cylE0 := by
      funext y
      simp only [earlySeedE0, cylE0, earlySeedDx2, cylAxialTensor,
        cylinderModelMetric_eq_cylinderMetric]
    have h_e1 : earlySeedE1 = cylE1 := by
      funext y
      simp only [earlySeedE1, cylE1, h_e0]
    have h_e2 : earlySeedE2 = cylE2 := by
      funext y
      simp only [earlySeedE2, cylE2, h_e0]
    have h_ricci : ∀ Q : SmoothRiemannianMetric CylinderModel Cylinder,
        earlySeedRicciProfile Q = cylRicciProfile Q := fun _ => rfl
    have h_time_coeff : ∀ᶠ s in atTop,
        earlySeedTimeCoeff (S := S) D.charts W13 s =
          cylACoeff (chartPullback (I := MainI3) (fun t => S.base.metric t) (F s) (hF s)
            (hinj s) s) (standardCutoffProfile.scaled X 1 s)
            (cylPullbackTensor (M := M) W.h (F s) s) := by
      filter_upwards [h_cutoff, hQ, hK] with s hcs hQs hKs
      simp only [earlySeedTimeCoeff, earlySeedTimeCoeffWith, earlySeedACoeff, cylACoeff,
        hcs, hQs, hKs, h_l2, h_e0, h_ricci]
    have h_lam : earlyLambda D.tangent = cylLambda kind := by
      rw [h_kind]
      cases kind <;> rfl
    have h_shape_coeff : ∀ᶠ s in atTop,
        earlySeedShapeCoeff (S := S) D.tangent D.charts W13 s =
          cylLCoeff kind (cylProjV
            (chartPullback (I := MainI3) (fun t => S.base.metric t) (F s) (hF s) (hinj s) s)
            (standardCutoffProfile.scaled X 1 s) (cylPullbackTensor (M := M) W.h (F s) s)) := by
      filter_upwards [h_cutoff, hQ, hK] with s hcs hQs hKs
      simp only [earlySeedShapeCoeff, earlySeedShapeCoeffWith, earlySeedLCoeff, cylLCoeff,
        earlySeedV, cylProjV, earlySeedACoeff, cylACoeff, hcs, hQs, hKs, h_l2,
        h_e0, h_e1, h_e2, h_ricci, h_kind]
      cases kind <;> rfl
    have h_dx2 : earlySeedDx2 = cylAxialTensor := rfl
    have h_c_coeff : ∀ᶠ s in atTop,
        earlySeedCCoeff
          (earlySeedV
            (scaledChartMetric (D.charts.chart s) (S.base.metric (1 - Real.exp (-s))) s)
            (D.charts.cutoff s)
            (earlySeedPullbackOf (S := S) W13.toSolvesLichnerowiczHeat (D.charts.chart s) s)) =
          cylCCoeff (cylProjV
            (chartPullback (I := MainI3) (fun t => S.base.metric t) (F s) (hF s) (hinj s) s)
            (standardCutoffProfile.scaled X 1 s) (cylPullbackTensor (M := M) W.h (F s) s)) := by
      filter_upwards [h_cutoff, hQ, hK] with s hcs hQs hKs
      simp only [earlySeedCCoeff, cylCCoeff, earlySeedV, cylProjV, earlySeedACoeff, cylACoeff,
        hcs, hQs, hKs, h_l2, h_e0, h_dx2, h_ricci]
    have ht : Tendsto (fun s : ℝ => Real.exp (-s) *
        cylACoeff (chartPullback (I := MainI3) (fun t => S.base.metric t) (F s) (hF s)
          (hinj s) s) (standardCutoffProfile.scaled X 1 s)
          (cylPullbackTensor (M := M) W.h (F s) s))
        atTop (𝓝 (D.Tfun (fun x => v.toTensor0SField x))) := by
      refine (D.timeCoeff_tendsto W13).congr' ?_
      filter_upwards [h_time_coeff] with s hs
      simp only [hs]
    have hs : Tendsto (fun s : ℝ => Real.exp (-(cylLambda kind) * s) *
        cylLCoeff kind (cylProjV
          (chartPullback (I := MainI3) (fun t => S.base.metric t) (F s) (hF s) (hinj s) s)
          (standardCutoffProfile.scaled X 1 s) (cylPullbackTensor (M := M) W.h (F s) s)))
        atTop (𝓝 (D.Lfun (fun x => v.toTensor0SField x))) := by
      refine (D.shapeCoeff_tendsto W13).congr' ?_
      filter_upwards [h_shape_coeff] with s hs
      simp only [hs, h_lam]
    rw [← h_time v] at ht
    rw [← h_shape v] at hs
    refine ⟨ht, hs, fun hrefl => ?_⟩
    have hdt : D.tangent = .reflected := by
      rw [h_kind]
      cases kind <;> simp_all [CylinderType.isReflected, CylinderType.toSec10CylinderQuotient]
    have hc_val : (chartFunctionals_of_properEarlySeedData D).reflectedCoeff v =
        D.cfun (fun x => v.toTensor0SField x) := by
      simp [chartFunctionals_of_properEarlySeedData, hdt]
    rw [hc_val]
    refine (D.cCoeff_tendsto hdt W13).congr' ?_
    filter_upwards [h_c_coeff] with s hs
    simp only [hs, h_lam]

/-- **Derivation of `IsChartResponseFunctionals` from Section 13's endpoint-indexed
`ProperEarlySeedData`** (`Statements/Section13.lean`): the quotient compatibility
`D.tangent = kind.toSec10CylinderQuotient` is discharged from `D.charts_quotient`,
`D.charts_embedding`, and `IsQuotientTubeEmbedding`; the cutoff compatibility is discharged from
`D.charts_cutoff_standard` (`D.cutoff_eventually_eq_scaled hm`); and the functionals are
`chartFunctionals_of_properEarlySeedData D` directly. -/
theorem isChartResponseFunctionals_of_properEarlySeedData
    {M : Type u} [TopologicalSpace M] [ChartedSpace MainE3 M]
    [IsManifold MainI3 (∞ : ℕ∞ω) M] [IsManifold MainI3 1 M]
    [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] [T2Space M] [T3Space M]
    {X : CylinderExponents}
    {S : SolutionOn (I := MainI3) (M := M) (RealTimeInterval.closedOpen 0 1 one_pos)}
    {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel (S := S) (K := K)}
    (D : ProperEarlySeedData (M := M) (S := S) K z)
    (hm : D.charts.m0 = (X.m : ℝ))
    {kind : CylinderType} {F : ℝ → Cylinder → M} {J : ℝ}
    (hF : ∀ s, ContMDiff CylinderModel MainI3 ∞ (F s))
    (hinj : ∀ s p, Function.Injective (mfderiv CylinderModel MainI3 (F s) p))
    (h_chart : ∀ᶠ s in atTop, (D.charts.chart s).toFun = F s)
    (hQemb : IsQuotientTubeEmbedding X F J 1 kind) :
    IsChartResponseFunctionals X S kind F hF hinj 1 standardCutoffProfile
      (chartFunctionals_of_properEarlySeedData D) :=
  isChartResponseFunctionals_of_properEarlySeedData_aux D hm
    (properEarlySeedData_tangent_eq_of_quotientTubeEmbedding D one_pos h_chart hQemb)
    hF hinj h_chart

/-- **Direct chart-response derivation on the endpoint's own chart `(D.charts.chart s).toFun`**:
discharges ALL compatibility assumptions (`h_kind`, `h_chart`, `h_cutoff`, `h_time`, `h_shape`)
directly from the endpoint-indexed `ProperEarlySeedData` certificate `D`. -/
theorem isChartResponseFunctionals_of_properEarlySeedData_self
    {M : Type u} [TopologicalSpace M] [ChartedSpace MainE3 M]
    [IsManifold MainI3 (∞ : ℕ∞ω) M] [IsManifold MainI3 1 M]
    [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] [T2Space M] [T3Space M]
    {X : CylinderExponents}
    {S : SolutionOn (I := MainI3) (M := M) (RealTimeInterval.closedOpen 0 1 one_pos)}
    {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel (S := S) (K := K)}
    (D : ProperEarlySeedData (M := M) (S := S) K z)
    (hm : D.charts.m0 = (X.m : ℝ)) :
    IsChartResponseFunctionals X S D.tangent.toCylinderType
      (fun s => (D.charts.chart s).toFun)
      (fun s => (D.charts.chart s).smooth)
      (fun s p => by
        rw [← ((D.charts.chart s).localDiff).mfderivToContinuousLinearEquiv_coe (by simp)]
        exact (((D.charts.chart s).localDiff).mfderivToContinuousLinearEquiv (by simp) p).injective)
      1 standardCutoffProfile (chartFunctionals_of_properEarlySeedData D) :=
  isChartResponseFunctionals_of_properEarlySeedData_aux D hm
    (D.tangent.toCylinderType_toSec10CylinderQuotient).symm
    (fun s => (D.charts.chart s).smooth)
    (fun s p => by
      rw [← ((D.charts.chart s).localDiff).mfderivToContinuousLinearEquiv_coe (by simp)]
      exact (((D.charts.chart s).localDiff).mfderivToContinuousLinearEquiv (by simp) p).injective)
    (Filter.Eventually.of_forall fun _ => rfl)

/-- **Direct symmetric shape-variation extraction from `ProperEarlySeedData.exists_shape`**:
packages `D.exists_shape` directly as a `SymmTensor02Field MainI3 M` without assuming
symmetry separately, yielding `v ≠ 0`, `time v = 0`, and `0 < shape v` for
`chartFunctionals_of_properEarlySeedData D`. -/
theorem exists_symmetric_shape_variation_of_properEarlySeedData
    {M : Type u} [TopologicalSpace M] [ChartedSpace MainE3 M]
    [IsManifold MainI3 (∞ : ℕ∞ω) M] [IsManifold MainI3 1 M]
    [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M] [T2Space M] [T3Space M]
    {S : SolutionOn (I := MainI3) (M := M) (RealTimeInterval.closedOpen 0 1 one_pos)}
    {K : M → ℝ → M → ℝ → ℝ} {z : TerminalKernel (S := S) (K := K)}
    (D : ProperEarlySeedData (M := M) (S := S) K z) :
    ∃ v : SymmTensor02Field MainI3 M,
      v ≠ 0 ∧
      DifferentialGeometry.RicciFlow.covDiv0SField (I := MainI3) (S.base.metric 0)
        v.toTensor0SField = 0 ∧
      (chartFunctionals_of_properEarlySeedData D).time v = 0 ∧
      0 < (chartFunctionals_of_properEarlySeedData D).shape v := by
  obtain ⟨vField, hsymm, hdiv, hT, hLpos⟩ := D.exists_shape
  let v : SymmTensor02Field MainI3 M :=
    { toTensor0SField := vField
      symm' := fun x u w => by
        have h1 : (![u, w] : Fin 2 → TangentSpace MainI3 x) = vec2 u w := by
          funext i; fin_cases i <;> rfl
        have h2 : (![w, u] : Fin 2 → TangentSpace MainI3 x) = vec2 w u := by
          funext i; fin_cases i <;> rfl
        rw [h1, h2]
        exact hsymm x u w }
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hL0 : (chartFunctionals_of_properEarlySeedData D).shape v = 0 := by
      rw [hv0, map_zero]
    have hLval : (chartFunctionals_of_properEarlySeedData D).shape v =
        D.Lfun (fun x => vField x) := rfl
    linarith
  exact ⟨v, hv_ne, hdiv, hT, hLpos⟩

/-- **Unconditional Lipschitz bound for smooth `SphereTensor 0` functions on `S²_{√2}`**
(via `exists_lipschitz_constant_of_smooth_compact_support` on compact `CylinderSphere`). -/
theorem sphere_graph_lipschitz_proved
    (f : SphereTensor 0) :
    ∃ Creg : ℕ, 0 < Creg ∧
      ∀ q q' : CylinderSphere,
        |tensor0Fun f q - tensor0Fun f q'| ≤
          (Creg : ℝ) * (riemannianEDistOf (I := 𝓡 2) sphereMetric q q').toReal := by
  have hcont : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) (∞ : ℕ∞ω) (tensor0Fun f) := by
    intro q₀
    have h0 := Tensor0SBundle.tensor0SField_eval_cmdAt_slots (I := 𝓡 2) (M := CylinderSphere)
      f (x₀ := q₀) (fun a : Fin 0 => a.elim0) (fun a => a.elim0)
    exact h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
      dsimp [tensor0Fun]
      congr 1
      funext a
      exact a.elim0)
  have hcomp : RiemannianMetricComplete (I := 𝓡 2) sphereMetric :=
    RiemannianMetricComplete.of_compact sphereMetric
  have _ : ConnectedSpace CylinderSphere :=
    Subtype.connectedSpace (isConnected_sphere (E := EuclideanSpace ℝ (Fin 3))
      (by rw [← Module.finrank_eq_rank]; norm_num) 0 zero_le_one)
  obtain ⟨K, hK⟩ := exists_lipschitz_constant_of_smooth_compact_support
    (I := 𝓡 2) (M := CylinderSphere) sphereMetric hcomp hcont (HasCompactSupport.of_compactSpace _)
  let Creg : ℕ := max (Nat.ceil (K : ℝ)) 1
  have hCreg_pos : 0 < Creg := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨Creg, hCreg_pos, fun q q' => ?_⟩
  have hed : edist (tensor0Fun f q) (tensor0Fun f q') ≤
      (K : ℝ≥0∞) * riemannianEDistOf (I := 𝓡 2) sphereMetric q q' := hK q q'
  have hne : riemannianEDistOf (I := 𝓡 2) sphereMetric q q' ≠ ⊤ :=
    riemannianEDistOf_ne_top (I := 𝓡 2) sphereMetric q q'
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hne) hed
  rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg, ENNReal.toReal_mul, ENNReal.coe_toReal,
    Real.dist_eq] at hreal
  have hKC : (K : ℝ) ≤ (Creg : ℝ) := by
    calc (K : ℝ) ≤ (Nat.ceil (K : ℝ) : ℝ) := Nat.le_ceil _
      _ ≤ (Creg : ℝ) := by exact_mod_cast le_max_left (Nat.ceil (K : ℝ)) 1
  exact hreal.trans (mul_le_mul_of_nonneg_right hKC ENNReal.toReal_nonneg)

end BridgesAndVacuityChecks

section ComponentRestrictionAndMainReduction

/-- Component-restriction interface between closed manifolds `N` and their clopen connected
components `C`. -/
def ComponentRestrictionBridge
    (N : Type u) [TopologicalSpace N] [ChartedSpace MainE3 N]
    [IsManifold MainI3 (∞ : ℕ∞ω) N] [CompactSpace N] [T2Space N] : Prop :=
  letI : IsManifold MainI3 1 N :=
    IsManifold.of_le (I := MainI3) (M := N) (n := (∞ : ℕ∞ω)) (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  ∀ (C : TopologicalSpace.Opens N), Nonempty C → IsClosed (C : Set N) → IsConnected (C : Set N) →
    (∀ S : Set (Met MainI3 C), IsMeagre S →
      IsMeagre (Set.ofPred fun g : Met MainI3 N =>
        ({ toMetric := g.toMetric.restrictOpen C } : Met MainI3 C) ∈ S)) ∧
    (∀ (g : Met MainI3 N) (p : ℕ → N) (t : ℕ → ℝ),
      HasTypeIISingularity (I := MainI3) (M := N) g.toMetric →
      (∀ j, t j ∈ Set.Ico 0 (maximalTime (I := MainI3) (M := N) g.toMetric).toReal) →
      (∀ j, p j ∈ (C : Set N)) →
      Tendsto (fun j =>
        ((maximalTime (I := MainI3) (M := N) g.toMetric).toReal - t j) *
          curvatureNormAt (I := MainI3) (M := N) g.toMetric (t j) (p j)) atTop atTop →
      HasTypeIISingularity (I := MainI3) (M := C) (g.toMetric.restrictOpen C))

private def restrictOpenSymmTensor
    {N : Type u} [TopologicalSpace N] [ChartedSpace MainE3 N] [IsManifold MainI3 (∞ : ℕ∞ω) N]
    [IsManifold MainI3 1 N]
    (C : TopologicalSpace.Opens N) (A : SymmTensor02Field MainI3 N) :
    SymmTensor02Field MainI3 C where
  toTensor0SField := restrictOpen0S (I := MainI3) 2 (V := C) A.toTensor0SField
  symm' x v w := A.symm (x : N) v w

private lemma restrictOpenSymmTensor_apply
    {N : Type u} [TopologicalSpace N] [ChartedSpace MainE3 N] [IsManifold MainI3 (∞ : ℕ∞ω) N]
    [IsManifold MainI3 1 N] (C : TopologicalSpace.Opens N) (A : SymmTensor02Field MainI3 N)
    (x : C) (v w : TangentSpace MainI3 x) :
    (restrictOpenSymmTensor C A).apply x v w = A.apply (x : N) v w := rfl

private lemma restrictOpenSymmTensor_sub
    {N : Type u} [TopologicalSpace N] [ChartedSpace MainE3 N] [IsManifold MainI3 (∞ : ℕ∞ω) N]
    [IsManifold MainI3 1 N] (C : TopologicalSpace.Opens N) (A B : SymmTensor02Field MainI3 N) :
    restrictOpenSymmTensor C (A - B) =
      restrictOpenSymmTensor C A - restrictOpenSymmTensor C B := by
  apply SymmTensor02Field.ext_apply
  intro x v w
  exact (restrictOpenSymmTensor_apply C (A - B) x v w).trans
    ((SymmTensor02Field.apply_sub A B (x : N) v w).trans
      (SymmTensor02Field.apply_sub (restrictOpenSymmTensor C A) (restrictOpenSymmTensor C B)
        x v w).symm)

private def clopenSubtypeRetract
    {N : Type u} [TopologicalSpace N] [ChartedSpace MainE3 N] [IsManifold MainI3 (∞ : ℕ∞ω) N]
    (C : TopologicalSpace.Opens N) (_hC_cl : IsClosed (C : Set N)) (x₀ : N) (hx₀ : x₀ ∈ C) :
    N → C := by
  classical
  exact fun x => if hx : x ∈ (C : Set N) then ⟨x, hx⟩ else ⟨x₀, hx₀⟩

private lemma contMDiffAt_clopenSubtypeRetract
    {N : Type u} [TopologicalSpace N] [ChartedSpace MainE3 N] [IsManifold MainI3 (∞ : ℕ∞ω) N]
    (C : TopologicalSpace.Opens N) (hC_cl : IsClosed (C : Set N))
    (x₀ : N) (hx₀ : x₀ ∈ C) :
    ContMDiffAt MainI3 MainI3 (∞ : ℕ∞ω) (clopenSubtypeRetract C hC_cl x₀ hx₀) x₀ := by
  classical
  let r := clopenSubtypeRetract C hC_cl x₀ hx₀
  have hC_open : IsOpen (C : Set N) := C.isOpen
  have hrx₀ : r x₀ = ⟨x₀, hx₀⟩ := by
    dsimp only [r, clopenSubtypeRetract]
    split_ifs with h'
    · rfl
    · exact absurd hx₀ h'
  have hcont : ContinuousAt r x₀ := by
    rw [ContinuousAt, tendsto_nhds]
    intro W hW hx₀W
    refine mem_nhds_iff.mpr ⟨Subtype.val '' W, ?_,
      hC_open.isOpenEmbedding_subtypeVal.isOpenMap _ hW, ?_⟩
    · intro x ⟨y, hyW, hyx⟩
      have hxC : x ∈ (C : Set N) := hyx ▸ y.2
      have hrx : r x = y := by
        dsimp only [r, clopenSubtypeRetract]
        split_ifs
        exact Subtype.ext hyx.symm
      change r x ∈ W
      rw [hrx]
      exact hyW
    · exact ⟨r x₀, hx₀W, congrArg Subtype.val hrx₀⟩
  rw [contMDiffAt_iff]
  refine ⟨hcont, ?_⟩
  have hpre_eq : extChartAt MainI3 (r x₀) = extChartAt MainI3 (⟨x₀, hx₀⟩ : C) := by rw [hrx₀]
  rw [hpre_eq]
  have hev : (fun z : MainE3 =>
      extChartAt MainI3 (⟨x₀, hx₀⟩ : C) (r ((extChartAt MainI3 x₀).symm z))) =ᶠ[
        𝓝 (extChartAt MainI3 x₀ x₀)] id := by
    have hmem_src : (extChartAt MainI3 x₀).symm ⁻¹' (C : Set N) ∈
        𝓝 (extChartAt MainI3 x₀ x₀) := by
      have hc : ContinuousAt (chartAt MainE3 x₀).symm (chartAt MainE3 x₀ x₀) :=
        (chartAt MainE3 x₀).continuousAt_symm (mem_chart_target MainE3 x₀)
      refine hc.preimage_mem_nhds (hC_open.mem_nhds ?_)
      rwa [(chartAt MainE3 x₀).left_inv (mem_chart_source MainE3 x₀)]
    have hmem_tgt : (extChartAt MainI3 x₀).target ∈ 𝓝 (extChartAt MainI3 x₀ x₀) :=
      extChartAt_target_mem_nhds x₀
    filter_upwards [hmem_src, hmem_tgt] with z hzC hzt
    have hr_val : r ((extChartAt MainI3 x₀).symm z) = ⟨(extChartAt MainI3 x₀).symm z, hzC⟩ := by
      dsimp only [r, clopenSubtypeRetract]
      split_ifs with h'
      · rfl
      · exact absurd hzC h'
    rw [hr_val]
    have hchart : extChartAt MainI3 (⟨x₀, hx₀⟩ : C) ⟨(extChartAt MainI3 x₀).symm z, hzC⟩ =
        extChartAt MainI3 x₀ ((extChartAt MainI3 x₀).symm z) := by
      simp only [extChartAt, TopologicalSpace.Opens.chartAt_eq]
      rfl
    rw [hchart, (extChartAt MainI3 x₀).right_inv hzt, id_eq]
  exact ((contDiffAt_id (𝕜 := ℝ) (x := extChartAt MainI3 x₀ x₀)).congr_of_eventuallyEq
    hev).contDiffWithinAt

open Classical in
private def glueSymmTensorFun
    {N : Type u} [TopologicalSpace N] [ChartedSpace MainE3 N] [IsManifold MainI3 (∞ : ℕ∞ω) N]
    [IsManifold MainI3 1 N]
    (C : TopologicalSpace.Opens N)
    (B : SymmTensor02Field MainI3 C) (A0 : SymmTensor02Field MainI3 N) (x : N) :
    Tensor0SBundle.Tensor0SSpace 2 MainI3 x :=
  if hx : x ∈ (C : Set N) then
    Tensor0SBundle.Tensor0SSpace.ofModel (I := MainI3) (x := x)
      (Tensor0SBundle.Tensor0SSpace.toModel (B.toTensor0SField ⟨x, hx⟩))
  else A0.toTensor0SField x

open Classical in
private def glueSymmTensor
    {N : Type u} [TopologicalSpace N] [ChartedSpace MainE3 N] [IsManifold MainI3 (∞ : ℕ∞ω) N]
    [IsManifold MainI3 1 N] [T2Space N]
    (C : TopologicalSpace.Opens N) (hC_cl : IsClosed (C : Set N))
    (B : SymmTensor02Field MainI3 C) (A0 : SymmTensor02Field MainI3 N) :
    SymmTensor02Field MainI3 N where
  toTensor0SField := by
    let _ := Tensor0SBundle.tensor0SBundleTopology (𝕜 := ℝ) (E := MainE3) (H := MainE3)
      (I := MainI3) (M := N) 2
    refine
      { toFun := glueSymmTensorFun C B A0
        contMDiff_toFun := ?_ }
    intro x₀
    rw [Bundle.contMDiffAt_section]
    by_cases hx₀ : x₀ ∈ (C : Set N)
    · have hr := contMDiffAt_clopenSubtypeRetract C hC_cl x₀ hx₀
      have hB := B.toTensor0SField.contMDiff_toFun ⟨x₀, hx₀⟩
      rw [Bundle.contMDiffAt_section] at hB
      have hrx₀ : clopenSubtypeRetract C hC_cl x₀ hx₀ x₀ = ⟨x₀, hx₀⟩ := by
        dsimp only [clopenSubtypeRetract]
        split_ifs
        rfl
      have hB' : ContMDiffAt MainI3 𝓘(ℝ, Tensor0SModel 2 ℝ MainE3) (∞ : ℕ∞ω)
          (fun y : C =>
            (trivializationAt (Tensor0SModel 2 ℝ MainE3)
              (fun y : C => Tensor0SSpace 2 MainI3 y) ⟨x₀, hx₀⟩
              ⟨y, B.toTensor0SField y⟩).2)
          (clopenSubtypeRetract C hC_cl x₀ hx₀ x₀) := by
        rw [hrx₀]
        exact hB
      have hcomp := hB'.comp x₀ hr
      refine hcomp.congr_of_eventuallyEq ?_
      have hnb1 : (C : Set N) ∈ 𝓝 x₀ := C.isOpen.mem_nhds hx₀
      have hnb2 : (chartAt MainE3 x₀).source ∈ 𝓝 x₀ :=
        (chartAt MainE3 x₀).open_source.mem_nhds (mem_chart_source MainE3 x₀)
      filter_upwards [hnb1, hnb2] with x hx hxs
      have hdif2 : clopenSubtypeRetract C hC_cl x₀ hx₀ x = ⟨x, hx⟩ := by
        dsimp only [clopenSubtypeRetract]
        split_ifs
        rfl
      have hdif1 : glueSymmTensorFun C B A0 x =
          Tensor0SBundle.Tensor0SSpace.ofModel (I := MainI3) (x := x)
            (Tensor0SBundle.Tensor0SSpace.toModel (B.toTensor0SField ⟨x, hx⟩)) := by
        dsimp only [glueSymmTensorFun]
        split_ifs
        rfl
      dsimp only [Function.comp_def]
      rw [hdif1, hdif2]
      have hsrc : (⟨x, hx⟩ : C) ∈ (chartAt MainE3 (⟨x₀, hx₀⟩ : C)).source := by
        rw [TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source]
        exact hxs
      have hL := TangentBundle.symmL_trivializationAt_eq_core (I := MainI3) hsrc
      have hR := TangentBundle.symmL_trivializationAt_eq_core (I := MainI3) hxs
      change ContinuousMultilinearMap.compContinuousLinearMap
          (Tensor0SBundle.tensor0SSpaceFiberContinuousLinearEquiv (I := MainI3) 2 x
            (Tensor0SBundle.Tensor0SSpace.ofModel (I := MainI3) (x := x)
              (Tensor0SBundle.Tensor0SSpace.toModel (B.toTensor0SField ⟨x, hx⟩))))
          (fun _ => (trivializationAt MainE3 (TangentSpace MainI3 (M := N)) x₀).symmL ℝ x) =
        ContinuousMultilinearMap.compContinuousLinearMap
          (Tensor0SBundle.tensor0SSpaceFiberContinuousLinearEquiv (I := MainI3) 2 (⟨x, hx⟩ : C)
            (B.toTensor0SField ⟨x, hx⟩))
          (fun _ => (trivializationAt MainE3 (TangentSpace MainI3 (M := C)) ⟨x₀, hx₀⟩).symmL
            ℝ ⟨x, hx⟩)
      rw [hL, hR, tangentCoordChange_opens (I := MainI3) ⟨x₀, hx₀⟩ ⟨x, hx⟩ ⟨x, hx⟩ hxs]
      congr 1
    · have hCc_open : IsOpen ((C : Set N)ᶜ) := isOpen_compl_iff.mpr hC_cl
      have hA0 := A0.toTensor0SField.contMDiff_toFun x₀
      rw [Bundle.contMDiffAt_section] at hA0
      refine hA0.congr_of_eventuallyEq ?_
      filter_upwards [hCc_open.mem_nhds hx₀] with x hx
      have hneg : glueSymmTensorFun C B A0 x = A0.toTensor0SField x := by
        dsimp only [glueSymmTensorFun]
        split_ifs with hx'
        · exact absurd hx' hx
        · rfl
      rw [hneg]
      rfl
  symm' x v w := by
    change (glueSymmTensorFun C B A0 x) ![v, w] = (glueSymmTensorFun C B A0 x) ![w, v]
    dsimp only [glueSymmTensorFun]
    split_ifs with hx
    · exact B.symm ⟨x, hx⟩ v w
    · exact A0.symm x v w

open Classical in
private lemma glueSymmTensor_apply_mem
    {N : Type u} [TopologicalSpace N] [ChartedSpace MainE3 N] [IsManifold MainI3 (∞ : ℕ∞ω) N]
    [IsManifold MainI3 1 N] [T2Space N]
    (C : TopologicalSpace.Opens N) (hC_cl : IsClosed (C : Set N))
    (B : SymmTensor02Field MainI3 C) (A0 : SymmTensor02Field MainI3 N)
    (x : C) (v w : MainE3) :
    (glueSymmTensor C hC_cl B A0).apply (x : N) v w = B.apply x v w := by
  change (glueSymmTensorFun C B A0 (x : N)) ![v, w] = B.apply x v w
  dsimp only [glueSymmTensorFun]
  split_ifs with hx'
  · rfl
  · exact absurd x.2 hx'

open Classical in
private lemma glueSymmTensor_apply_not_mem
    {N : Type u} [TopologicalSpace N] [ChartedSpace MainE3 N] [IsManifold MainI3 (∞ : ℕ∞ω) N]
    [IsManifold MainI3 1 N] [T2Space N]
    (C : TopologicalSpace.Opens N) (hC_cl : IsClosed (C : Set N))
    (B : SymmTensor02Field MainI3 C) (A0 : SymmTensor02Field MainI3 N)
    {x : N} (hx : x ∉ (C : Set N)) (v w : MainE3) :
    (glueSymmTensor C hC_cl B A0).apply x v w = A0.apply x v w := by
  change (glueSymmTensorFun C B A0 x) ![v, w] = A0.apply x v w
  dsimp only [glueSymmTensorFun]
  split_ifs
  rfl

private lemma restrictOpenSymmTensor_glueSymmTensor
    {N : Type u} [TopologicalSpace N] [ChartedSpace MainE3 N] [IsManifold MainI3 (∞ : ℕ∞ω) N]
    [IsManifold MainI3 1 N] [T2Space N]
    (C : TopologicalSpace.Opens N) (hC_cl : IsClosed (C : Set N))
    (B : SymmTensor02Field MainI3 C) (A0 : SymmTensor02Field MainI3 N) :
    restrictOpenSymmTensor C (glueSymmTensor C hC_cl B A0) = B := by
  apply SymmTensor02Field.ext_apply
  intro x v w
  exact (restrictOpenSymmTensor_apply C _ x v w).trans
    (glueSymmTensor_apply_mem C hC_cl B A0 x v w)

private lemma glueSymmTensor_isPosDef
    {N : Type u} [TopologicalSpace N] [ChartedSpace MainE3 N] [IsManifold MainI3 (∞ : ℕ∞ω) N]
    [IsManifold MainI3 1 N] [T2Space N]
    (C : TopologicalSpace.Opens N) (hC_cl : IsClosed (C : Set N))
    (h : Met MainI3 C) (g₀ : Met MainI3 N) :
    IsPosDefTensor02 (glueSymmTensor C hC_cl h.toSymmTensor02Field g₀.toSymmTensor02Field) := by
  intro x v hv
  by_cases hx : x ∈ (C : Set N)
  · rw [glueSymmTensor_apply_mem C hC_cl _ _ ⟨x, hx⟩ v v]
    exact h.toMetric.pos ⟨x, hx⟩ v hv
  · rw [glueSymmTensor_apply_not_mem C hC_cl _ _ hx v v]
    exact g₀.toMetric.pos x v hv

private lemma tensor02CovDerivNormWith_sub_glueSymmTensor_le
    {N : Type u} [TopologicalSpace N] [ChartedSpace MainE3 N] [IsManifold MainI3 (∞ : ℕ∞ω) N]
    [IsManifold MainI3 1 N] [T2Space N] [CompactSpace N]
    (C : TopologicalSpace.Opens N) (hC_cl : IsClosed (C : Set N)) [CompactSpace C]
    (gRef : SmoothRiemannianMetric MainI3 N) {K : Set N} (hK : IsCompact K) (p : ℕ)
    (B : SymmTensor02Field MainI3 C) (A₀ : SymmTensor02Field MainI3 N) :
    tensor02SeminormFun gRef K p (glueSymmTensor C hC_cl B A₀ - A₀) ≤
      tensor02SeminormFun (gRef.restrictOpen C) (Subtype.val ⁻¹' K) p
        (B - restrictOpenSymmTensor C A₀) := by
  refine tensor02SeminormFun_le_of_forall gRef K p _
    (tensor02SeminormFun_nonneg _ _ _ _) (fun a ha x hxK => ?_)
  by_cases hxC : x ∈ (C : Set N)
  · have hrestr :
        restrictOpen0S (I := MainI3) 2 (V := C)
          (glueSymmTensor C hC_cl B A₀ - A₀).toTensor0SField =
          (B - restrictOpenSymmTensor C A₀).toTensor0SField := by
      have h1 : restrictOpenSymmTensor C (glueSymmTensor C hC_cl B A₀ - A₀) =
          B - restrictOpenSymmTensor C A₀ := by
        rw [restrictOpenSymmTensor_sub, restrictOpenSymmTensor_glueSymmTensor]
      exact congrArg SymmTensor02Field.toTensor0SField h1
    have hnorm :=
      Geometry.Metric.Convergence.tensor02CovDerivNormWith_restrictOpen0S C gRef gRef
        (glueSymmTensor C hC_cl B A₀ - A₀).toTensor0SField a ⟨x, hxC⟩
    rw [hrestr] at hnorm
    rw [← hnorm]
    exact tensor02CovDerivNormWith_le_tensor02SeminormFun (gRef.restrictOpen C)
      (hK.isClosed.preimage continuous_subtype_val |>.isCompact) ha hxK _
  · let U_cc : TopologicalSpace.Opens N := ⟨(C : Set N)ᶜ, isOpen_compl_iff.mpr hC_cl⟩
    have hzero :
        restrictOpen0S (I := MainI3) 2 (V := U_cc)
          (glueSymmTensor C hC_cl B A₀ - A₀).toTensor0SField = 0 := by
      ext y slots
      have hy : (y : N) ∉ (C : Set N) := y.2
      have hslots : slots = ![slots 0, slots 1] := by
        ext i
        fin_cases i <;> rfl
      have h1 : (glueSymmTensor C hC_cl B A₀).apply (y : N) (slots 0) (slots 1) =
          A₀.apply (y : N) (slots 0) (slots 1) :=
        glueSymmTensor_apply_not_mem C hC_cl B A₀ hy (slots 0) (slots 1)
      rw [Geometry.Metric.Convergence.restrictOpenTensor02Field_apply, hslots,
        SymmTensor02Field.toTensor0SField_sub]
      change (glueSymmTensor C hC_cl B A₀).apply (y : N) (slots 0) (slots 1) -
        A₀.apply (y : N) (slots 0) (slots 1) = 0
      exact sub_eq_zero.mpr h1
    have hnorm :=
      Geometry.Metric.Convergence.tensor02CovDerivNormWith_restrictOpen0S U_cc gRef gRef
        (glueSymmTensor C hC_cl B A₀ - A₀).toTensor0SField a ⟨x, hxC⟩
    rw [hzero] at hnorm
    have h0 : CheegerGromovCompactness.tensor02CovDerivNormWith (I := MainI3) a
        (0 : Tensor0SField (𝕜 := ℝ) (E := MainE3) (H := MainE3) (I := MainI3) (M := U_cc)
          (n := (∞ : WithTop ℕ∞)) 2)
        (gRef.restrictOpen U_cc) (gRef.restrictOpen U_cc) ⟨x, hxC⟩ = 0 := by
      unfold CheegerGromovCompactness.tensor02CovDerivNormWith
      rw [CheegerGromovCompactness.tensor02_cov_deriv_eq_cov_deriv_of_field,
        CheegerGromovCompactness.covDerivOfField_zero_tensor]
      have hz0 : (0 : Tensor0SField (𝕜 := ℝ) (E := MainE3) (H := MainE3) (I := MainI3)
          (M := U_cc) (n := (∞ : WithTop ℕ∞)) (a + 2)) ⟨x, hxC⟩ =
          (0 : ℝ) • (0 : Tensor0SSpace (a + 2) MainI3 (⟨x, hxC⟩ : U_cc)) := (zero_smul ℝ _).symm
      change Real.sqrt (Tensor0SBundle.normSq0S (I := MainI3) (gRef.restrictOpen U_cc)
        ⟨x, hxC⟩ (a + 2) _) = 0
      rw [hz0, Tensor0SBundle.sqrt_normSq0S_smul, abs_zero, zero_mul]
    rw [← hnorm, h0]
    exact tensor02SeminormFun_nonneg _ _ _ _

private theorem continuous_restrictOpenMet
    {N : Type u} [TopologicalSpace N] [ChartedSpace MainE3 N] [IsManifold MainI3 (∞ : ℕ∞ω) N]
    [IsManifold MainI3 1 N] [CompactSpace N] [T2Space N]
    (C : TopologicalSpace.Opens N) (_hC_ne : Nonempty C) (hC_cl : IsClosed (C : Set N))
    [CompactSpace C] :
    Continuous
      (fun g : Met MainI3 N => ({ toMetric := g.toMetric.restrictOpen C } : Met MainI3 C)) := by
  rw [Met.isInducing_toSymmTensor02Field.continuous_iff]
  have heq : (Met.toSymmTensor02Field ∘
      fun g : Met MainI3 N => ({ toMetric := g.toMetric.restrictOpen C } : Met MainI3 C)) =
      (restrictOpenSymmTensor C : SymmTensor02Field MainI3 N → SymmTensor02Field MainI3 C) ∘
        Met.toSymmTensor02Field := by
    funext g
    apply SymmTensor02Field.ext_apply
    intro x v w
    change (Met.toSymmTensor02Field { toMetric := g.toMetric.restrictOpen C }).apply x v w =
      (restrictOpenSymmTensor C g.toSymmTensor02Field).apply x v w
    rw [Met.toSymmTensor02Field_apply, SmoothRiemannianMetric.restrictOpen_inner,
      restrictOpenSymmTensor_apply]
    exact (Met.toSymmTensor02Field_apply g (x : N) v w).symm
  rw [heq]
  have hlin_cont : Continuous (fun A : SymmTensor02Field MainI3 N =>
      restrictOpenSymmTensor C A) := by
    let L : SymmTensor02Field MainI3 N →ₗ[ℝ] SymmTensor02Field MainI3 C :=
      { toFun := restrictOpenSymmTensor C
        map_add' := fun A B => by
          apply SymmTensor02Field.ext_apply
          intro x v w
          simp only [restrictOpenSymmTensor_apply]
          rfl
        map_smul' := fun c A => by
          apply SymmTensor02Field.ext_apply
          intro x v w
          simp only [restrictOpenSymmTensor_apply]
          rfl }
    refine (WithSeminorms.continuous_of_isBounded (withSeminorms_tensor02SeminormFamily
      (I := MainI3) (M := N)) (withSeminorms_tensor02SeminormFamily (I := MainI3) (M := C))
      L ?_)
    intro iC
    obtain ⟨g₀⟩ := exists_smoothRiemannianMetric (I := MainI3) (M := N)
    let Aext := glueSymmTensor C hC_cl iC.gRef.toSymmTensor02Field g₀.toSymmTensor02Field
    have hpos : IsPosDefTensor02 Aext :=
      glueSymmTensor_isPosDef C hC_cl ⟨iC.gRef⟩ ⟨g₀⟩
    let gN : SmoothRiemannianMetric MainI3 N := Aext.toSmoothRiemannianMetric hpos
    have hgN_eq : gN.restrictOpen C = iC.gRef := by
      apply SmoothRiemannianMetric.ext_inner
      intro x v w
      dsimp only [gN]
      rw [SmoothRiemannianMetric.restrictOpen_inner,
        SymmTensor02Field.toSmoothRiemannianMetric_inner Aext hpos (x : N) v w]
      exact (glueSymmTensor_apply_mem C hC_cl _ _ x v w).trans
        (iC.gRef.toSymmTensor02Field_apply x v w)
    let jN : Tensor02SeminormIdx MainI3 N :=
      { gRef := gN
        K := Subtype.val '' iC.K
        isCompact_K := iC.isCompact_K.image continuous_subtype_val
        p := iC.p }
    refine ⟨{jN}, 1, fun A => ?_⟩
    simp only [Finset.sup_singleton, one_smul, Seminorm.comp_apply,
      tensor02SeminormFamily, tensor02Seminorm_apply]
    refine tensor02SeminormFun_le_of_forall iC.gRef iC.K iC.p _
      (tensor02SeminormFun_nonneg _ _ _ _) (fun a ha x hxK => ?_)
    have hnorm := Geometry.Metric.Convergence.tensor02CovDerivNormWith_restrictOpen0S
      C gN gN A.toTensor0SField a x
    have hLA : restrictOpen0S (I := MainI3) 2 (V := C) A.toTensor0SField =
        (L A).toTensor0SField := rfl
    change CheegerGromovCompactness.tensor02CovDerivNormWith (I := MainI3) a
        (restrictOpen0S (I := MainI3) 2 (V := C) A.toTensor0SField)
        (gN.restrictOpen C) (gN.restrictOpen C) x =
      CheegerGromovCompactness.tensor02CovDerivNormWith (I := MainI3) a A.toTensor0SField gN gN
        (x : N) at hnorm
    rw [hLA, hgN_eq] at hnorm
    rw [hnorm]
    exact tensor02CovDerivNormWith_le_tensor02SeminormFun gN jN.isCompact_K ha ⟨x, hxK, rfl⟩ A
  exact hlin_cont.comp Met.isEmbedding_toSymmTensor02Field.continuous

private theorem isOpenMap_restrictOpenMet
    {N : Type u} [TopologicalSpace N] [ChartedSpace MainE3 N] [IsManifold MainI3 (∞ : ℕ∞ω) N]
    [IsManifold MainI3 1 N] [CompactSpace N] [T2Space N]
    (C : TopologicalSpace.Opens N) (_hC_ne : Nonempty C) (hC_cl : IsClosed (C : Set N))
    [CompactSpace C] :
    IsOpenMap
      (fun g : Met MainI3 N => ({ toMetric := g.toMetric.restrictOpen C } : Met MainI3 C)) := by
  let rC : Met MainI3 N → Met MainI3 C := fun g => ⟨g.toMetric.restrictOpen C⟩
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro h₀ ⟨g₀, hg₀U, rfl⟩
  have hmem_nhds :
      Met.toSymmTensor02Field (I := MainI3) (M := N) '' U ∈
        𝓝 (g₀.toSymmTensor02Field : SymmTensor02Field MainI3 N) :=
    (Met.isOpenEmbedding_toSymmTensor02Field (I := MainI3) (M := N) |>.isOpenMap U hU).mem_nhds
      ⟨g₀, hg₀U, rfl⟩
  rw [(withSeminorms_tensor02SeminormFamily (I := MainI3) (M := N)).mem_nhds_iff] at hmem_nhds
  rcases hmem_nhds with ⟨s, ε, hε_pos, hs_sub⟩
  let fC (idx : Tensor02SeminormIdx MainI3 N) : Tensor02SeminormIdx MainI3 C :=
    { gRef := idx.gRef.restrictOpen C
      K := Subtype.val ⁻¹' idx.K
      isCompact_K := idx.isCompact_K.isClosed.preimage continuous_subtype_val |>.isCompact
      p := idx.p }
  let W_tensor : Set (SymmTensor02Field MainI3 C) :=
    ⋂ i ∈ s, {B | tensor02SeminormFamily (I := MainI3) (M := C) (fC i)
      (B - (rC g₀).toSymmTensor02Field) < ε / 2}
  have hW_open : IsOpen W_tensor := by
    refine isOpen_biInter_finset fun i _ => isOpen_lt ?_ continuous_const
    exact ((withSeminorms_tensor02SeminormFamily (I := MainI3) (M := C)).continuous_seminorm
      (fC i)).comp (continuous_id.sub continuous_const)
  let W_met : Set (Met MainI3 C) := Met.toSymmTensor02Field ⁻¹' W_tensor
  have hW_met_open : IsOpen W_met := hW_open.preimage Met.isEmbedding_toSymmTensor02Field.continuous
  have hr₀_mem : rC g₀ ∈ W_met := by
    simp only [W_met, Set.mem_preimage, W_tensor, Set.mem_iInter, Set.mem_ofPred_eq]
    intro i _
    rw [sub_self, map_zero]
    exact half_pos hε_pos
  refine Filter.mem_of_superset (hW_met_open.mem_nhds hr₀_mem) ?_
  intro h hh
  simp only [W_met, Set.mem_preimage, W_tensor, Set.mem_iInter, Set.mem_ofPred_eq] at hh
  let A_h := glueSymmTensor C hC_cl h.toSymmTensor02Field g₀.toSymmTensor02Field
  have hball : A_h ∈ (s.sup (tensor02SeminormFamily (I := MainI3) (M := N))).ball
      g₀.toSymmTensor02Field ε := by
    rw [Seminorm.mem_ball, Seminorm.finset_sup_apply]
    refine lt_of_le_of_lt ?_ (half_lt_self hε_pos)
    rw [← NNReal.coe_mk (ε / 2) (half_pos hε_pos).le, NNReal.coe_le_coe]
    refine Finset.sup_le fun i hi => Subtype.mk_le_mk.mpr ?_
    have hrc_eq :
        restrictOpenSymmTensor C g₀.toSymmTensor02Field = (rC g₀).toSymmTensor02Field := by
      apply SymmTensor02Field.ext_apply
      intro x v w
      rw [restrictOpenSymmTensor_apply]
      rw [Met.toSymmTensor02Field_apply g₀ (x : N) v w,
        Met.toSymmTensor02Field_apply (rC g₀) x v w]
      exact (SmoothRiemannianMetric.restrictOpen_inner g₀.toMetric C x v w).symm
    have hle : tensor02SeminormFamily (I := MainI3) (M := N) i (A_h - g₀.toSymmTensor02Field) ≤
        tensor02SeminormFamily (I := MainI3) (M := C) (fC i)
          (h.toSymmTensor02Field - (rC g₀).toSymmTensor02Field) := by
      change tensor02SeminormFun i.gRef i.K i.p (A_h - g₀.toSymmTensor02Field) ≤
        tensor02SeminormFun (i.gRef.restrictOpen C) (Subtype.val ⁻¹' i.K) i.p
          (h.toSymmTensor02Field - (rC g₀).toSymmTensor02Field)
      rw [← hrc_eq]
      exact tensor02CovDerivNormWith_sub_glueSymmTensor_le C hC_cl i.gRef i.isCompact_K i.p
        h.toSymmTensor02Field g₀.toSymmTensor02Field
    exact le_trans hle (hh i hi).le
  obtain ⟨g', hg'U, hg'eq⟩ := hs_sub hball
  refine ⟨g', hg'U, ?_⟩
  apply Met.ext_inner
  intro x v w
  rw [SmoothRiemannianMetric.restrictOpen_inner]
  change g'.toSymmTensor02Field.apply (x : N) v w = h.toMetric.inner x v w
  rw [hg'eq]
  exact (glueSymmTensor_apply_mem C hC_cl h.toSymmTensor02Field g₀.toSymmTensor02Field x v w).trans
    (Met.toSymmTensor02Field_apply h x v w)

private def flowToRestrictOpen
    {N : Type u} [TopologicalSpace N] [ChartedSpace MainE3 N] [IsManifold MainI3 (∞ : ℕ∞ω) N]
    [IsManifold MainI3 1 N] [SigmaCompactSpace N] [T2Space N] [CompactSpace N]
    [BoundarylessManifold MainI3 N]
    (C : TopologicalSpace.Opens N) [IsManifold MainI3 1 C] [CompactSpace C]
    {g0 : SmoothRiemannianMetric MainI3 N} {T : ℝ}
    (F : FlowTo (I := MainI3) (M := N) g0 T) :
    FlowTo (I := MainI3) (M := C) (g0.restrictOpen C) T := by
  have _ : BoundarylessManifold MainI3 C := inferInstance
  have hclm := metricCLMSection_jointContMDiffOn_of_chartGram_on
    F.S.family.metric (Set.Ico 0 T) F.joint
  have hjoint_C : ∀ (x₀ : C) (i j : Fin (Module.finrank ℝ MainE3)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod MainI3) 𝓘(ℝ) (∞ : ℕ∞ω)
        (fun p : ℝ × C =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := MainI3)
            ((F.S.family.metric p.1).restrictOpen C) x₀ p.2 i j)
        (Set.Ico 0 T ×ˢ (trivializationAt MainE3 (TangentSpace MainI3) x₀).baseSet) :=
    fun x₀ i j => chartGramMatrix_joint_contMDiffOn_of_pullback F.S.family.metric (Set.Ico 0 T)
      hclm (fun t => (F.S.family.metric t).restrictOpen C) Subtype.val
      (contMDiff_subtype_val (I := MainI3) (U := C))
      (fun t _ x u v => by
        rw [SmoothRiemannianMetric.restrictOpen_inner, mfderiv_subtype_val]
        rfl) x₀ i j
  have hpde_C : ∀ t ∈ Set.Ico 0 T, ∀ x : C, ∀ v w : TangentSpace MainI3 x,
      HasDerivWithinAt (fun s : ℝ => ((F.S.family.metric s).restrictOpen C).inner x v w)
        ((-2 : ℝ) * ricciTensor (I := MainI3) ((F.S.family.metric t).restrictOpen C) x v w)
        (Set.Ici 0) t := by
    intro t ht x v w
    have hr := DifferentialGeometry.CheegerGromovCompactness.ricciTensor_restrictOpen
      (I := MainI3) (F.S.family.metric t) C x v w
    rw [mfderiv_subtype_val (I := MainI3) C x] at hr
    have heq : (fun s : ℝ => ((F.S.family.metric s).restrictOpen C).inner x v w) =
        (fun s : ℝ => (F.S.family.metric s).inner (x : N) v w) := rfl
    rw [heq]
    exact (F.pde t ht (x : N) v w).congr_deriv (congrArg (fun r => (-2 : ℝ) * r) hr.symm)
  let S_C : SolutionOn (I := MainI3) (M := C) (RealTimeInterval.closedOpen 0 T F.time_pos) :=
    { base := { metric := fun t => (F.S.family.metric t).restrictOpen C } }
  exact
    { time_pos := F.time_pos
      S := S_C
      isSolution := solutionOn_of_joint (I := MainI3) (M := C) F.time_pos
        (fun t => (F.S.family.metric t).restrictOpen C) hjoint_C hpde_C
      start := congrArg (fun m => m.restrictOpen C) F.start
      joint := hjoint_C
      pde := hpde_C }

private theorem maximalTime_le_restrictOpen
    {N : Type u} [TopologicalSpace N] [ChartedSpace MainE3 N] [IsManifold MainI3 (∞ : ℕ∞ω) N]
    [IsManifold MainI3 1 N] [SigmaCompactSpace N] [T2Space N] [CompactSpace N]
    [BoundarylessManifold MainI3 N]
    (C : TopologicalSpace.Opens N) [IsManifold MainI3 1 C] [CompactSpace C]
    (g0 : SmoothRiemannianMetric MainI3 N) :
    maximalTime (I := MainI3) (M := N) g0 ≤
      maximalTime (I := MainI3) (M := C) (g0.restrictOpen C) := by
  have _ : BoundarylessManifold MainI3 C := inferInstance
  rw [maximalTime, sSup_le_iff]
  rintro y ⟨T, ⟨F⟩, rfl⟩
  exact le_sSup (Set.mem_image_of_mem ENNReal.ofReal ⟨flowToRestrictOpen C F⟩)

private theorem maximalFlowMetric_restrictOpen
    {N : Type u} [TopologicalSpace N] [ChartedSpace MainE3 N] [IsManifold MainI3 (∞ : ℕ∞ω) N]
    [IsManifold MainI3 1 N] [SigmaCompactSpace N] [T2Space N] [CompactSpace N]
    [BoundarylessManifold MainI3 N]
    (C : TopologicalSpace.Opens N) [IsManifold MainI3 1 C] [CompactSpace C]
    (g0 : SmoothRiemannianMetric MainI3 N) {t : ℝ} (ht0 : 0 ≤ t)
    (ht_lt : ENNReal.ofReal t < maximalTime (I := MainI3) (M := N) g0) :
    maximalFlowMetric (I := MainI3) (M := C) (g0.restrictOpen C) t =
      (maximalFlowMetric (I := MainI3) (M := N) g0 t).restrictOpen C := by
  have _ : BoundarylessManifold MainI3 C := inferInstance
  obtain ⟨T', htT', ⟨F⟩⟩ := exists_flowTo_gt_of_lt_maximalTime g0 ht_lt
  rw [maximalFlowMetric_eq_flow (I := MainI3) (M := C) (g0.restrictOpen C)
      (flowToRestrictOpen C F) ht0 htT',
    maximalFlowMetric_eq_flow (I := MainI3) (M := N) g0 F ht0 htT']
  rfl

private theorem curvatureNormAt_restrictOpen
    {N : Type u} [TopologicalSpace N] [ChartedSpace MainE3 N] [IsManifold MainI3 (∞ : ℕ∞ω) N]
    [IsManifold MainI3 1 N] [SigmaCompactSpace N] [T2Space N] [CompactSpace N]
    [BoundarylessManifold MainI3 N]
    (C : TopologicalSpace.Opens N) [IsManifold MainI3 1 C] [CompactSpace C]
    (g0 : SmoothRiemannianMetric MainI3 N) {t : ℝ} (ht0 : 0 ≤ t)
    (ht_lt : ENNReal.ofReal t < maximalTime (I := MainI3) (M := N) g0) (x : C) :
    curvatureNormAt (I := MainI3) (M := C) (g0.restrictOpen C) t x =
      curvatureNormAt (I := MainI3) (M := N) g0 t (x : N) := by
  have _ : BoundarylessManifold MainI3 C := inferInstance
  unfold curvatureNormAt
  rw [maximalFlowMetric_restrictOpen C g0 ht0 ht_lt]
  refine congrArg Real.sqrt ?_
  let gt := maximalFlowMetric (I := MainI3) (M := N) g0 t
  have hrm : metricRm04 (I := MainI3) (M := C) (gt.restrictOpen C) x =
      restrictOpen0S (I := MainI3) 4 (V := C) (metricRm04 (I := MainI3) (M := N) gt) x := by
    ext slots
    exact (DifferentialGeometry.CheegerGromovCompactness.metricRm04_restrictOpen_eval
      gt C x slots).trans (by
        simp only [mfderiv_subtype_val_apply]
        rfl)
  exact (congrArg (Tensor0SBundle.normSq0S (gt.restrictOpen C) x 4) hrm).trans
    (Tensor0SBundle.normSq0S_restrictOpen_apply gt C 4 x (metricRm04 (I := MainI3) (M := N) gt x))

/-- **Unconditional elimination of `ComponentRestrictionBridge`:**
1. Restriction `g ↦ g.toMetric.restrictOpen C` is continuous and open on `Met`, pulling back
   meagre sets via `IsMeagre.preimage_of_isOpenMap`.
2. A Type II blowup sequence inside a clopen component `C` transfers
   `maximalTime (g.restrictOpen C) = maximalTime g < ⊤` and
   `HasTypeIISingularity (g.restrictOpen C)`. -/
theorem componentRestriction_proved
    (N : Type u) [TopologicalSpace N] [ChartedSpace MainE3 N]
    [IsManifold MainI3 (∞ : ℕ∞ω) N] [CompactSpace N] [T2Space N] :
    ComponentRestrictionBridge N := by
  let _ : IsManifold MainI3 1 N :=
    IsManifold.of_le (I := MainI3) (M := N) (n := (∞ : ℕ∞ω)) (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  have _ : BoundarylessManifold MainI3 N := inferInstance
  intro C hC_ne hC_cl _hC_conn
  let _ : IsManifold MainI3 1 C := IsManifold.of_le (I := MainI3) (M := C) (n := (∞ : ℕ∞ω))
    (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  have _ : CompactSpace C := isCompact_iff_compactSpace.mp hC_cl.isCompact
  have _ : BoundarylessManifold MainI3 C := inferInstance
  refine ⟨fun S hS => ?_, fun g p t hII ht_mem hp_mem hblow => ?_⟩
  · exact hS.preimage_of_isOpenMap
      (continuous_restrictOpenMet C hC_ne hC_cl)
      (isOpenMap_restrictOpenMet C hC_ne hC_cl)
  · let T : ℝ := (maximalTime (I := MainI3) (M := N) g.toMetric).toReal
    have hTpos : 0 < T := ENNReal.toReal_pos (maximalTime_pos g.toMetric).ne' hII.1.ne
    have hTeq : maximalTime (I := MainI3) (M := N) g.toMetric = ENNReal.ofReal T :=
      (ENNReal.ofReal_toReal hII.1.ne).symm
    have hmax_le : maximalTime (I := MainI3) (M := N) g.toMetric ≤
        maximalTime (I := MainI3) (M := C) (g.toMetric.restrictOpen C) :=
      maximalTime_le_restrictOpen C g.toMetric
    have hmax_ge : maximalTime (I := MainI3) (M := C) (g.toMetric.restrictOpen C) ≤
        maximalTime (I := MainI3) (M := N) g.toMetric := by
      by_contra hnot
      have hlt : ENNReal.ofReal T < maximalTime (I := MainI3) (M := C)
          (g.toMetric.restrictOpen C) := by
        rw [← hTeq]
        exact lt_of_not_ge hnot
      obtain ⟨T', hTT', ⟨Q⟩⟩ := exists_flowTo_gt_of_lt_maximalTime (g.toMetric.restrictOpen C) hlt
      have hcont := Q.isSolution.continuousOn_riemannNorm
      have hcomp : IsCompact ((Set.Icc 0 T) ×ˢ (Set.univ : Set C)) :=
        isCompact_Icc.prod isCompact_univ
      have hsub : (Set.Icc 0 T) ×ˢ (Set.univ : Set C) ⊆
          (RealTimeInterval.closedOpen 0 T' Q.time_pos).carrier ×ˢ (Set.univ : Set C) :=
        Set.prod_mono (fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 hTT'⟩) Set.Subset.rfl
      obtain ⟨q₀, _hq₀, hmax_q⟩ := hcomp.exists_isMaxOn
        (⟨(0, Classical.arbitrary C), ⟨le_rfl, hTpos.le⟩, trivial⟩) (hcont.mono hsub)
      let Mcurv : ℝ := Real.sqrt (Tensor0SBundle.normSq0S (Q.S.base.metric q₀.1) q₀.2 4
        (Q.S.base.rm04 q₀.1 q₀.2))
      have hbd : ∀ j : ℕ, ((maximalTime (I := MainI3) (M := N) g.toMetric).toReal - t j) *
          curvatureNormAt (I := MainI3) (M := N) g.toMetric (t j) (p j) ≤ T * Mcurv := by
        intro j
        have ht0 : 0 ≤ t j := (ht_mem j).1
        have htT : t j < T := (ht_mem j).2
        have htof : ENNReal.ofReal (t j) < maximalTime (I := MainI3) (M := N) g.toMetric :=
          (ENNReal.ofReal_lt_iff_lt_toReal ht0 hII.1.ne).mpr htT
        have hcurv_eq : curvatureNormAt (I := MainI3) (M := N) g.toMetric (t j) (p j) =
            Real.sqrt (Tensor0SBundle.normSq0S (Q.S.base.metric (t j)) ⟨p j, hp_mem j⟩ 4
              (Q.S.base.rm04 (t j) ⟨p j, hp_mem j⟩)) := by
          rw [← curvatureNormAt_restrictOpen C g.toMetric ht0 htof ⟨p j, hp_mem j⟩,
            curvatureNormAt_eq_flow (g.toMetric.restrictOpen C) Q ht0 (lt_trans htT hTT')
              ⟨p j, hp_mem j⟩]
          rfl
        have hle_M : Real.sqrt (Tensor0SBundle.normSq0S (Q.S.base.metric (t j))
            ⟨p j, hp_mem j⟩ 4 (Q.S.base.rm04 (t j) ⟨p j, hp_mem j⟩)) ≤ Mcurv :=
          hmax_q (a := (t j, ⟨p j, hp_mem j⟩)) ⟨⟨ht0, htT.le⟩, trivial⟩
        have hdiff_le : T - t j ≤ T := by linarith
        rw [hcurv_eq]
        exact mul_le_mul hdiff_le hle_M (Real.sqrt_nonneg _) hTpos.le
      obtain ⟨j, hj⟩ := (hblow.eventually_gt_atTop (T * Mcurv)).exists
      have hbdj := hbd j
      dsimp only [T] at hbdj
      linarith
    have hmax_eq : maximalTime (I := MainI3) (M := C) (g.toMetric.restrictOpen C) =
        maximalTime (I := MainI3) (M := N) g.toMetric :=
      le_antisymm hmax_ge hmax_le
    refine ⟨hmax_eq ▸ hII.1, fun K => ?_⟩
    obtain ⟨j, hj⟩ := (hblow.eventually_gt_atTop K).exists
    have ht0 : 0 ≤ t j := (ht_mem j).1
    have htT : t j < (maximalTime (I := MainI3) (M := N) g.toMetric).toReal := (ht_mem j).2
    have htof : ENNReal.ofReal (t j) < maximalTime (I := MainI3) (M := N) g.toMetric :=
      (ENNReal.ofReal_lt_iff_lt_toReal ht0 hII.1.ne).mpr htT
    refine ⟨t j, ht0, ?_, ?_⟩
    · rw [hmax_eq]; exact htT
    · rw [hmax_eq]
      have hcurv_le : curvatureNormAt (I := MainI3) (M := N) g.toMetric (t j) (p j) ≤
          curvatureMax (I := MainI3) (M := C) (g.toMetric.restrictOpen C) (t j) := by
        rw [← curvatureNormAt_restrictOpen C g.toMetric ht0 htof ⟨p j, hp_mem j⟩]
        have _ : Nonempty C := ⟨⟨p j, hp_mem j⟩⟩
        exact curvatureNormAt_le_curvatureMax (I := MainI3) (M := C)
          (g.toMetric.restrictOpen C) (t j) ⟨p j, hp_mem j⟩
      have hdiff_nn : 0 ≤ T - t j := sub_nonneg.mpr htT.le
      calc
        K < (T - t j) * curvatureNormAt (I := MainI3) (M := N) g.toMetric (t j) (p j) := hj
        _ ≤ (T - t j) * curvatureMax (I := MainI3) (M := C) (g.toMetric.restrictOpen C) (t j) :=
            mul_le_mul_of_nonneg_left hcurv_le hdiff_nn

/-- Scale invariance of Type II singularities under constant metric rescaling `g ↦ c g`. -/
theorem hasTypeIISingularity_scaleMetric
    {M : Type u} [TopologicalSpace M] [ChartedSpace MainE3 M] [IsManifold MainI3 (∞ : ℕ∞ω) M]
    [IsManifold MainI3 1 M] [SigmaCompactSpace M] [T2Space M] [CompactSpace M]
    (g0 : SmoothRiemannianMetric MainI3 M) (c : ℝ) (hc : 0 < c) :
    HasTypeIISingularity (I := MainI3) (M := M) g0 →
    HasTypeIISingularity (I := MainI3) (M := M) (scaleMetric (I := MainI3) c hc g0) := by
  intro ⟨hfin, hII⟩
  have hfin_c : maximalTime (I := MainI3) (M := M) (scaleMetric (I := MainI3) c hc g0) < ⊤ := by
    rw [maximalTime_scaleMetric (I := MainI3) (M := M) g0 c hc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
  refine ⟨hfin_c, fun C => ?_⟩
  by_cases hne : Nonempty M
  · obtain ⟨t, ht0, htT, hlt⟩ := hII C
    refine ⟨c * t, mul_nonneg hc.le ht0, ?_, ?_⟩
    · rw [maximalTime_scaleMetric_toReal (I := MainI3) (M := M) g0 c hc]
      exact mul_lt_mul_of_pos_left htT hc
    · rw [maximalTime_scaleMetric_toReal (I := MainI3) (M := M) g0 c hc,
        curvatureMax_scaleMetric (I := MainI3) (M := M) g0 c hc ht0
          ((ENNReal.ofReal_lt_iff_lt_toReal ht0 hfin.ne).mpr htT)]
      have hcalc : (c * (maximalTime (I := MainI3) (M := M) g0).toReal - c * t) *
          (c⁻¹ * curvatureMax (I := MainI3) (M := M) g0 t) =
          ((maximalTime (I := MainI3) (M := M) g0).toReal - t) *
            curvatureMax (I := MainI3) (M := M) g0 t := by
        calc
          (c * (maximalTime (I := MainI3) (M := M) g0).toReal - c * t) *
              (c⁻¹ * curvatureMax (I := MainI3) (M := M) g0 t)
            = (c * c⁻¹) * (((maximalTime (I := MainI3) (M := M) g0).toReal - t) *
                curvatureMax (I := MainI3) (M := M) g0 t) := by ring
          _ = ((maximalTime (I := MainI3) (M := M) g0).toReal - t) *
                curvatureMax (I := MainI3) (M := M) g0 t := by
              rw [mul_inv_cancel₀ hc.ne', one_mul]
      linarith [hlt, hcalc]
  · obtain ⟨t, ht0, htT, hlt⟩ := hII C
    have hcurv0 : curvatureMax (I := MainI3) (M := M) g0 t = 0 := by
      have _ : IsEmpty M := not_nonempty_iff.mp hne
      have hrange : Set.range (curvatureNormAt (I := MainI3) (M := M) g0 t) = ∅ :=
        Set.range_eq_empty _
      rw [curvatureMax, hrange, Real.sSup_empty]
    rw [hcurv0, mul_zero] at hlt
    refine ⟨c * t, mul_nonneg hc.le ht0, ?_, ?_⟩
    · rw [maximalTime_scaleMetric_toReal (I := MainI3) (M := M) g0 c hc]
      exact mul_lt_mul_of_pos_left htT hc
    · have hcurv0' : curvatureMax (I := MainI3) (M := M)
          (scaleMetric (I := MainI3) c hc g0) (c * t) = 0 := by
        have _ : IsEmpty M := not_nonempty_iff.mp hne
        have hrange : Set.range (curvatureNormAt (I := MainI3) (M := M)
            (scaleMetric (I := MainI3) c hc g0) (c * t)) = ∅ :=
          Set.range_eq_empty _
        rw [curvatureMax, hrange, Real.sSup_empty]
      rw [hcurv0', mul_zero]
      exact hlt

/-- Rescaling a finite-lifespan Type II metric `g0` by `T⁻¹` gives a Type II metric
`b = T⁻¹ g0` whose maximal existence time is `1`. -/
theorem normalizedFlow_hasTypeIISingularity
    {M : Type u} [TopologicalSpace M] [ChartedSpace MainE3 M] [IsManifold MainI3 (∞ : ℕ∞ω) M]
    [IsManifold MainI3 1 M] [SigmaCompactSpace M] [T2Space M] [CompactSpace M]
    (g0 : SmoothRiemannianMetric MainI3 M)
    (hII : HasTypeIISingularity (I := MainI3) (M := M) g0) :
    let T := (maximalTime (I := MainI3) (M := M) g0).toReal
    have hT : 0 < T := ENNReal.toReal_pos (maximalTime_pos g0).ne' hII.1.ne
    let b := scaleMetric (I := MainI3) T⁻¹ (inv_pos.mpr hT) g0
    maximalTime (I := MainI3) (M := M) b = ENNReal.ofReal 1 ∧
      HasTypeIISingularity (I := MainI3) (M := M) b := by
  intro T hT b
  have hmax : maximalTime (I := MainI3) (M := M) b = ENNReal.ofReal 1 := by
    dsimp [b]
    rw [maximalTime_scaleMetric (I := MainI3) (M := M) g0 T⁻¹ (inv_pos.mpr hT)]
    have hTop : maximalTime (I := MainI3) (M := M) g0 = ENNReal.ofReal T :=
      (ENNReal.ofReal_toReal hII.1.ne).symm
    rw [hTop, ← ENNReal.ofReal_mul (inv_pos.mpr hT).le, inv_mul_cancel₀ hT.ne']
  exact ⟨hmax, hasTypeIISingularity_scaleMetric g0 T⁻¹ (inv_pos.mpr hT) hII⟩

/-- **Asymptotic time-shift invariance of rapid entropy decay:** under `s ↦ s - a`, rapid
polynomial decay is preserved. -/
theorem rapidEntropyDecay_shift_eventually
    (f : ℝ → ℝ) (a : ℝ)
    (hf : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s : ℝ in atTop, abs (f s) ≤ C * s ^ (-(N : ℝ))) :
    ∀ N : ℕ, ∃ C' : ℝ, 0 ≤ C' ∧ ∀ᶠ s : ℝ in atTop,
      abs (f (s - a)) ≤ C' * s ^ (-(N : ℝ)) := by
  intro N
  obtain ⟨C, hC_nn, hC_ev⟩ := hf N
  refine ⟨C * (2 : ℝ) ^ N, mul_nonneg hC_nn (pow_nonneg (by norm_num) N), ?_⟩
  have hshift : Tendsto (fun s : ℝ => s - a) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-a) tendsto_id
  filter_upwards [hshift.eventually hC_ev, eventually_ge_atTop (max 2 (2 * abs a))] with s hs hsm
  have hs2 : 2 ≤ s := le_trans (le_max_left 2 _) hsm
  have hsabs : 2 * abs a ≤ s := le_trans (le_max_right 2 _) hsm
  have hs_pos : 0 < s := by linarith
  have hsa_pos : 0 < s - a := by linarith [le_abs_self a, neg_le_abs a]
  have hsa_ge : s / 2 ≤ s - a := by
    have ha_le : a ≤ s / 2 := by linarith [le_abs_self a]
    linarith
  have hpow_le : (s - a) ^ (-(N : ℝ)) ≤ (s / 2) ^ (-(N : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hsa_ge (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hpow_eq : (s / 2) ^ (-(N : ℝ)) = (2 : ℝ) ^ N * s ^ (-(N : ℝ)) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, div_pow, inv_div, div_eq_mul_inv,
      Real.rpow_neg hs_pos.le, Real.rpow_natCast]
  calc
    abs (f (s - a)) ≤ C * (s - a) ^ (-(N : ℝ)) := hs
    _ ≤ C * (s / 2) ^ (-(N : ℝ)) := mul_le_mul_of_nonneg_left hpow_le hC_nn
    _ = (C * (2 : ℝ) ^ N) * s ^ (-(N : ℝ)) := by rw [hpow_eq]; ring

/-- **Global `s ≥ 1` fast entropy decay under `s ↦ s - a`** when bounded on `[1 - a, 1]`. -/
theorem hasFastEntropyDecay_shift
    (f : ℝ → ℝ) (a : ℝ)
    (hf : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 1 ≤ s → abs (f s) ≤ C * s ^ (-(N : ℝ)))
    (hbdd : ∃ M0 : ℝ, 0 ≤ M0 ∧ ∀ u ∈ Set.Icc (1 - a) 1, abs (f u) ≤ M0) :
    ∀ N : ℕ, ∃ C' : ℝ, 0 ≤ C' ∧ ∀ s : ℝ, 1 ≤ s → abs (f (s - a)) ≤ C' * s ^ (-(N : ℝ)) := by
  intro N
  obtain ⟨C, hC_nn, hC_ge⟩ := hf N
  obtain ⟨M0, hM0_nn, hM0⟩ := hbdd
  let S0 : ℝ := max 2 (2 * abs a + 2)
  have hS0_pos : 0 < S0 := by positivity
  let C' : ℝ := max (C * (2 : ℝ) ^ N) (max (C * S0 ^ N) (M0 * S0 ^ N))
  have hC'_nn : 0 ≤ C' := le_max_of_le_left (mul_nonneg hC_nn (pow_nonneg (by norm_num) N))
  refine ⟨C', hC'_nn, fun s hs1 => ?_⟩
  have hs_pos : 0 < s := by linarith
  by_cases hbig : S0 ≤ s
  · have hs_2a : 2 * abs a + 2 ≤ s := le_trans (le_max_right 2 _) hbig
    have hsa_ge1 : 1 ≤ s - a := by linarith [le_abs_self a]
    have hsa_ge : s / 2 ≤ s - a := by linarith [le_abs_self a]
    have hpow_le : (s - a) ^ (-(N : ℝ)) ≤ (s / 2) ^ (-(N : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hsa_ge
        (by linarith [Nat.cast_nonneg (α := ℝ) N])
    have hpow_eq : (s / 2) ^ (-(N : ℝ)) = (2 : ℝ) ^ N * s ^ (-(N : ℝ)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast, div_pow, inv_div, div_eq_mul_inv,
        Real.rpow_neg hs_pos.le, Real.rpow_natCast]
    have h1 : abs (f (s - a)) ≤ (C * (2 : ℝ) ^ N) * s ^ (-(N : ℝ)) := by
      calc
        abs (f (s - a)) ≤ C * (s - a) ^ (-(N : ℝ)) := hC_ge (s - a) hsa_ge1
        _ ≤ C * (s / 2) ^ (-(N : ℝ)) := mul_le_mul_of_nonneg_left hpow_le hC_nn
        _ = (C * (2 : ℝ) ^ N) * s ^ (-(N : ℝ)) := by rw [hpow_eq]; ring
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg hs_pos.le _))
  · push Not at hbig
    have hsn_le : s ^ N ≤ S0 ^ N := by gcongr
    have hinv_le : 1 ≤ S0 ^ N * s ^ (-(N : ℝ)) := by
      rw [Real.rpow_neg hs_pos.le, Real.rpow_natCast]
      have hpow_pos : 0 < s ^ N := pow_pos hs_pos N
      calc
        (1 : ℝ) = s ^ N * (s ^ N)⁻¹ := (mul_inv_cancel₀ hpow_pos.ne').symm
        _ ≤ S0 ^ N * (s ^ N)⁻¹ := by gcongr
    by_cases hsa1 : 1 ≤ s - a
    · have hpow_le1 : (s - a) ^ (-(N : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg (by linarith), Real.rpow_natCast]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ hsa1)
      have hC_le : C ≤ C' * s ^ (-(N : ℝ)) := by
        calc
          C = C * 1 := (mul_one C).symm
          _ ≤ C * (S0 ^ N * s ^ (-(N : ℝ))) := mul_le_mul_of_nonneg_left hinv_le hC_nn
          _ = (C * S0 ^ N) * s ^ (-(N : ℝ)) := by ring
          _ ≤ C' * s ^ (-(N : ℝ)) := mul_le_mul_of_nonneg_right
              (le_trans (le_max_left _ _) (le_max_right _ _)) (Real.rpow_nonneg hs_pos.le _)
      calc
        abs (f (s - a)) ≤ C * (s - a) ^ (-(N : ℝ)) := hC_ge (s - a) hsa1
        _ ≤ C * 1 := mul_le_mul_of_nonneg_left hpow_le1 hC_nn
        _ = C := mul_one C
        _ ≤ C' * s ^ (-(N : ℝ)) := hC_le
    · have hmem : s - a ∈ Set.Icc (1 - a) 1 := ⟨by linarith, by linarith⟩
      have hM_le : M0 ≤ C' * s ^ (-(N : ℝ)) := by
        calc
          M0 = M0 * 1 := (mul_one M0).symm
          _ ≤ M0 * (S0 ^ N * s ^ (-(N : ℝ))) := mul_le_mul_of_nonneg_left hinv_le hM0_nn
          _ = (M0 * S0 ^ N) * s ^ (-(N : ℝ)) := by ring
          _ ≤ C' * s ^ (-(N : ℝ)) := mul_le_mul_of_nonneg_right
              (le_trans (le_max_right _ _) (le_max_right _ _)) (Real.rpow_nonneg hs_pos.le _)
      exact (hM0 (s - a) hmem).trans hM_le

/-- On an empty closed 3-manifold `N`, all five conjuncts of `ThmMainStatement` hold
unconditionally. -/
theorem thmMainStatement_of_isEmpty
    (N : Type u) [TopologicalSpace N] [ChartedSpace MainE3 N]
    [IsManifold MainI3 (∞ : ℕ∞ω) N] [CompactSpace N] [T2Space N]
    (hEmpty : IsEmpty N) :
    ThmMainTypeIStatement N ∧
    ThmMainBryantMeagreStatement N ∧
    ThmMainBryantNowhereDenseStatement N ∧
    ThmMainEquivMeagreStatement N ∧
    ThmMainEquivNowhereDenseStatement N := by
  have hB_empty :
      (Set.ofPred fun g : Met MainI3 N => HasBryantBlowUp g.toMetric) = ∅ := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    let _ : IsEmpty N := hEmpty
    exact not_hasBryantBlowUp_of_isEmpty (M := N) g.toMetric
  have hMeagre : ThmMainBryantMeagreStatement N := by
    unfold ThmMainBryantMeagreStatement
    rw [hB_empty]
    exact IsMeagre.empty
  have hND : ThmMainBryantNowhereDenseStatement N := by
    unfold ThmMainBryantNowhereDenseStatement
    rw [hB_empty]
    exact isNowhereDense_empty
  have hEqM : ThmMainEquivMeagreStatement N :=
    thmMainEquivMeagre_of_crit1 N (thmCriterionPart1 N)
  have hEqND : ThmMainEquivNowhereDenseStatement N :=
    thmMainEquivNowhereDense_of_crit1_smoothDep N
      (thmCriterionPart1 N) (smoothDependenceRegularSlab N)
  have hTypeI : ThmMainTypeIStatement N := hEqM.mpr hMeagre
  exact ⟨hTypeI, hMeagre, hND, hEqM, hEqND⟩

/-- **Unconditional connected-component reduction for `ThmMainStatement`:**
Any proof of meagreness of `{HasTypeIISingularity}` on every *connected* closed 3-manifold `C`
implies the full `ThmMainStatement.{u}` over arbitrary closed 3-manifolds `N`. -/
theorem thmMain_of_typeII_meagre_on_connected
    (hTypeIIMeagre : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace MainE3 M]
      [IsManifold MainI3 (∞ : ℕ∞ω) M] [CompactSpace M] [T2Space M] [ConnectedSpace M],
      letI : IsManifold MainI3 1 M :=
        IsManifold.of_le (I := MainI3) (M := M) (n := (∞ : ℕ∞ω))
          (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
      IsMeagre (Set.ofPred fun g : Met MainI3 M =>
        HasTypeIISingularity (I := MainI3) (M := M) g.toMetric)) :
    ThmMainStatement.{u} := by
  intro N _ _ _ _ _
  by_cases hne : Nonempty N
  · let _ : IsManifold MainI3 1 N :=
      IsManifold.of_le (I := MainI3) (M := N) (n := (∞ : ℕ∞ω)) (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    let _ : LocallyConnectedSpace N := ChartedSpace.locallyConnectedSpace MainE3 N
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
      (fun c : N => connectedComponent c) (fun _ => isOpen_connectedComponent)
      (fun x _ => mem_iUnion.mpr ⟨x, mem_connectedComponent⟩)
    let compOpen : N → TopologicalSpace.Opens N := fun c =>
      ⟨connectedComponent c, isOpen_connectedComponent⟩
    have hComp_meagre : ∀ c : N,
        IsMeagre (Set.ofPred fun g : Met MainI3 N =>
          ∃ (_ : Nonempty (compOpen c)),
            HasTypeIISingularity (I := MainI3) (M := (compOpen c))
              (g.toMetric.restrictOpen (compOpen c))) := by
      intro c
      let C := compOpen c
      have hC_ne : Nonempty C := ⟨⟨c, mem_connectedComponent⟩⟩
      have hC_cl : IsClosed (C : Set N) := isClosed_connectedComponent
      have hC_conn : IsConnected (C : Set N) := isConnected_connectedComponent
      have _ : CompactSpace C := isCompact_iff_compactSpace.mp hC_cl.isCompact
      have _ : ConnectedSpace C := Subtype.connectedSpace hC_conn
      have htypeC_meagre : IsMeagre
          (Set.ofPred fun gC : Met MainI3 C =>
            HasTypeIISingularity (I := MainI3) (M := C) gC.toMetric) :=
        hTypeIIMeagre C
      have hpre_meagre :=
        ((componentRestriction_proved N C hC_ne hC_cl hC_conn).1 _ htypeC_meagre)
      refine hpre_meagre.mono ?_
      rintro g ⟨_, hg⟩
      exact hg
    have hfin_union_meagre :
        IsMeagre (⋃ c ∈ s, Set.ofPred fun g : Met MainI3 N =>
          ∃ (_ : Nonempty (compOpen c)),
            HasTypeIISingularity (I := MainI3) (M := (compOpen c))
              (g.toMetric.restrictOpen (compOpen c))) := by
      have hrew : (⋃ c ∈ s, Set.ofPred fun g : Met MainI3 N =>
          ∃ (_ : Nonempty (compOpen c)),
            HasTypeIISingularity (I := MainI3) (M := (compOpen c))
              (g.toMetric.restrictOpen (compOpen c))) =
          ⋃ c : s, Set.ofPred fun g : Met MainI3 N =>
            ∃ (_ : Nonempty (compOpen c.1)),
              HasTypeIISingularity (I := MainI3) (M := (compOpen c.1))
                (g.toMetric.restrictOpen (compOpen c.1)) := by
        ext g
        simp only [mem_iUnion, mem_ofPred_eq, Subtype.exists]
      rw [hrew]
      exact isMeagre_iUnion fun c => hComp_meagre c.1
    have hMeagre : ThmMainBryantMeagreStatement N := by
      unfold ThmMainBryantMeagreStatement
      refine hfin_union_meagre.mono ?_
      intro g hg
      have hII : HasTypeIISingularity (I := MainI3) (M := N) g.toMetric :=
        (thmCriterionPart1.{u} N g).mp hg
      let Tj : ℕ → ℝ := fun j =>
        (maximalTime (I := MainI3) (M := N) g.toMetric).toReal * (1 - 1 / ((j : ℝ) + 2))
      have hTpos : 0 < (maximalTime (I := MainI3) (M := N) g.toMetric).toReal :=
        ENNReal.toReal_pos (maximalTime_pos g.toMetric).ne' hII.1.ne
      have hTj0 : ∀ j, 0 ≤ Tj j := fun j => by
        dsimp [Tj]
        have hle : 1 / ((j : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        exact mul_nonneg hTpos.le (by linarith)
      have hTjT : ∀ j, Tj j < (maximalTime (I := MainI3) (M := N) g.toMetric).toReal := fun j => by
        dsimp [Tj]
        have hpos : (0 : ℝ) < 1 / ((j : ℝ) + 2) := by positivity
        nlinarith
      have hTj_lim :
          Tendsto Tj atTop (𝓝 (maximalTime (I := MainI3) (M := N) g.toMetric).toReal) := by
        have hzero : Tendsto (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have heq : (maximalTime (I := MainI3) (M := N) g.toMetric).toReal =
            (maximalTime (I := MainI3) (M := N) g.toMetric).toReal * (1 - 0) := by ring
        have hlim : Tendsto Tj atTop
            (𝓝 ((maximalTime (I := MainI3) (M := N) g.toMetric).toReal * (1 - 0))) :=
          tendsto_const_nhds.mul (tendsto_const_nhds.sub hzero)
        rwa [← heq] at hlim
      obtain ⟨p, tseq, Q, A, ht_bnd, hQ_eq, hA_eq, _hmax_on, hQ_nn,
          _hQ_lim, hA_lim, _ht_lim, _hQt_lim, _hrb⟩ :=
        typeII_point_picking (M := N) g.toMetric hII Tj hTj0 hTjT hTj_lim
      have hp_mem : ∀ j, ∃ c ∈ s, p j ∈ (compOpen c : Set N) := fun j => by
        simpa [compOpen] using hs (mem_univ (p j))
      choose comp hc_mem hp_comp using hp_mem
      have hex_inf : ∃ c0 ∈ s, (Set.ofPred fun j : ℕ => comp j = c0).Infinite := by
        by_contra hnone
        push Not at hnone
        have hfin : (⋃ c0 ∈ s, Set.ofPred fun j : ℕ => comp j = c0).Finite :=
          s.finite_toSet.biUnion fun c0 hc0 => hnone c0 hc0
        have huniv : (⋃ c0 ∈ s, Set.ofPred fun j : ℕ => comp j = c0) = univ := by
          ext j
          simp only [mem_iUnion, mem_ofPred_eq, exists_prop, mem_univ, iff_true]
          exact ⟨comp j, hc_mem j, rfl⟩
        rw [huniv] at hfin
        exact infinite_univ hfin
      obtain ⟨c0, hc0_mem, hinf⟩ := hex_inf
      let ι : ℕ → ℕ := Nat.nth (· ∈ Set.ofPred fun j : ℕ => comp j = c0)
      have hι_mono : StrictMono ι := Nat.nth_strictMono hinf
      have hp_c0 : ∀ k, p (ι k) ∈ (compOpen c0 : Set N) := fun k => by
        have hcm : comp (ι k) = c0 := Nat.nth_mem_of_infinite hinf k
        have := hp_comp (ι k)
        rwa [hcm] at this
      have ht_c0 : ∀ k, tseq (ι k) ∈
          Set.Ico 0 (maximalTime (I := MainI3) (M := N) g.toMetric).toReal := fun k =>
        ⟨(ht_bnd (ι k)).1, lt_of_le_of_lt (ht_bnd (ι k)).2 (hTjT (ι k))⟩
      have hscaled_c0 : Tendsto (fun k =>
          ((maximalTime (I := MainI3) (M := N) g.toMetric).toReal - tseq (ι k)) *
            curvatureNormAt (I := MainI3) (M := N) g.toMetric (tseq (ι k)) (p (ι k)))
          atTop atTop := by
        have hle : ∀ k, A (ι k) ≤
            ((maximalTime (I := MainI3) (M := N) g.toMetric).toReal - tseq (ι k)) *
              curvatureNormAt (I := MainI3) (M := N) g.toMetric (tseq (ι k)) (p (ι k)) := by
          intro k
          rw [← hQ_eq (ι k), hA_eq (ι k)]
          exact mul_le_mul_of_nonneg_right (by linarith [hTjT (ι k)]) (hQ_nn (ι k))
        exact tendsto_atTop_mono hle (hA_lim.comp hι_mono.tendsto_atTop)
      let C := compOpen c0
      have hC_ne : Nonempty C := ⟨⟨c0, mem_connectedComponent⟩⟩
      refine Set.mem_iUnion₂.mpr ⟨c0, hc0_mem, hC_ne, ?_⟩
      exact (componentRestriction_proved N C hC_ne isClosed_connectedComponent
          isConnected_connectedComponent).2
        g (p ∘ ι) (tseq ∘ ι) hII ht_c0 hp_c0 hscaled_c0
    have hEqM : ThmMainEquivMeagreStatement N :=
      thmMainEquivMeagre_of_crit1 N (thmCriterionPart1.{u} N)
    have hEqND : ThmMainEquivNowhereDenseStatement N :=
      thmMainEquivNowhereDense_of_crit1_smoothDep N
        (thmCriterionPart1.{u} N) (smoothDependenceRegularSlab.{u} N)
    have hND : ThmMainBryantNowhereDenseStatement N := hEqND.mp hMeagre
    have hTypeI : ThmMainTypeIStatement N := hEqM.mpr hMeagre
    exact ⟨hTypeI, hMeagre, hND, hEqM, hEqND⟩
  · exact thmMainStatement_of_isEmpty N (not_nonempty_iff.mp hne)

/-- **Two-component disconnected manifold test:** any closed 3-manifold `N` partitioned into
two nonempty disjoint open sets `U₁, U₂` is disconnected (`¬ ConnectedSpace N`), yet still
satisfies `ThmMainTypeIStatement N` under `thmMain_of_typeII_meagre_on_connected`. -/
theorem disconnected_two_component_test
    (N : Type u) [TopologicalSpace N] [ChartedSpace MainE3 N]
    [IsManifold MainI3 (∞ : ℕ∞ω) N] [CompactSpace N] [T2Space N]
    (U₁ U₂ : TopologicalSpace.Opens N) (_hne₁ : Nonempty U₁) (_hne₂ : Nonempty U₂)
    (hdisj : Disjoint (U₁ : Set N) (U₂ : Set N))
    (hcover : (U₁ : Set N) ∪ (U₂ : Set N) = Set.univ)
    (hTypeIIMeagre : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace MainE3 M]
      [IsManifold MainI3 (∞ : ℕ∞ω) M] [CompactSpace M] [T2Space M] [ConnectedSpace M],
      letI : IsManifold MainI3 1 M :=
        IsManifold.of_le (I := MainI3) (M := M) (n := (∞ : ℕ∞ω))
          (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
      IsMeagre (Set.ofPred fun g : Met MainI3 M =>
        HasTypeIISingularity (I := MainI3) (M := M) g.toMetric)) :
    ¬ ConnectedSpace N ∧ ThmMainTypeIStatement N := by
  refine ⟨?_, ?_⟩
  · intro hconn
    rcases (@isPreconnected_univ _ _ hconn.toPreconnectedSpace).subset_or_subset
        U₁.isOpen U₂.isOpen hdisj hcover.symm.subset with hu | hv
    · obtain ⟨y, hy⟩ := _hne₂
      exact hdisj.ne_of_mem (hu trivial) hy rfl
    · obtain ⟨x, hx⟩ := _hne₁
      exact hdisj.ne_of_mem hx (hv trivial) rfl
  · exact (thmMain_of_typeII_meagre_on_connected hTypeIIMeagre N).1

end ComponentRestrictionAndMainReduction

section MainWiringAndTests

open DifferentialGeometry.RicciFlow

private lemma fastChartBounds_mono
    {M : Type u} [TopologicalSpace M] [ChartedSpace MainE3 M] [IsManifold MainI3 (∞ : ℕ∞ω) M]
    (X : CylinderExponents) (g : ℝ → SmoothRiemannianMetric MainI3 M)
    (F : ℝ → Cylinder → M) (hF : ∀ s, ContMDiff CylinderModel MainI3 (∞ : ℕ∞ω) (F s))
    (hinj : ∀ s p, Function.Injective (mfderiv CylinderModel MainI3 (F s) p))
    (Zvec : ℝ → (p : Cylinder) → TangentSpace CylinderModel p)
    (Zform : ℝ → CylinderTensor 1)
    {J c C J' C' : ℝ} (hJJ' : J ≤ J') (hCC' : C ≤ C') (hJ'pos : 0 < J')
    (h : FastChartBounds X g F hF hinj Zvec Zform J c C) :
    FastChartBounds X g F hF hinj Zvec Zform J' c C' := by
  rcases h with ⟨hpos, hdual, hm, hv, hvel⟩
  refine ⟨fun s hs => hpos s (hJJ'.trans hs),
    fun s hs => hdual s (hJJ'.trans hs), fun s hs => ?_, fun s hs => ?_,
    fun s hs p hp => hvel s (hJJ'.trans hs) p hp⟩
  · have hs_pos : 0 < s := lt_of_lt_of_le hJ'pos hs
    exact (hm s (hJJ'.trans hs)).trans
      (mul_le_mul_of_nonneg_right hCC' (Real.rpow_nonneg hs_pos.le _))
  · have hs_pos : 0 < s := lt_of_lt_of_le hJ'pos hs
    exact (hv s (hJJ'.trans hs)).trans
      (mul_le_mul_of_nonneg_right hCC' (Real.rpow_nonneg hs_pos.le _))

private lemma intrinsicCenterBounds_mono
    {M : Type u} [TopologicalSpace M] [ChartedSpace MainE3 M] [IsManifold MainI3 (∞ : ℕ∞ω) M]
    [IsManifold MainI3 1 M] [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (F : ℝ → Cylinder → M)
    (S : SolutionOn (I := MainI3) (M := M) (RealTimeInterval.closedOpen 0 1 one_pos))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel S K)
    {J C0 J' C0' : ℝ} (hJJ' : J ≤ J') (hC0 : C0 ≤ C0')
    (h : IntrinsicCenterBounds F S K z J C0) :
    IntrinsicCenterBounds F S K z J' C0' := by
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  intro s hs o ho
  obtain ⟨q, hq, hdist⟩ := h s (hJJ'.trans hs) o ho
  exact ⟨q, hq, hdist.trans hC0⟩

private lemma intrinsicScalarBounds_mono
    {M : Type u} [TopologicalSpace M] [ChartedSpace MainE3 M] [IsManifold MainI3 (∞ : ℕ∞ω) M]
    [IsManifold MainI3 1 M] [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (X : CylinderExponents)
    (S : SolutionOn (I := MainI3) (M := M) (RealTimeInterval.closedOpen 0 1 one_pos))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel S K)
    {J C J' C' : ℝ} (hJJ' : J ≤ J') (hCC' : C ≤ C')
    (h : IntrinsicScalarBounds X S K z J C) :
    IntrinsicScalarBounds X S K z J' C' := by
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  intro s hs o ho x hx
  exact (h s (hJJ'.trans hs) o ho x hx).trans
    (mul_le_mul_of_nonneg_right hCC' (Real.exp_pos _).le)

private lemma intrinsicCurvatureBounds_mono
    {M : Type u} [TopologicalSpace M] [ChartedSpace MainE3 M] [IsManifold MainI3 (∞ : ℕ∞ω) M]
    [IsManifold MainI3 1 M] [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (X : CylinderExponents)
    (S : SolutionOn (I := MainI3) (M := M) (RealTimeInterval.closedOpen 0 1 one_pos))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel S K)
    {J C J' C' : ℝ} (hJJ' : J ≤ J') (hCC' : C ≤ C')
    (h : IntrinsicCurvatureBounds X S K z J C) :
    IntrinsicCurvatureBounds X S K z J' C' := by
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  intro s hs o ho x hx
  exact (h s (hJJ'.trans hs) o ho x hx).trans
    (mul_le_mul_of_nonneg_right hCC' (Real.exp_pos _).le)

private lemma intrinsicChartBounds_mono
    {M : Type u} [TopologicalSpace M] [ChartedSpace MainE3 M] [IsManifold MainI3 (∞ : ℕ∞ω) M]
    [IsManifold MainI3 1 M] [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (X : CylinderExponents) (F : ℝ → Cylinder → M)
    (S : SolutionOn (I := MainI3) (M := M) (RealTimeInterval.closedOpen 0 1 one_pos))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel S K)
    {J C0 C J' C0' C' : ℝ} (hJJ' : J ≤ J') (hC0 : C0 ≤ C0') (hCC' : C ≤ C')
    (h : IntrinsicChartBounds X F S K z J C0 C) :
    IntrinsicChartBounds X F S K z J' C0' C' :=
  ⟨intrinsicCenterBounds_mono F S K z hJJ' hC0 h.1,
    intrinsicScalarBounds_mono X S K z hJJ' hCC' h.2.1,
    intrinsicCurvatureBounds_mono X S K z hJJ' hCC' h.2.2⟩

private lemma exists_nat_large_for_marking_main
    (Cstar : ℕ) (cstar : ℚ) (hcstar : 0 < cstar) (J₀ : ℝ) :
    ∃ J : ℕ, (J₀ ≤ (J : ℝ)) ∧ (1 ≤ J) ∧
      2 < (cstar : ℝ) * (J : ℝ) ^ 2 ∧
      (Cstar : ℝ) * ∫ s in Set.Ioi (J : ℝ), s ^ (-(6 : ℝ)) ≤ 1 / 2 ∧
      (Cstar : ℝ) * (J : ℝ) ^ (-(6 : ℝ)) < 1 / 8 := by
  have h1 : Tendsto (fun J : ℕ => (cstar : ℝ) * (J : ℝ) ^ 2) atTop atTop :=
    Tendsto.const_mul_atTop (by exact_mod_cast hcstar)
      ((tendsto_pow_atTop (by omega : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have h_inv : Tendsto (fun J : ℕ => ((J : ℝ)⁻¹ : ℝ)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h5 : Tendsto (fun J : ℕ => (Cstar : ℝ) * ((J : ℝ) ^ (-(5 : ℝ)) / 5)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun J : ℕ => (J : ℝ) ^ (-(5 : ℝ))) atTop (𝓝 0) := by
      simpa using h_inv.pow 5
    simpa only [mul_zero, zero_div] using (hpow.div_const 5).const_mul (Cstar : ℝ)
  have h6 : Tendsto (fun J : ℕ => (Cstar : ℝ) * (J : ℝ) ^ (-(6 : ℝ))) atTop (𝓝 0) := by
    have hpow : Tendsto (fun J : ℕ => (J : ℝ) ^ (-(6 : ℝ))) atTop (𝓝 0) := by
      simpa using h_inv.pow 6
    simpa only [mul_zero] using hpow.const_mul (Cstar : ℝ)
  obtain ⟨J, hJJ0, hJ1, hrad, hint0, hsm⟩ :=
    ((eventually_ge_atTop (Nat.ceil (max J₀ 1))).and
      ((eventually_ge_atTop 1).and
        ((h1.eventually_gt_atTop 2).and
          ((h5.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
            (h6.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))))))).exists
  have hJpos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (by omega)
  have hint_eq : ∫ s in Set.Ioi (J : ℝ), s ^ (-(6 : ℝ)) = (J : ℝ) ^ (-(5 : ℝ)) / 5 := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) hJpos]
    norm_num
  refine ⟨J, ?_, hJ1, hrad, ?_, hsm⟩
  · have hceil : max J₀ 1 ≤ (J : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hJJ0)
    exact (le_max_left J₀ 1).trans hceil
  · rw [hint_eq]
    exact hint0

private lemma exists_rat_bracket (T : ℝ) (hT : 0 < T) :
    ∃ q1 q2 : ℚ, 0 < q1 ∧ q1 < q2 ∧ (q1 : ℝ) ≤ T ∧ T ≤ (q2 : ℝ) := by
  obtain ⟨q1, hq1_pos, hq1_le⟩ := exists_rat_btwn hT
  obtain ⟨q2, hT_lt, _hq2⟩ := exists_rat_btwn (show T < T + 1 by linarith)
  refine ⟨q1, q2, Rat.cast_pos.mp hq1_pos, Rat.cast_lt.mp (hq1_le.trans hT_lt),
    hq1_le.le, hT_lt.le⟩

private lemma functionalBoundedBy_mono
    {M : Type u} [TopologicalSpace M] [ChartedSpace MainE3 M] [IsManifold MainI3 (∞ : ℕ∞ω) M]
    [T2Space M]
    (gRef : SmoothRiemannianMetric MainI3 M)
    (f : SymmTensor02Field MainI3 M →ₗ[ℝ] ℝ) {C C' : ℝ} (hCC' : C ≤ C')
    (h : FunctionalBoundedBy gRef f C) :
    FunctionalBoundedBy gRef f C' := by
  intro A
  let S := Set.ofPred fun r : ℝ => ∃ x : M,
    r = CheegerGromovCompactness.tensor02CovDerivNormWith (I := MainI3) 0
      A.toTensor0SField gRef gRef x
  have hS_nn : 0 ≤ sSup S :=
    Real.sSup_nonneg fun r ⟨x, hr⟩ => hr ▸ Real.sqrt_nonneg _
  exact (h A).trans (mul_le_mul_of_nonneg_right hCC' hS_nn)

private lemma graphLipschitzOnBox_mono
    {M : Type u} [TopologicalSpace M] [ChartedSpace MainE3 M] [IsManifold MainI3 (∞ : ℕ∞ω) M]
    (F_J : Cylinder → M) (φ : CylinderSphere → ℝ) (tube : Set Cylinder)
    (s : SignedAxisData M) {C C' : ℝ} (hCC' : C ≤ C')
    (h : GraphLipschitzOnBox F_J φ tube s C) :
    GraphLipschitzOnBox F_J φ tube s C' := fun p hp p' hp' q hq q' hq' hFq hFq' =>
  (h p hp p' hp' q hq q' hq' hFq hFq').trans (mul_le_mul_of_nonneg_right hCC' (norm_nonneg _))

private lemma exists_ball_of_isOpen_segment
    (U : Set MainE3) (hU : IsOpen U)
    (dir : Fin 3) (base : Fin 3 → ℚ) (arcLo arcHi : ℚ) (_hle : arcLo ≤ arcHi)
    (hseg : ∀ y ∈ Set.Icc (arcLo : ℝ) (arcHi : ℝ),
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        (Function.update (fun i => (base i : ℝ)) dir y) ∈ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ Set.Icc (arcLo : ℝ) (arcHi : ℝ),
      Metric.ball ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
        (Function.update (fun i => (base i : ℝ)) dir y)) ε ⊆ U := by
  let γ : ℝ → MainE3 := fun y =>
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm (Function.update (fun i => (base i : ℝ)) dir y)
  have hγ_cont : Continuous γ := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp ?_
    rw [continuous_pi_iff]
    intro i
    by_cases hi : i = dir
    · subst hi
      simp only [Function.update_self]
      exact continuous_id
    · simp only [Function.update_of_ne hi]
      exact continuous_const
  let K : Set MainE3 := γ '' Set.Icc (arcLo : ℝ) (arcHi : ℝ)
  have hK_comp : IsCompact K := isCompact_Icc.image hγ_cont
  have hK_sub : K ⊆ U := by
    rintro _ ⟨y, hy, rfl⟩
    exact hseg y hy
  obtain ⟨ε, hε_pos, hthick⟩ := hK_comp.exists_thickening_subset_open hU hK_sub
  refine ⟨ε, hε_pos, fun y hy w hw => hthick ?_⟩
  rw [Metric.mem_thickening_iff]
  exact ⟨γ y, ⟨y, hy, rfl⟩, hw⟩

private lemma exists_rat_box_around_segment
    (U : Set MainE3) (hU : IsOpen U)
    (dir : Fin 3) (base : Fin 3 → ℚ) (arcLo arcHi : ℚ) (hle : arcLo ≤ arcHi)
    (hseg : ∀ y ∈ Set.Icc (arcLo : ℝ) (arcHi : ℝ),
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        (Function.update (fun i => (base i : ℝ)) dir y) ∈ U) :
    ∃ (boxLo boxHi : Fin 3 → ℚ),
      (boxLo dir < arcLo ∧ arcHi < boxHi dir) ∧
      (∀ j : Fin 3, j ≠ dir → boxLo j < base j ∧ base j < boxHi j) ∧
      coordBoxSet boxLo boxHi ⊆ U := by
  obtain ⟨ε, hε_pos, hball⟩ := exists_ball_of_isOpen_segment U hU dir base arcLo arcHi hle hseg
  let η : ℝ := ε / 3
  have hη : 0 < η := by positivity
  have h_dir_lo : ∃ q : ℚ, (arcLo : ℝ) - η < q ∧ q < arcLo := by
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show (arcLo : ℝ) - η < arcLo by linarith)
    exact ⟨q, h1, Rat.cast_lt.mp h2⟩
  have h_dir_hi : ∃ q : ℚ, arcHi < q ∧ (q : ℝ) < (arcHi : ℝ) + η := by
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show (arcHi : ℝ) < (arcHi : ℝ) + η by linarith)
    exact ⟨q, Rat.cast_lt.mp h1, h2⟩
  have h_other_lo : ∀ j : Fin 3, ∃ q : ℚ, (base j : ℝ) - η < q ∧ q < base j := by
    intro j
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show (base j : ℝ) - η < base j by linarith)
    exact ⟨q, h1, Rat.cast_lt.mp h2⟩
  have h_other_hi : ∀ j : Fin 3, ∃ q : ℚ, base j < q ∧ (q : ℝ) < (base j : ℝ) + η := by
    intro j
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show (base j : ℝ) < (base j : ℝ) + η by linarith)
    exact ⟨q, Rat.cast_lt.mp h1, h2⟩
  choose lo0 hlo0_1 hlo0_2 using h_dir_lo
  choose hi0 hhi0_1 hhi0_2 using h_dir_hi
  let boxLo : Fin 3 → ℚ := fun j => if j = dir then lo0 else (h_other_lo j).choose
  let boxHi : Fin 3 → ℚ := fun j => if j = dir then hi0 else (h_other_hi j).choose
  refine ⟨boxLo, boxHi, ⟨by simp [boxLo, hlo0_2], by simp [boxHi, hhi0_1]⟩, ?_, ?_⟩
  · intro j hj
    simp only [boxLo, boxHi, hj, ↓reduceIte]
    exact ⟨(h_other_lo j).choose_spec.2, (h_other_hi j).choose_spec.1⟩
  · intro w hw
    let y : ℝ := max (arcLo : ℝ) (min (arcHi : ℝ) (w dir))
    have hy_mem : y ∈ Set.Icc (arcLo : ℝ) (arcHi : ℝ) := by
      refine ⟨le_max_left _ _, max_le ?_ (min_le_left _ _)⟩
      exact_mod_cast hle
    let c : MainE3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
      (Function.update (fun i => (base i : ℝ)) dir y)
    refine hball y hy_mem ?_
    rw [Metric.mem_ball, dist_eq_norm]
    have hsq : ‖w - c‖ ^ 2 < ε ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hcoord : ∀ j : Fin 3, ‖(w - c) j‖ ^ 2 < η ^ 2 := by
        intro j
        have hwj := hw j
        have habs : |w j - c j| < η := by
          by_cases hj : j = dir
          · subst hj
            have hcj : c j = y := by simp [c]
            rw [hcj]
            have hblo : (arcLo : ℝ) - η < w j := by
              have h1 : (boxLo j : ℝ) ≤ w j := hwj.1
              have h2 : (arcLo : ℝ) - η < (boxLo j : ℝ) := by simpa [boxLo] using hlo0_1
              linarith
            have hbhi : w j < (arcHi : ℝ) + η := by
              have h1 : w j ≤ (boxHi j : ℝ) := hwj.2
              have h2 : (boxHi j : ℝ) < (arcHi : ℝ) + η := by simpa [boxHi] using hhi0_2
              linarith
            have hy_diff : |w j - y| < η := by
              rw [abs_lt]
              by_cases h1 : w j ≤ (arcLo : ℝ)
              · have hyeq : y = (arcLo : ℝ) := by
                  dsimp [y]
                  rw [min_eq_right (le_trans h1 (Rat.cast_le.mpr hle)), max_eq_left h1]
                rw [hyeq]; constructor <;> linarith
              · push Not at h1
                by_cases h2 : (arcHi : ℝ) ≤ w j
                · have hyeq : y = (arcHi : ℝ) := by
                    dsimp [y]
                    rw [min_eq_left h2, max_eq_right (Rat.cast_le.mpr hle)]
                  rw [hyeq]; constructor <;> linarith
                · push Not at h2
                  have hyeq : y = w j := by
                    dsimp [y]
                    rw [min_eq_right h2.le, max_eq_right h1.le]
                  rw [hyeq, sub_self]; exact ⟨by linarith, by linarith⟩
            exact hy_diff
          · have hcj : c j = (base j : ℝ) := by simp [c, hj]
            rw [hcj, abs_lt]
            have hblo : (base j : ℝ) - η < (boxLo j : ℝ) := by
              simpa [boxLo, hj] using (h_other_lo j).choose_spec.1
            have hbhi : (boxHi j : ℝ) < (base j : ℝ) + η := by
              simpa [boxHi, hj] using (h_other_hi j).choose_spec.2
            exact ⟨by linarith [hwj.1], by linarith [hwj.2]⟩
        rw [Real.norm_eq_abs, PiLp.sub_apply, sq_abs]
        have h' := abs_lt.mp habs
        exact sq_lt_sq' (by linarith [h'.1]) h'.2
      have hsum : (∑ j : Fin 3, ‖(w - c) j‖ ^ 2) < ∑ _j : Fin 3, η ^ 2 :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => hcoord j
      have hsum_val : (∑ _j : Fin 3, η ^ 2) = 3 * η ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]
      rw [hsum_val] at hsum
      have h3 : 3 * η ^ 2 < ε ^ 2 := by
        dsimp [η]
        nlinarith [sq_pos_of_pos hε_pos]
      exact hsum.trans h3
    nlinarith [norm_nonneg (w - c)]

private lemma exists_dummySignedAxisCode
    {M : Type u} [TopologicalSpace M] [ChartedSpace MainE3 M] [IsManifold MainI3 (∞ : ℕ∞ω) M]
    (A : AmbientAtlas M) (p : M) (lc : Option Bool) :
    Nonempty (SignedAxisCode A) := by
  obtain ⟨k, hk⟩ := A.cover p
  let e := A.chart k
  let v := e p
  have hv : v ∈ e.target := e.map_source hk
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp e.open_target v hv
  let η : ℝ := δ / 4
  have hη : 0 < η := by positivity
  have hbase : ∀ j : Fin 3, ∃ q : ℚ, v j - η < q ∧ (q : ℝ) < v j + η := fun j =>
    exists_rat_btwn (by linarith)
  choose base hbase_lo hbase_hi using hbase
  let c : MainE3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i => (base i : ℝ))
  have hc_mem : c ∈ e.target := by
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm]
    have hsq : ‖c - v‖ ^ 2 < δ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hcoord : ∀ j : Fin 3, ‖(c - v) j‖ ^ 2 < η ^ 2 := fun j => by
        rw [Real.norm_eq_abs, PiLp.sub_apply, sq_abs]
        have habs : |c j - v j| < η := by
          rw [abs_lt]
          have hcj : c j = (base j : ℝ) := rfl
          rw [hcj]
          exact ⟨by linarith [hbase_lo j], by linarith [hbase_hi j]⟩
        have h' := abs_lt.mp habs
        exact sq_lt_sq' (by linarith [h'.1]) h'.2
      have hsum := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => hcoord j
      have hsum_val : (∑ _j : Fin 3, η ^ 2) = 3 * η ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]
      rw [hsum_val] at hsum
      have h3 : 3 * η ^ 2 < δ ^ 2 := by dsimp [η]; nlinarith [sq_pos_of_pos hδ_pos]
      exact hsum.trans h3
    nlinarith [norm_nonneg (c - v)]
  have hseg : ∀ y ∈ Set.Icc (base 0 : ℝ) (base 0 : ℝ),
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        (Function.update (fun i => (base i : ℝ)) 0 y) ∈ e.target := by
    intro y hy
    have hy_eq : y = (base 0 : ℝ) := le_antisymm hy.2 hy.1
    rw [hy_eq, Function.update_eq_self]
    exact hc_mem
  obtain ⟨boxLo, boxHi, hdir, hother, hsub⟩ :=
    exists_rat_box_around_segment e.target e.open_target 0 base (base 0) (base 0) le_rfl hseg
  exact ⟨{
    chartIdx := k
    dir := 0
    base := base
    arcLo := base 0
    arcHi := base 0
    boxLo := boxLo
    boxHi := boxHi
    arc_le := le_rfl
    arc_in_box_dir := hdir
    base_in_box := hother
    coordBox_subset := hsub
    liftChoice := lc }⟩

private lemma exists_signedAxisCode_and_lipschitz
    {M : Type u} [TopologicalSpace M] [ChartedSpace MainE3 M]
    [IsManifold MainI3 (∞ : ℕ∞ω) M] [IsManifold MainI3 1 M] [T2Space M]
    (A : AmbientAtlas M) {X : CylinderExponents} {kind : CylinderType}
    (hknot : ¬ kind.isReflected) {J : ℕ} (hJ1 : 1 ≤ J) {cstar : ℚ} (hcstar : 0 < cstar)
    {F : ℝ → Cylinder → M} (hF : ∀ s, ContMDiff CylinderModel MainI3 ∞ (F s))
    (hinj : ∀ s p, Function.Injective (mfderiv CylinderModel MainI3 (F s) p))
    (hQemb : IsQuotientTubeEmbedding X F (J : ℝ) (cstar : ℝ) kind)
    (hrad : 2 < (cstar : ℝ) * (J : ℝ) ^ 2)
    (φ_J : SphereTensor 0)
    (hmat_graph : ∀ q : CylinderSphere,
      IsMaterialPoint X F (J : ℝ) (cstar : ℝ) (F (J : ℝ) (q, tensor0Fun φ_J q)))
    (hproj : kind = CylinderType.projective →
      ∀ qS : CylinderSphere, tensor0Fun φ_J (sphereAntipode qS) = tensor0Fun φ_J qS)
    (hsm : |tensor0Fun φ_J ⟨EuclideanSpace.single 0 1, by simp⟩| < 1 / 8) :
    ∃ (sc : SignedAxisCode A) (Creg_lip : ℕ),
      0 < Creg_lip ∧
      (let s := sc.toSignedAxisData
       s.ambientBox ⊆ F (J : ℝ) '' axialTube (cstar : ℝ) X.m (J : ℝ) ∧
       GraphLipschitzOnBox (F (J : ℝ)) (tensor0Fun φ_J)
         (axialTube (cstar : ℝ) X.m (J : ℝ)) s (Creg_lip : ℝ) ∧
       (∃ y ∈ Set.Icc (s.arcLo : ℝ) (s.arcHi : ℝ),
          IsMaterialPoint X F (J : ℝ) (cstar : ℝ) (s.ambientArc y) ∧
          ∃ q ∈ axialTube (cstar : ℝ) X.m (J : ℝ),
            F (J : ℝ) q = s.ambientArc y ∧ axial q = tensor0Fun φ_J q.1) ∧
       (∀ b : Set (OrientationDoubleCover M), s.liftedBox = some b →
          ∃ Fhat : Cylinder → OrientationDoubleCover M,
            Continuous Fhat ∧
            (∀ q, orientationDoubleCoverProj M (Fhat q) = F (J : ℝ) q) ∧
            b ⊆ Fhat '' axialTube (cstar : ℝ) X.m (J : ℝ))) := by
  let Jr : ℝ := (J : ℝ)
  let F_J : Cylinder → M := F Jr
  let f : CylinderSphere → ℝ := tensor0Fun φ_J
  let tube : Set Cylinder := axialTube (cstar : ℝ) X.m Jr
  let q₀S : CylinderSphere := ⟨EuclideanSpace.single 0 1, by simp⟩
  let q₀ : Cylinder := (q₀S, f q₀S)
  let p₀ : M := F_J q₀
  have hJr_ge1 : (1 : ℝ) ≤ Jr := Nat.one_le_cast.mpr hJ1
  have hJpow : Jr ^ 2 ≤ Jr ^ X.m := pow_le_pow_right₀ hJr_ge1 X.m_ge_two
  have hc_lt : 2 < (cstar : ℝ) * Jr ^ X.m := lt_of_lt_of_le hrad
    (mul_le_mul_of_nonneg_left hJpow (by positivity))
  have hq₀_tube : q₀ ∈ tube := by
    change |f q₀S| < (cstar : ℝ) * Jr ^ X.m
    linarith
  obtain ⟨k, hk_src⟩ := A.cover p₀
  let e : OpenPartialHomeomorph M MainE3 := A.chart k
  have he_atlas : e ∈ (contDiffGroupoid (∞ : ℕ∞ω) MainI3).maximalAtlas M :=
    (contDiffGroupoid (∞ : ℕ∞ω) MainI3).subset_maximalAtlas (A.chart_mem k)
  have hdim : Module.finrank ℝ CylE = Module.finrank ℝ MainE3 := by
    dsimp [CylE, MainE3]
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self,
      finrank_euclideanSpace_fin]
  have hloc_all : IsLocalDiffeomorph CylinderModel MainI3 ∞ F_J :=
    DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv
      F_J (hF Jr) (hinj Jr) hdim
  let hloc := hloc_all q₀
  let Φ := hloc.localInverse
  have hΦ_src : p₀ ∈ Φ.source := hloc.localInverse_mem_source
  have hΦ_tgt : q₀ ∈ Φ.target := hloc.localInverse_mem_target
  have hΦ_eq : ∀ p ∈ Φ.source, F_J (Φ p) = p := fun _ hp => hloc.localInverse_right_inv hp
  have hΦ_p₀ : Φ p₀ = q₀ := hloc.localInverse_left_inv hΦ_tgt
  have hΦ_smooth : ContMDiffOn MainI3 CylinderModel ∞ Φ Φ.source := by
    intro p hp
    have hev : F_J ∘ Φ =ᶠ[𝓝 p] id := by
      filter_upwards [Φ.open_source.mem_nhds hp] with y hy
      exact hΦ_eq y hy
    open DifferentialGeometry.Topology.Manifold in
    have hcont : ContMDiffAt MainI3 CylinderModel ∞ Φ p :=
      contMDiffAt_of_continuousAt_of_comp_isLocalDiffeomorphAt
        (hloc_all (Φ p)) (Φ.toOpenPartialHomeomorph.continuousAt hp)
        (contMDiffAt_id.congr_of_eventuallyEq hev)
    exact hcont.contMDiffWithinAt
  have htube_open : IsOpen tube := isOpen_lt continuous_snd.abs continuous_const
  let U_M : Set M := (e.source ∩ Φ.source) ∩ Φ ⁻¹' tube
  have hU_M_open : IsOpen U_M := by
    have hpre : IsOpen (Φ.source ∩ Φ ⁻¹' tube) :=
      Φ.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage Φ.open_source htube_open
    have hUeq : U_M = e.source ∩ (Φ.source ∩ Φ ⁻¹' tube) := by ext x; simp [U_M]; tauto
    rw [hUeq]
    exact e.open_source.inter hpre
  let U₀ : Set MainE3 := e.target ∩ e.symm ⁻¹' U_M
  have hU₀_open : IsOpen U₀ :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target hU_M_open
  let v₀ : MainE3 := e p₀
  have hv₀_mem : v₀ ∈ U₀ := by
    refine ⟨e.map_source hk_src, ?_⟩
    rw [Set.mem_preimage, e.left_inv hk_src]
    exact ⟨⟨hk_src, hΦ_src⟩, by simpa [hΦ_p₀] using hq₀_tube⟩
  let g : MainE3 → Cylinder := fun v => Φ (e.symm v)
  let r : MainE3 → ℝ := fun v => (g v).2 - f (g v).1
  have hf_smooth : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f := by
    intro qS
    have h0 := Tensor0SBundle.tensor0SField_eval_cmdAt_slots (I := 𝓡 2) (M := CylinderSphere)
      φ_J (x₀ := qS) (fun a : Fin 0 => a.elim0) (fun a => a.elim0)
    exact h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
      dsimp [f, tensor0Fun]; congr 1; funext a; exact a.elim0)
  have he_symm_sm : ContMDiffOn 𝓘(ℝ, MainE3) MainI3 ∞ e.symm e.target :=
    contMDiffOn_symm_of_mem_maximalAtlas he_atlas
  have hg_sm : ContMDiffOn 𝓘(ℝ, MainE3) CylinderModel ∞ g U₀ := by
    refine hΦ_smooth.comp (he_symm_sm.mono fun _ hv => hv.1) fun _ hv => hv.2.1.2
  have hr_sm : ContMDiffOn 𝓘(ℝ, MainE3) 𝓘(ℝ, ℝ) ∞ r U₀ := by
    have hg1 : ContMDiffOn 𝓘(ℝ, MainE3) (𝓡 2) ∞ (fun v => (g v).1) U₀ :=
      (contMDiff_fst (I := 𝓡 2) (J := 𝓘(ℝ, ℝ)) (M := CylinderSphere) (N := ℝ)).comp_contMDiffOn
        hg_sm
    have hg2 : ContMDiffOn 𝓘(ℝ, MainE3) 𝓘(ℝ, ℝ) ∞ (fun v => (g v).2) U₀ :=
      (contMDiff_snd (I := 𝓡 2) (J := 𝓘(ℝ, ℝ)) (M := CylinderSphere) (N := ℝ)).comp_contMDiffOn
        hg_sm
    exact hg2.sub (hf_smooth.comp_contMDiffOn hg1)
  have hr_cd : ContDiffOn ℝ ∞ r U₀ := contMDiffOn_iff_contDiffOn.mp hr_sm
  have hr_diff : ∀ v ∈ U₀, DifferentiableAt ℝ r v := fun v hv => by
    have hcd : ContDiffAt ℝ (∞ : WithTop ℕ∞) r v :=
      (hr_cd v hv).contDiffAt (hU₀_open.mem_nhds hv)
    exact hcd.differentiableAt (by simp)
  have hr_fderiv_cont : ContinuousOn (fderiv ℝ r) U₀ :=
    hr_cd.continuousOn_fderiv_of_isOpen hU₀_open (by simp)
  have hrv₀ : r v₀ = 0 := by
    have he_inv : e.symm v₀ = p₀ := e.left_inv hk_src
    simp [r, g, he_inv, hΦ_p₀, q₀]
  have hdf_ne : fderiv ℝ r v₀ ≠ 0 := by
    let γ : ℝ → MainE3 := fun t => e (F_J (q₀S, f q₀S + t))
    have hq0_add : (q₀S, f q₀S + (0 : ℝ)) = q₀ := by simp [q₀]
    have hγ_at0 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, MainE3) ∞ γ 0 := by
      have he_at : ContMDiffAt MainI3 𝓘(ℝ, MainE3) ∞ e p₀ :=
        (contMDiffOn_of_mem_maximalAtlas he_atlas).contMDiffAt (e.open_source.mem_nhds hk_src)
      have hcurve : ContMDiffAt 𝓘(ℝ, ℝ) CylinderModel ∞
          (fun t : ℝ => (q₀S, f q₀S + t)) 0 :=
        contMDiffAt_const.prodMk (contMDiffAt_const.add contMDiffAt_id)
      have hF0 : ContMDiffAt CylinderModel MainI3 ∞ (F Jr) (q₀S, f q₀S + 0) := by
        simpa only [hq0_add] using hF Jr q₀
      have he_at' : ContMDiffAt MainI3 𝓘(ℝ, MainE3) ∞ e (F_J (q₀S, f q₀S + 0)) := by
        simpa only [F_J, q₀, hq0_add] using he_at
      exact he_at'.comp (0 : ℝ) (hF0.comp (0 : ℝ) hcurve)
    have hγ_diff : DifferentiableAt ℝ γ 0 :=
      (contMDiffAt_iff_contDiffAt.mp hγ_at0).differentiableAt (by decide)
    have hγ0 : γ 0 = v₀ := by simp [γ, F_J, q₀, v₀, p₀]
    have hfd0 : HasFDerivAt r (fderiv ℝ r v₀) (γ 0) := by
      rw [hγ0]
      exact (hr_diff v₀ hv₀_mem).hasFDerivAt
    have hrγ_deriv : HasDerivAt (r ∘ γ) (fderiv ℝ r v₀ (deriv γ 0)) 0 :=
      hfd0.comp_hasDerivAt 0 hγ_diff.hasDerivAt
    have hcurve_cont : Continuous (fun t : ℝ => (q₀S, f q₀S + t)) :=
      continuous_const.prodMk (continuous_const.add continuous_id)
    have hrγ_id : r ∘ γ =ᶠ[𝓝 (0 : ℝ)] id := by
      have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), (q₀S, f q₀S + t) ∈ Φ.target :=
        hcurve_cont.continuousAt (by simpa only [hq0_add] using Φ.open_target.mem_nhds hΦ_tgt)
      have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), F_J (q₀S, f q₀S + t) ∈ e.source :=
        ((hF Jr).continuous.comp hcurve_cont).continuousAt
          (by simpa only [Function.comp_apply, F_J, q₀, hq0_add] using
            e.open_source.mem_nhds hk_src)
      filter_upwards [h1, h2] with t ht_tgt ht_src
      change (Φ (e.symm (e (F_J (q₀S, f q₀S + t))))).2 -
          f (Φ (e.symm (e (F_J (q₀S, f q₀S + t))))).1 = t
      rw [e.left_inv ht_src, hloc.localInverse_left_inv ht_tgt]
      ring
    have hid_deriv : HasDerivAt (r ∘ γ) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq hrγ_id
    have h1 := hrγ_deriv.unique hid_deriv
    intro h0
    rw [h0, zero_apply] at h1
    exact one_ne_zero h1.symm
  have hdir_ex : ∃ dir : Fin 3, fderiv ℝ r v₀ (EuclideanSpace.single dir 1) ≠ 0 := by
    by_contra h
    push Not at h
    apply hdf_ne
    ext v
    have hv_sum : v = ∑ i : Fin 3, v i • EuclideanSpace.single i (1 : ℝ) := by
      simpa using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v |>.symm
    rw [hv_sum, map_sum]
    simp [map_smul, h]
  obtain ⟨dir, hdir_ne⟩ := hdir_ex
  let edir : MainE3 := EuclideanSpace.single dir 1
  have hline_deriv : HasDerivAt (fun t : ℝ => r (v₀ + t • edir)) (fderiv ℝ r v₀ edir) 0 := by
    have hl : HasDerivAt (fun t : ℝ => v₀ + t • edir) edir 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const edir |>.const_add v₀
    have h0v : v₀ + (0 : ℝ) • edir = v₀ := by simp
    have hfd := (hr_diff v₀ hv₀_mem).hasFDerivAt
    rw [← h0v] at hfd
    have hcomp := hfd.comp_hasDerivAt 0 hl
    simpa only [Function.comp_def, h0v] using hcomp
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧
      (∀ t ∈ Set.Icc (-δ) δ, v₀ + t • edir ∈ U₀) ∧
      r (v₀ - δ • edir) * r (v₀ + δ • edir) < 0 := by
    obtain ⟨ρ, hρ_pos, hρ_ball⟩ := Metric.isOpen_iff.mp hU₀_open v₀ hv₀_mem
    have hslo : Tendsto (fun t : ℝ => (r (v₀ + t • edir) - r v₀) / t) (𝓝[≠] (0 : ℝ))
        (𝓝 (fderiv ℝ r v₀ edir)) := by
      have hslo0 := hasDerivAt_iff_tendsto_slope.mp hline_deriv
      refine hslo0.congr' (eventually_nhdsWithin_of_forall fun t _ => ?_)
      rw [slope_def_field]
      simp only [zero_smul, add_zero, sub_zero]
    have hneg_map : Tendsto (fun t : ℝ => -t) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa only [neg_zero] using
          (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun _ ht => neg_ne_zero.mpr ht)
    have hprod_lim : Tendsto (fun t : ℝ =>
        ((r (v₀ - t • edir) - 0) / (-t)) * ((r (v₀ + t • edir) - 0) / t)) (𝓝[≠] (0 : ℝ))
        (𝓝 (fderiv ℝ r v₀ edir * fderiv ℝ r v₀ edir)) := by
      have hneg := hslo.comp hneg_map
      simp only [Function.comp_def, hrv₀, neg_smul, ← sub_eq_add_neg] at hneg hslo
      exact hneg.mul hslo
    have hpos_lim : 0 < fderiv ℝ r v₀ edir * fderiv ℝ r v₀ edir :=
      mul_self_pos.mpr hdir_ne
    have hev_pos := hprod_lim.eventually (lt_mem_nhds hpos_lim)
    have hev_ball : ∀ᶠ (t : ℝ) in 𝓝[≠] (0 : ℝ), t ∈ Metric.ball (0 : ℝ) (ρ / 2) :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 (by positivity))
    obtain ⟨δ, hδ_ball, hδ_sign, hδ_ne⟩ := (hev_ball.and (hev_pos.and self_mem_nhdsWithin)).exists
    have hδ_abs_lt : |δ| < ρ / 2 := by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hδ_ball
    have hδ_abs : 0 < |δ| := abs_pos.mpr hδ_ne
    refine ⟨|δ|, hδ_abs, fun t ht => ?_, ?_⟩
    · refine hρ_ball ?_
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      have hed_norm : ‖edir‖ = 1 := by simp [edir]
      rw [hed_norm, mul_one]
      have htab : |t| ≤ |δ| := abs_le.mpr ht
      linarith [hδ_abs_lt]
    · have hsign_neg : (r (v₀ - δ • edir) / (-δ)) * (r (v₀ + δ • edir) / δ) > 0 := by
        simpa [sub_zero] using hδ_sign
      have hδ0 : δ ≠ 0 := hδ_ne
      have hmul_eq : r (v₀ - δ • edir) * r (v₀ + δ • edir) =
          -((r (v₀ - δ • edir) / (-δ)) * (r (v₀ + δ • edir) / δ)) * δ ^ 2 := by
        field_simp [hδ0]
      have hneg_prod : r (v₀ - δ • edir) * r (v₀ + δ • edir) < 0 := by
        rw [hmul_eq]
        nlinarith [sq_pos_of_ne_zero hδ_ne]
      rcases le_total 0 δ with h0 | h0
      · rwa [abs_of_nonneg h0]
      · rw [abs_of_nonpos h0, neg_smul, sub_neg_eq_add, ← sub_eq_add_neg, mul_comm]
        exact hneg_prod
  obtain ⟨δ, hδ_pos, hδ_U, hδ_opp⟩ := hδ_ex
  have hr_cont : ContinuousOn r U₀ := hr_sm.continuousOn
  have hcont_lo : ContinuousAt r (v₀ - δ • edir) := by
    have hmem : v₀ - δ • edir ∈ U₀ := by
      simpa [sub_eq_add_neg, neg_smul] using hδ_U (-δ) ⟨le_rfl, by linarith⟩
    exact hr_cont.continuousAt (hU₀_open.mem_nhds hmem)
  have hcont_hi : ContinuousAt r (v₀ + δ • edir) :=
    hr_cont.continuousAt (hU₀_open.mem_nhds (hδ_U δ ⟨by linarith, le_rfl⟩))
  have hseg_open : ∀ t ∈ Set.Icc (v₀ dir - δ) (v₀ dir + δ),
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        (Function.update (fun i => v₀ i) dir t) ∈ U₀ := by
    intro t ht
    have heq : (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        (Function.update (fun i => v₀ i) dir t) = v₀ + (t - v₀ dir) • edir := by
      ext i
      by_cases hi : i = dir
      · subst hi; simp [edir]
      · simp [edir, hi]
    rw [heq]
    exact hδ_U (t - v₀ dir) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hε_ex : ∃ ε_s : ℝ, 0 < ε_s ∧
      ∀ t ∈ Set.Icc (v₀ dir - δ) (v₀ dir + δ),
        Metric.ball ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
          (Function.update (fun i => v₀ i) dir t)) ε_s ⊆ U₀ := by
    let γ₀ : ℝ → MainE3 := fun t =>
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm (Function.update (fun i => v₀ i) dir t)
    have hK₀ : IsCompact (γ₀ '' Set.Icc (v₀ dir - δ) (v₀ dir + δ)) :=
      isCompact_Icc.image ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
        (continuous_pi_iff.mpr fun i => by
          by_cases hi : i = dir
          · subst hi; simp only [Function.update_self]; exact continuous_id
          · simpa [hi] using continuous_const))
    have hK₀_sub : γ₀ '' Set.Icc (v₀ dir - δ) (v₀ dir + δ) ⊆ U₀ := by
      rintro _ ⟨t, ht, rfl⟩; exact hseg_open t ht
    obtain ⟨ε, hε, hth⟩ := hK₀.exists_thickening_subset_open hU₀_open hK₀_sub
    refine ⟨ε, hε, fun t ht w hw => hth ?_⟩
    rw [Metric.mem_thickening_iff]
    exact ⟨γ₀ t, ⟨t, ht, rfl⟩, hw⟩
  obtain ⟨ε_s, hε_s_pos, hseg_ball⟩ := hε_ex
  have hprod_cont : ContinuousAt (fun q : MainE3 × MainE3 => r q.1 * r q.2)
      (v₀ - δ • edir, v₀ + δ • edir) :=
    (ContinuousAt.comp (g := r) (f := Prod.fst) hcont_lo continuousAt_fst).mul
      (ContinuousAt.comp (g := r) (f := Prod.snd) hcont_hi continuousAt_snd)
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_sub⟩ :=
    Metric.continuousAt_iff.mp hprod_cont |r (v₀ - δ • edir) * r (v₀ + δ • edir)|
      (abs_pos.mpr hδ_opp.ne)
  let σ : ℝ := min (ε_s / 3) (min (ρ₁ / 3) (δ / 4))
  have hσ_pos : 0 < σ := by positivity
  have hbase_rat : ∀ j : Fin 3, ∃ q : ℚ, |v₀ j - (q : ℝ)| < σ := fun j => by
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show v₀ j < v₀ j + σ by linarith)
    exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose base hbase_close using hbase_rat
  obtain ⟨arcLo, harcLo1, harcLo2⟩ :=
    exists_rat_btwn (show v₀ dir - δ < v₀ dir - δ + σ by linarith)
  obtain ⟨arcHi, harcHi1, harcHi2⟩ :=
    exists_rat_btwn (show v₀ dir + δ - σ < v₀ dir + δ by linarith)
  have harc_le : arcLo ≤ arcHi := by
    exact_mod_cast (show (arcLo : ℝ) ≤ (arcHi : ℝ) by
      have : σ ≤ δ / 4 := (min_le_right _ _).trans (min_le_right _ _)
      linarith)
  have hcoord_close : ∀ t : ℝ, t ∈ Set.Icc (arcLo : ℝ) (arcHi : ℝ) →
      ∃ t₀ ∈ Set.Icc (v₀ dir - δ) (v₀ dir + δ),
        dist ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
            (Function.update (fun i => (base i : ℝ)) dir t))
          ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
            (Function.update (fun i => v₀ i) dir t₀)) < ε_s := by
    intro t ht
    refine ⟨t, ⟨by linarith [ht.1, harcLo1], by linarith [ht.2, harcHi2]⟩, ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖((WithLp.equiv 2 (Fin 3 → ℝ)).symm
          (Function.update (fun i => (base i : ℝ)) dir t)) -
        ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
          (Function.update (fun i => v₀ i) dir t))‖ ^ 2 < ε_s ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hcoord : ∀ j : Fin 3, ‖((WithLp.equiv 2 (Fin 3 → ℝ)).symm
            (Function.update (fun i => (base i : ℝ)) dir t) -
          (WithLp.equiv 2 (Fin 3 → ℝ)).symm
            (Function.update (fun i => v₀ i) dir t)) j‖ ^ 2 < (ε_s / 3) ^ 2 := by
        intro j
        rw [Real.norm_eq_abs, PiLp.sub_apply, sq_abs]
        by_cases hj : j = dir
        · subst hj
          change (Function.update (fun i => (base i : ℝ)) j t j -
            Function.update (fun i => v₀ i) j t j) ^ 2 < (ε_s / 3) ^ 2
          rw [Function.update_self, Function.update_self, sub_self, zero_pow two_ne_zero]
          exact sq_pos_of_pos (div_pos hε_s_pos (by norm_num))
        · have h1 : |(base j : ℝ) - v₀ j| < σ := by
            simpa only [abs_sub_comm] using hbase_close j
          have h2 : σ ≤ ε_s / 3 := min_le_left _ _
          have h' := abs_lt.mp (lt_of_lt_of_le h1 h2)
          have hdiff : ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
              (Function.update (fun i => (base i : ℝ)) dir t)).ofLp j -
            ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
              (Function.update (fun i => v₀ i) dir t)).ofLp j = (base j : ℝ) - v₀ j := by
            change Function.update (fun i => (base i : ℝ)) dir t j -
              Function.update (fun i => v₀ i) dir t j = (base j : ℝ) - v₀ j
            rw [Function.update_of_ne hj, Function.update_of_ne hj]
          rw [hdiff]
          exact sq_lt_sq' (by linarith [h'.1]) h'.2
      have hsum := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => hcoord j
      have hsum_val : (∑ _j : Fin 3, (ε_s / 3) ^ 2) = 3 * (ε_s / 3) ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]
      rw [hsum_val] at hsum
      have h3 : 3 * (ε_s / 3) ^ 2 < ε_s ^ 2 := by nlinarith [sq_pos_of_pos hε_s_pos]
      exact hsum.trans h3
    exact (sq_lt_sq₀ (norm_nonneg _) hε_s_pos.le).mp hsq
  have hseg_rat : ∀ y ∈ Set.Icc (arcLo : ℝ) (arcHi : ℝ),
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        (Function.update (fun i => (base i : ℝ)) dir y) ∈ U₀ := by
    intro y hy
    obtain ⟨t₀, ht₀, hdist⟩ := hcoord_close y hy
    exact hseg_ball t₀ ht₀ hdist
  obtain ⟨boxLo, boxHi, hdir_box, hother_box, hbox_sub_U₀⟩ :=
    exists_rat_box_around_segment U₀ hU₀_open dir base arcLo arcHi harc_le hseg_rat
  let sc : SignedAxisCode A :=
    { chartIdx := k
      dir := dir
      base := base
      arcLo := arcLo
      arcHi := arcHi
      boxLo := boxLo
      boxHi := boxHi
      arc_le := harc_le
      arc_in_box_dir := hdir_box
      base_in_box := hother_box
      coordBox_subset := fun w hw => (hbox_sub_U₀ hw).1
      liftChoice := some true }
  let s : SignedAxisData M := sc.toSignedAxisData
  have hs_box_sub : s.coordBox ⊆ U₀ := hbox_sub_U₀
  have h_arc_opp : r (s.coordArc (arcLo : ℝ)) * r (s.coordArc (arcHi : ℝ)) < 0 := by
    have hdist1 : dist (s.coordArc (arcLo : ℝ)) (v₀ - δ • edir) < ρ₁ := by
      rw [dist_eq_norm]
      have hsq : ‖s.coordArc (arcLo : ℝ) - (v₀ - δ • edir)‖ ^ 2 < ρ₁ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        have hcoord : ∀ j : Fin 3, ‖(s.coordArc (arcLo : ℝ) - (v₀ - δ • edir)) j‖ ^ 2 <
            (ρ₁ / 3) ^ 2 := by
          intro j
          rw [Real.norm_eq_abs, PiLp.sub_apply, sq_abs, PiLp.sub_apply, PiLp.smul_apply,
            smul_eq_mul]
          by_cases hj : j = dir
          · subst hj
            have h1 : s.coordArc (arcLo : ℝ) j = (arcLo : ℝ) := by
              change Function.update (fun i => (base i : ℝ)) j (arcLo : ℝ) j = (arcLo : ℝ)
              exact Function.update_self _ _ _
            have h2 : edir j = 1 := by simp [edir]
            rw [h1, h2, mul_one]
            have hlt : |(arcLo : ℝ) - (v₀ j - δ)| < ρ₁ / 3 := by
              rw [abs_lt]
              have hσ1 : σ ≤ ρ₁ / 3 := (min_le_right _ _).trans (min_le_left _ _)
              exact ⟨by linarith, by linarith⟩
            have h' := abs_lt.mp hlt
            exact sq_lt_sq' (by linarith [h'.1]) h'.2
          · have h1 : s.coordArc (arcLo : ℝ) j = (base j : ℝ) := by
              change Function.update (fun i => (base i : ℝ)) dir (arcLo : ℝ) j = (base j : ℝ)
              exact Function.update_of_ne hj _ _
            have h2 : edir j = 0 := by simp [edir, hj]
            rw [h1, h2, mul_zero, sub_zero]
            have hσ1 : σ ≤ ρ₁ / 3 := (min_le_right _ _).trans (min_le_left _ _)
            have hlt : |(base j : ℝ) - v₀ j| < ρ₁ / 3 :=
              lt_of_lt_of_le (by simpa only [abs_sub_comm] using hbase_close j) hσ1
            have h' := abs_lt.mp hlt
            exact sq_lt_sq' (by linarith [h'.1]) h'.2
        have hsum := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => hcoord j
        have hsum_val : (∑ _j : Fin 3, (ρ₁ / 3) ^ 2) = 3 * (ρ₁ / 3) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
        rw [hsum_val] at hsum
        have h3 : 3 * (ρ₁ / 3) ^ 2 < ρ₁ ^ 2 := by nlinarith [sq_pos_of_pos hρ₁_pos]
        exact hsum.trans h3
      exact (sq_lt_sq₀ (norm_nonneg _) hρ₁_pos.le).mp hsq
    have hdist2 : dist (s.coordArc (arcHi : ℝ)) (v₀ + δ • edir) < ρ₁ := by
      rw [dist_eq_norm]
      have hsq : ‖s.coordArc (arcHi : ℝ) - (v₀ + δ • edir)‖ ^ 2 < ρ₁ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        have hcoord : ∀ j : Fin 3, ‖(s.coordArc (arcHi : ℝ) - (v₀ + δ • edir)) j‖ ^ 2 <
            (ρ₁ / 3) ^ 2 := by
          intro j
          rw [Real.norm_eq_abs, PiLp.sub_apply, sq_abs, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul]
          by_cases hj : j = dir
          · subst hj
            have h1 : s.coordArc (arcHi : ℝ) j = (arcHi : ℝ) := by
              change Function.update (fun i => (base i : ℝ)) j (arcHi : ℝ) j = (arcHi : ℝ)
              exact Function.update_self _ _ _
            have h2 : edir j = 1 := by simp [edir]
            rw [h1, h2, mul_one]
            have hlt : |(arcHi : ℝ) - (v₀ j + δ)| < ρ₁ / 3 := by
              rw [abs_lt]
              have hσ1 : σ ≤ ρ₁ / 3 := (min_le_right _ _).trans (min_le_left _ _)
              exact ⟨by linarith, by linarith⟩
            have h' := abs_lt.mp hlt
            exact sq_lt_sq' (by linarith [h'.1]) h'.2
          · have h1 : s.coordArc (arcHi : ℝ) j = (base j : ℝ) := by
              change Function.update (fun i => (base i : ℝ)) dir (arcHi : ℝ) j = (base j : ℝ)
              exact Function.update_of_ne hj _ _
            have h2 : edir j = 0 := by simp [edir, hj]
            rw [h1, h2, mul_zero, add_zero]
            have hσ1 : σ ≤ ρ₁ / 3 := (min_le_right _ _).trans (min_le_left _ _)
            have hlt : |(base j : ℝ) - v₀ j| < ρ₁ / 3 :=
              lt_of_lt_of_le (by simpa only [abs_sub_comm] using hbase_close j) hσ1
            have h' := abs_lt.mp hlt
            exact sq_lt_sq' (by linarith [h'.1]) h'.2
        have hsum := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => hcoord j
        have hsum_val : (∑ _j : Fin 3, (ρ₁ / 3) ^ 2) = 3 * (ρ₁ / 3) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
        rw [hsum_val] at hsum
        have h3 : 3 * (ρ₁ / 3) ^ 2 < ρ₁ ^ 2 := by nlinarith [sq_pos_of_pos hρ₁_pos]
        exact hsum.trans h3
      exact (sq_lt_sq₀ (norm_nonneg _) hρ₁_pos.le).mp hsq
    have hprod_dist : dist (s.coordArc (arcLo : ℝ), s.coordArc (arcHi : ℝ))
        (v₀ - δ • edir, v₀ + δ • edir) < ρ₁ :=
      max_lt hdist1 hdist2
    have hclose := hρ₁_sub hprod_dist
    rw [Real.dist_eq] at hclose
    have hneg := abs_lt.mp hclose
    rw [abs_of_neg hδ_opp] at hneg
    linarith [hneg.2]
  have hcomp_box : IsCompact s.coordBox := by
    have hbox_eq : s.coordBox =
        (WithLp.equiv 2 (Fin 3 → ℝ)).symm ''
          Set.pi Set.univ (fun i : Fin 3 => Set.Icc (s.boxLo i : ℝ) (s.boxHi i : ℝ)) := by
      ext w
      constructor
      · intro hw
        refine ⟨(WithLp.equiv 2 (Fin 3 → ℝ)) w, fun i _ => hw i, rfl⟩
      · rintro ⟨w', hw', rfl⟩ i
        exact hw' i (Set.mem_univ i)
    rw [hbox_eq]
    exact (isCompact_univ_pi fun _ => isCompact_Icc).image
      (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ))
  have hconv_box : Convex ℝ s.coordBox := by
    intro u hu v hv a b ha hb hab i
    exact (convex_Icc (s.boxLo i : ℝ) (s.boxHi i : ℝ)) (hu i) (hv i) ha hb hab
  have hne_box : s.coordBox.Nonempty := ⟨s.coordArc (arcLo : ℝ),
    s.coordArc_mem_coordBox le_rfl (by exact_mod_cast harc_le)⟩
  obtain ⟨v_max, _, hv_max⟩ := hcomp_box.exists_isMaxOn hne_box
    (hr_fderiv_cont.norm.mono hs_box_sub)
  let K_lip : ℝ := ‖fderiv ℝ r v_max‖
  let Creg_lip : ℕ := max (Nat.ceil K_lip) 1
  have hCreg_pos : 0 < Creg_lip := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hmvt : ∀ v ∈ s.coordBox, ∀ v' ∈ s.coordBox,
      |r v - r v'| ≤ (Creg_lip : ℝ) * ‖v - v'‖ := by
    intro v hv v' hv'
    have hbound : ∀ x ∈ s.coordBox, ‖fderiv ℝ r x‖ ≤ (Creg_lip : ℝ) := fun x hx =>
      (hv_max hx).trans ((Nat.le_ceil K_lip).trans (by exact_mod_cast le_max_left _ 1))
    simpa only [Real.norm_eq_abs] using
      hconv_box.norm_image_sub_le_of_norm_fderiv_le
        (fun x hx => hr_diff x (hs_box_sub hx)) hbound hv' hv
  have hrc_arc : ContinuousOn (fun y : ℝ => r (s.coordArc y))
      (Set.Icc (s.arcLo : ℝ) (s.arcHi : ℝ)) := by
    refine hr_sm.continuousOn.comp ?_ (fun y hy => hs_box_sub
      (s.coordArc_mem_coordBox hy.1 hy.2))
    refine ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp ?_).continuousOn
    rw [continuous_pi_iff]
    intro j
    by_cases hj : j = s.dir
    · rw [hj]
      have heq : (fun y : ℝ => Function.update (fun k => (s.base k : ℝ)) s.dir y s.dir) =
          id := by
        ext y; simp
      rw [heq]
      exact continuous_id
    · have heq : (fun y : ℝ => Function.update (fun k => (s.base k : ℝ)) s.dir y j) =
          fun _ => (s.base j : ℝ) := by
        ext y; exact Function.update_of_ne hj _ _
      rw [heq]
      exact continuous_const
  have h0_mem : (0 : ℝ) ∈ Set.Icc (r (s.coordArc (s.arcLo : ℝ)))
        (r (s.coordArc (s.arcHi : ℝ))) ∨
      (0 : ℝ) ∈ Set.Icc (r (s.coordArc (s.arcHi : ℝ)))
        (r (s.coordArc (s.arcLo : ℝ))) := by
    have h_arc_opp' :
        r (s.coordArc (s.arcLo : ℝ)) * r (s.coordArc (s.arcHi : ℝ)) < 0 := h_arc_opp
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul h_arc_opp'.ne) with hneg | hpos
    · left
      refine ⟨hneg.le, le_of_not_gt fun hhi_neg => ?_⟩
      exact absurd (mul_pos_of_neg_of_neg hneg hhi_neg) (not_lt.mpr h_arc_opp'.le)
    · right
      refine ⟨le_of_not_gt fun hhi_pos => ?_, hpos.le⟩
      exact absurd (mul_pos hpos hhi_pos) (not_lt.mpr h_arc_opp'.le)
  have hy_ex : ∃ y ∈ Set.Icc (s.arcLo : ℝ) (s.arcHi : ℝ), r (s.coordArc y) = 0 := by
    rcases h0_mem with h0 | h0
    · exact intermediate_value_Icc (by exact_mod_cast harc_le) hrc_arc h0
    · exact intermediate_value_Icc' (by exact_mod_cast harc_le) hrc_arc h0
  obtain ⟨y, hy_mem, hy_eq⟩ := hy_ex
  let qy : Cylinder := g (s.coordArc y)
  have hy_box : s.coordArc y ∈ s.coordBox := s.coordArc_mem_coordBox hy_mem.1 hy_mem.2
  have hqy_tube : qy ∈ tube := (hs_box_sub hy_box).2.2
  have hFqy : F_J qy = s.ambientArc y := hΦ_eq _ (hs_box_sub hy_box).2.1.2
  have hqy_graph : axial qy = f qy.1 := sub_eq_zero.mp hy_eq
  refine ⟨sc, Creg_lip, hCreg_pos, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨g v, (hs_box_sub hv).2.2, hΦ_eq _ (hs_box_sub hv).2.1.2⟩
  · intro p hp p' hp' q hq q' hq' hFq hFq'
    obtain ⟨v, hv, rfl⟩ := hp
    obtain ⟨v', hv', rfl⟩ := hp'
    have hveq : s.chart (s.chart.symm v) = v := s.chart.right_inv (hs_box_sub hv).1
    have hv'eq : s.chart (s.chart.symm v') = v' := s.chart.right_inv (hs_box_sub hv').1
    rw [hveq, hv'eq]
    have hFg : F_J (g v) = s.chart.symm v := hΦ_eq _ (hs_box_sub hv).2.1.2
    have hFg' : F_J (g v') = s.chart.symm v' := hΦ_eq _ (hs_box_sub hv').2.1.2
    have h_res : ∀ (q₁ : Cylinder) (v₁ : MainE3),
        q₁ ∈ tube → v₁ ∈ s.coordBox → F_J q₁ = F_J (g v₁) →
        axial q₁ - f q₁.1 = r v₁ := by
      intro q₁ v₁ hq₁ hv₁ hFq₁
      have hrel := ((hQemb Jr le_rfl).2.1 q₁ hq₁ (g v₁) (hs_box_sub hv₁).2.2).mp hFq₁
      cases kind with
      | product =>
        simp only [CylinderType.deck, id_eq] at hrel
        rw [show q₁ = g v₁ from by rcases hrel with h | h <;> exact h]
        rfl
      | projective =>
        simp only [CylinderType.deck] at hrel
        rcases hrel with h_eq | h_ant
        · rw [h_eq]; rfl
        · change q₁.2 - f q₁.1 = (g v₁).2 - f (g v₁).1
          have hax : q₁.2 = (g v₁).2 := by
            have := congrArg Prod.snd h_ant; simpa [projectiveMap] using this
          have hsp : q₁.1 = sphereAntipode (g v₁).1 := by
            have := congrArg Prod.fst h_ant
            simpa [projectiveMap, sphereAntipode] using this
          rw [hax, hsp]
          dsimp only [f]
          rw [hproj rfl]
      | reflected => exact (hknot trivial).elim
    rw [h_res q v hq hv (hFq.trans hFg.symm), h_res q' v' hq' hv' (hFq'.trans hFg'.symm)]
    exact hmvt v hv v' hv'
  · have hqy_eq : qy = (qy.1, f qy.1) := Prod.ext rfl hqy_graph
    have hqy_mat : IsMaterialPoint X F (J : ℝ) (cstar : ℝ) (s.ambientArc y) := by
      rw [← hFqy, hqy_eq]
      exact hmat_graph qy.1
    exact ⟨y, hy_mem, hqy_mat, qy, hqy_tube, hFqy, hqy_graph⟩
  · intro b hb
    have hb_eq : b = s.ambientBoxLift true := by
      simpa [s, sc, SignedAxisData.liftedBox, SignedAxisCode.toSignedAxisData] using hb.symm
    let n₀ : OrientationDoubleCover M := s.liftSection true (s.ambientArc y)
    have hn₀ : orientationDoubleCoverProj M n₀ = F_J qy := by
      rw [hFqy]
      exact s.liftSection_proj true (s.ambientBox_subset_source
        (s.ambientArc_mem_ambientBox hy_mem.1 hy_mem.2))
    have _ : SimplyConnectedSpace Cylinder := SimplyConnectedSpace.prod CylinderSphere ℝ
    have _ : LocallyPathConnectedSpace Cylinder :=
      DifferentialGeometry.Topology.Manifold.locallyPathConnectedSpace_of_modelWithCorners
        CylinderModel
    have hcov : IsCoveringMap (orientationDoubleCoverProj M) :=
      DifferentialGeometry.Topology.Manifold.tangentOrientationProjection_isCoveringMap
        threeSpace_finrank
    obtain ⟨Fhat, ⟨hFhat_q, hFhat_proj⟩, _⟩ :=
      hcov.existsUnique_continuousMap_lifts ⟨F_J, (hF Jr).continuous⟩ qy n₀ hn₀
    have hproj_pt : ∀ q, orientationDoubleCoverProj M (Fhat q) = F_J q :=
      fun q => congrFun hFhat_proj q
    have hg_cont : ContinuousOn g s.coordBox := by
      refine Φ.toOpenPartialHomeomorph.continuousOn.comp (e.continuousOn_symm.mono ?_) ?_
      · exact fun v hv => (hs_box_sub hv).1
      · exact fun v hv => (hs_box_sub hv).2.1.2
    have hlift_cont : ContinuousOn (fun v => s.liftSection true (s.chart.symm v)) s.coordBox := by
      refine (s.liftSection_continuousOn true).comp (e.continuousOn_symm.mono ?_) ?_
      · exact fun v hv => (hs_box_sub hv).1
      · exact fun v hv => (hs_box_sub hv).2.1.1
    have hcomp_eq : s.coordBox.EqOn
        (orientationDoubleCoverProj M ∘ (fun v => Fhat (g v)))
        (orientationDoubleCoverProj M ∘ (fun v => s.liftSection true (s.chart.symm v))) := by
      intro v hv
      simp only [Function.comp_apply, hproj_pt]
      rw [hΦ_eq _ (hs_box_sub hv).2.1.2,
        s.liftSection_proj true (s.chart.map_target (hs_box_sub hv).1)]
      rfl
    have heq_y : Fhat (g (s.coordArc y)) = s.liftSection true (s.chart.symm (s.coordArc y)) := by
      simpa [qy, n₀, s, sc, SignedAxisCode.toSignedAxisData,
        SignedAxisData.ambientArc] using hFhat_q
    have heq_box := hcov.eqOn_of_comp_eqOn
      hconv_box.isPreconnected (Fhat.continuous.comp_continuousOn hg_cont) hlift_cont
      hcomp_eq hy_box heq_y
    refine ⟨Fhat, Fhat.continuous, hproj_pt, ?_⟩
    rw [hb_eq]
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨g v, (hs_box_sub hv).2.2, heq_box hv⟩

/-- **Parameterized pointwise marking-code and witness construction directly from ONE selected
coherent chart family (`paper/generic-type-i.tex:15237, 15274--15280, 15624, 18203--18218`).**
Takes any horizon-chosen derivative precision `defaultExponentsWith` (`k ≥ kHarmonic + 4 ≥ 8`)
and a single coherent chart family with `HasJointChartSmoothness` and
`Sec05RestHasUniqueCylindricalTangent` (`CylindricalTangentsUniqueAt` tied to `kind`), without
requiring uniqueness among coherent chart families or routing through the OUT row `thm:fast-meagre`.
Obtains the material graph, `ScalarCoeffBound`, and `ForcedAxisBound` FIRST via
`LemFreeMaterialGraphStatement`, chooses ONE integer `Cstar` dominating all bounds and ONE onset
`J` afterward, enlarges all bounds (including `ScalarCoeffBound` for (M1) and
`HasJointChartSmoothness` to `(J, cstar)`) onto the finished `MarkedWitness`, obtains the response
functionals via `EarlySeedBridge`, and on reflected axes lifts `F_J` unconditionally to
`OrientationDoubleCover M` and applies `LemReflectedPlaneClassStatement`. -/
theorem exists_markingCode_witness_of_coherentChart_with
    {M : Type u} [TopologicalSpace M] [ChartedSpace MainE3 M]
    [IsManifold MainI3 (∞ : ℕ∞ω) M] [CompactSpace M] [T2Space M] [ConnectedSpace M]
    (hFreeGraph : LemFreeMaterialGraphStatement.{u})
    (hReflPlane : LemReflectedPlaneClassStatement.{u})
    (hEarlyBridge : EarlySeedBridge M)
    (A : AmbientAtlas M) (gRef : SmoothRiemannianMetric MainI3 M)
    (V : Set (SymmTensor02Field MainI3 M)) (hV_dense : Dense V) (hV_cnt : V.Countable)
    (ECyl betaCyl EUnder : ℝ) (hbeta : 0 < betaCyl)
    (kHarmonic : ℕ) (hkH : 4 ≤ kHarmonic)
    (kOrder : ℝ → ℝ → ℕ)
    (hkOrder : ∀ K_signed K_ref : ℝ, 1 < K_signed → 1 < K_ref →
      kHarmonic + 4 ≤ kOrder K_signed K_ref)
    (g : Met MainI3 M)
    (T : ℝ) (hT : 0 < T) (hTeq : maximalTime g.toMetric = ENNReal.ofReal T)
    (S : SolutionOn (I := MainI3) (M := M) (RealTimeInterval.closedOpen 0 1 one_pos))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel S K)
    (hclosed : IsClosedRicciFlowHeatKernel (S := S) (K := K))
    (hstart : S.base.metric 0 = scaleMetric T⁻¹ (inv_pos.mpr hT) g.toMetric)
    (hfast : HasFastEntropyDecay (S := S) (K := K) z)
    (kind : CylinderType) (F : ℝ → Cylinder → M)
    (hF : ∀ s, ContMDiff CylinderModel MainI3 (∞ : ℕ∞ω) (F s))
    (hinj : ∀ s p, Function.Injective (mfderiv CylinderModel MainI3 (F s) p))
    (Zvec : ℝ → (p : Cylinder) → TangentSpace CylinderModel p)
    (Zform : ℝ → CylinderTensor 1) (J_raw c_raw C_raw C0_raw : ℝ)
    (hcoh_raw :
      letI : IsManifold MainI3 1 M :=
        IsManifold.of_le (I := MainI3) (M := M) (n := (∞ : ℕ∞ω)) (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      HasCoherentChartFamilyData
        (defaultExponentsWith ECyl betaCyl EUnder hbeta kHarmonic hkH kOrder hkOrder)
        S K z F hF hinj Zvec Zform J_raw c_raw C_raw C0_raw kind) :
    let _ : IsManifold MainI3 1 M :=
      IsManifold.of_le (I := MainI3) (M := M) (n := (∞ : ℕ∞ω)) (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    let _ : MeasurableSpace M := borel M
    let _ : BorelSpace M := ⟨rfl⟩
    ∃ c : MarkingCode (M := M) A V,
      c.kind = kind ∧
      ∃ w : MarkedWitness (M := M)
        (defaultExponentsWith ECyl betaCyl EUnder hbeta kHarmonic hkH kOrder hkOrder)
        (codeToMarkingWith ECyl betaCyl EUnder hbeta kHarmonic hkH kOrder hkOrder
          A gRef V hV_dense hV_cnt c),
        w.metric = g := by
  let _ : IsManifold MainI3 1 M :=
    IsManifold.of_le (I := MainI3) (M := M) (n := (∞ : ℕ∞ω)) (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let X := defaultExponentsWith ECyl betaCyl EUnder hbeta kHarmonic hkH kOrder hkOrder
  obtain ⟨hFB_raw, hJoint_raw, hIC_raw, hIS_raw, hICv_raw, hdeck, hQemb_raw, hSec05_tan⟩ := hcoh_raw
  let J_pre : ℝ := max J_raw 1
  have hJ_pre_ge1 : 1 ≤ J_pre := le_max_right _ _
  have hJ_pre_pos : 0 < J_pre := lt_of_lt_of_le one_pos hJ_pre_ge1
  have hFB_pre : FastChartBounds X (fun t => S.base.metric t) F hF hinj Zvec Zform
      J_pre c_raw C_raw :=
    fastChartBounds_mono X _ F hF hinj Zvec Zform (le_max_left _ _) le_rfl hJ_pre_pos hFB_raw
  have hc_raw : 0 < c_raw := by
    have hpos : 0 < c_raw * J_pre ^ X.m := hFB_pre.1 J_pre le_rfl
    have hm_pos : 0 < J_pre ^ X.m := pow_pos hJ_pre_pos _
    exact (mul_pos_iff_of_pos_right hm_pos).mp hpos
  obtain ⟨cstar, hcstar_pos_r, hcstar_le⟩ := exists_rat_btwn hc_raw
  have hcstar_pos : 0 < cstar := Rat.cast_pos.mp hcstar_pos_r
  let C_pre : ℝ := max C_raw 0
  let C0_pre : ℝ := max C0_raw 0
  have hC_pre_nn : 0 ≤ C_pre := le_max_right _ _
  have hC0_pre_nn : 0 ≤ C0_pre := le_max_right _ _
  have hFB_rat0 : FastChartBounds X (fun t => S.base.metric t) F hF hinj Zvec Zform
      J_pre (cstar : ℝ) C_raw :=
    shrinkChartTubeRadius_proved X (fun t => S.base.metric t) F hF hinj Zvec Zform
      hcstar_pos_r hcstar_le.le hFB_pre
  have hFB_rat : FastChartBounds X (fun t => S.base.metric t) F hF hinj Zvec Zform
      J_pre (cstar : ℝ) C_pre :=
    fastChartBounds_mono X _ F hF hinj Zvec Zform le_rfl (le_max_left _ _) hJ_pre_pos hFB_rat0
  have hJoint_pre : HasJointChartSmoothness (I := MainI3) X F J_pre (cstar : ℝ) :=
    hasJointChartSmoothness_mono (le_max_left J_raw 1) hJ_pre_pos.le hcstar_le.le hJoint_raw
  have hICB_pre : IntrinsicChartBounds X F S K z J_pre C0_pre C_pre :=
    intrinsicChartBounds_mono X F S K z (le_max_left J_raw 1) (le_max_left _ _) (le_max_left _ _)
      ⟨hIC_raw, hIS_raw, hICv_raw⟩
  have hQemb_pre : IsQuotientTubeEmbedding X F J_pre (cstar : ℝ) kind :=
    isQuotientTubeEmbedding_mono (le_max_left J_raw 1) (by positivity) hcstar_le.le hQemb_raw
  have hcoh_pre : HasCoherentChartFamilyData X S K z F hF hinj Zvec Zform
      J_pre (cstar : ℝ) C_pre C0_pre kind :=
    ⟨hFB_rat, hJoint_pre, hICB_pre.1, hICB_pre.2.1, hICB_pre.2.2, hdeck, hQemb_pre, hSec05_tan⟩
  -- Step 1 (`paper:15275--15277`): obtain the material graph, scalar-coefficient, and forced-axis
  -- bounds FIRST with their own constants and onsets, before choosing `Cstar` and `J`.
  obtain ⟨J_graph, J_coeff, J_forced, C_graph, C_coeff, C_forced, φ,
      hJg_ge, hJc_ge, hJf_ge, hCg_nn, hCc_nn, hCf_nn,
      hMatGraph_raw, hC2_raw, hCoeff_raw, hForced_raw, hProjP, _hReflOdd⟩ :=
    freeMaterialGraphChartBridge_of_lemFreeMaterialGraph hFreeGraph M X S K z F hF hinj
      Zvec Zform J_pre (cstar : ℝ) C_pre C0_pre kind hJ_pre_pos hcstar_pos_r hC_pre_nn
      hC0_pre_nn hcoh_pre
  -- Step 2 (`paper:15277--15278`): choose ONE integer `Cstar` dominating all tail bounds.
  let Cmax : ℝ := max (max C_pre C0_pre) (max C_graph (max C_coeff C_forced))
  let Cstar : ℕ := max (Nat.ceil Cmax) 1
  have hCstar_pos : 0 < Cstar := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hCmax_le : Cmax ≤ (Cstar : ℝ) :=
    (Nat.le_ceil Cmax).trans (by exact_mod_cast le_max_left (Nat.ceil Cmax) 1)
  have hC_pre_le : C_pre ≤ (Cstar : ℝ) :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hCmax_le
  have hC0_pre_le : C0_pre ≤ (Cstar : ℝ) :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hCmax_le
  have hC_graph_le : C_graph ≤ (Cstar : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hCmax_le
  have hC_coeff_le : C_coeff ≤ (Cstar : ℝ) :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hCmax_le
  have hC_forced_le : C_forced ≤ (Cstar : ℝ) :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hCmax_le
  -- Step 3 (`paper:15278--15280`): choose `J` beyond all onsets so the smallness bounds hold.
  let J_all : ℝ := max (max J_pre J_graph) (max J_coeff J_forced)
  obtain ⟨J, hJ_ge_all, hJ1, hrad, hint, hsm⟩ :=
    exists_nat_large_for_marking_main Cstar cstar hcstar_pos J_all
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast lt_of_lt_of_le one_pos hJ1
  have hJ_ge_pre : J_pre ≤ (J : ℝ) :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hJ_ge_all
  have hJ_ge_graph : J_graph ≤ (J : ℝ) :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hJ_ge_all
  have hJ_ge_coeff : J_coeff ≤ (J : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hJ_ge_all
  have hJ_ge_forced : J_forced ≤ (J : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hJ_ge_all
  obtain ⟨Tminus, Tplus, hTm_pos, hTm_lt, hTm_le, hTp_ge⟩ := exists_rat_bracket T hT
  have hFB_J : FastChartBounds X (fun t => S.base.metric t) F hF hinj Zvec Zform
      (J : ℝ) (cstar : ℝ) (Cstar : ℝ) :=
    fastChartBounds_mono X _ F hF hinj Zvec Zform hJ_ge_pre hC_pre_le hJ_pos hFB_rat
  have hJoint_J : HasJointChartSmoothness (I := MainI3) X F (J : ℝ) (cstar : ℝ) :=
    hasJointChartSmoothness_mono hJ_ge_pre hJ_pos.le le_rfl hJoint_pre
  have hICB_J : IntrinsicChartBounds X F S K z (J : ℝ) (Cstar : ℝ) (Cstar : ℝ) :=
    intrinsicChartBounds_mono X F S K z hJ_ge_pre hC0_pre_le hC_pre_le hICB_pre
  have hQemb_J : IsQuotientTubeEmbedding X F (J : ℝ) (cstar : ℝ) kind :=
    isQuotientTubeEmbedding_mono ((le_max_left J_raw 1).trans hJ_ge_pre)
      (by positivity) hcstar_le.le hQemb_raw
  have hcoh_J : HasCoherentChartFamilyData X S K z F hF hinj Zvec Zform
      (J : ℝ) (cstar : ℝ) (Cstar : ℝ) (Cstar : ℝ) kind :=
    ⟨hFB_J, hJoint_J, hICB_J.1, hICB_J.2.1, hICB_J.2.2, hdeck, hQemb_J, hSec05_tan⟩
  have hGraph1_raw := hMatGraph_raw (J : ℝ) hJ_ge_graph
  have hGraph1 : IsMaterialGraph X F (J : ℝ) (cstar : ℝ) φ (Cstar : ℝ) :=
    ⟨hGraph1_raw.1, fun s hs p hp q hq hFq =>
      (hGraph1_raw.2 s hs p hp q hq hFq).trans
        (mul_le_mul_of_nonneg_right hC_graph_le
          (Real.rpow_nonneg (lt_of_lt_of_le hJ_pos hs).le _))⟩
  have hGraphC2 : GraphC2Bound X (J : ℝ) φ (Cstar : ℝ) :=
    graphC2Bound_mono hJ_ge_graph hJ_pos hC_graph_le hC2_raw
  have hCoeff : ScalarCoeffBound X (J : ℝ) (cstar : ℝ) Zvec φ (Cstar : ℝ) :=
    scalarCoeffBound_mono hJ_ge_coeff hJ_pos le_rfl hC_coeff_le hCoeff_raw
  have hForced : ForcedAxisBound X (J : ℝ) (cstar : ℝ)
      (fun s p => dilationVec p + Zvec s p) φ (Cstar : ℝ) :=
    forcedAxisBound_mono hJ_ge_forced hC_forced_le hForced_raw
  obtain ⟨v, hv_mem, funcs, Creg_e, n, hv_ne, hCreg_e_pos, hn_pos,
      hfunc_time, hfunc_shape, hfunc_resp, hresp, hreg_t, hreg_s⟩ :=
    hEarlyBridge X T hT g S K z kind F hF hinj Zvec Zform
      (J : ℝ) (cstar : ℝ) (Cstar : ℝ) (Cstar : ℝ) hcoh_J hstart gRef V hV_dense
  let q₀S : CylinderSphere := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hGraphC0 : ∀ q : CylinderSphere,
      abs (tensor0Fun (φ (J : ℝ)) q) ≤ (Cstar : ℝ) * (J : ℝ) ^ (-X.P) :=
    graphC2_c0_bound_proved X (J : ℝ) φ (Cstar : ℝ) hGraphC2 le_rfl
  have hsm_q₀S : |tensor0Fun (φ (J : ℝ)) q₀S| < 1 / 8 := by
    have hsm' : (Cstar : ℝ) * (J : ℝ) ^ (-X.P) < 1 / 8 := by
      simpa [X, defaultExponentsWith] using hsm
    exact lt_of_le_of_lt (hGraphC0 q₀S) hsm'
  let signedRes : Option (Σ sc : SignedAxisCode A, { Creg_lip : ℕ //
      0 < Creg_lip ∧
      let s := sc.toSignedAxisData
      s.ambientBox ⊆ F (J : ℝ) '' axialTube (cstar : ℝ) X.m (J : ℝ) ∧
      GraphLipschitzOnBox (F (J : ℝ)) (tensor0Fun (φ (J : ℝ)))
        (axialTube (cstar : ℝ) X.m (J : ℝ)) s (Creg_lip : ℝ) ∧
      (∃ y ∈ Set.Icc (s.arcLo : ℝ) (s.arcHi : ℝ),
        IsMaterialPoint X F (J : ℝ) (cstar : ℝ) (s.ambientArc y) ∧
        ∃ q ∈ axialTube (cstar : ℝ) X.m (J : ℝ),
          F (J : ℝ) q = s.ambientArc y ∧ axial q = tensor0Fun (φ (J : ℝ)) q.1) ∧
      (∀ b : Set (OrientationDoubleCover M), s.liftedBox = some b →
        ∃ Fhat : Cylinder → OrientationDoubleCover M,
          Continuous Fhat ∧
          (∀ q, orientationDoubleCoverProj M (Fhat q) = F (J : ℝ) q) ∧
          b ⊆ Fhat '' axialTube (cstar : ℝ) X.m (J : ℝ)) }) :=
    if hk : kind.isReflected then none
    else
      let h_ex := exists_signedAxisCode_and_lipschitz A hk hJ1 hcstar_pos hF hinj hQemb_J
        hrad (φ (J : ℝ)) (fun q => (hGraph1.1 (J : ℝ) le_rfl q).2)
        (fun hp qS => hProjP hp (J : ℝ) hJ_ge_graph qS) hsm_q₀S
      let sc := Classical.choose h_ex
      let Creg_lip := Classical.choose (Classical.choose_spec h_ex)
      some ⟨sc, Creg_lip, Classical.choose_spec (Classical.choose_spec h_ex)⟩
  let Creg_lip : ℕ := match signedRes with
    | none => 1
    | some p => p.2.1
  let Creg : ℕ := max Creg_e Creg_lip
  have hCreg_pos : 0 < Creg := lt_of_lt_of_le hCreg_e_pos (le_max_left _ _)
  -- Step 4 (`paper:14733--14768`, table (e)): on a reflected axis, lift `F_J` unconditionally
  -- to `OrientationDoubleCover M` and obtain its nonzero mod-2 class via `hReflPlane`.
  let reflLift : Option { Fhat : Cylinder → OrientationDoubleCover M //
      ContMDiff CylinderModel MainI3 ∞ Fhat ∧
      (∀ p : Cylinder, orientationDoubleCoverProj M (Fhat p) = F (J : ℝ) p) ∧
      (∀ p : Cylinder, Fhat (CylinderType.reflected.deck p) = Fhat p) ∧
      ∃ cP : ModTwoHomology ↥(Fhat '' centralSection) 2,
        cP ≠ 0 ∧ ModTwoHomologyMap (Fhat '' centralSection) 2 cP ≠ 0 } :=
    if hk : kind.isReflected then
      have hkeq : kind = CylinderType.reflected := by
        cases kind <;> simp_all [CylinderType.isReflected]
      have hrad0 : (0 : ℝ) < (cstar : ℝ) * (J : ℝ) ^ X.m := lt_trans (by norm_num) hrad
      have hfib : ∀ p ∈ centralSection, ∀ q ∈ centralSection,
          F (J : ℝ) p = F (J : ℝ) q → p = q ∨ p = CylinderType.reflected.deck q := by
        intro p hp q hq hEq
        have hp_t : p ∈ axialTube (cstar : ℝ) X.m (J : ℝ) := by
          change |axial p| < _; rw [show axial p = 0 from hp, abs_zero]; exact hrad0
        have hq_t : q ∈ axialTube (cstar : ℝ) X.m (J : ℝ) := by
          change |axial q| < _; rw [show axial q = 0 from hq, abs_zero]; exact hrad0
        exact ((hkeq ▸ hQemb_J (J : ℝ) le_rfl).2.1 p hp_t q hq_t).mp hEq
      have hLiftEx := reflectedChart_lifted_embeddedProjectivePlane M (F (J : ℝ)) (hF (J : ℝ))
        (hinj (J : ℝ)) (fun p => hkeq ▸ hdeck (J : ℝ) p) hfib
      let Fhat := Classical.choose hLiftEx
      have hFhat_spec := Classical.choose_spec hLiftEx
      have hclosed := (hReflPlane (OrientationDoubleCover M)
        (orientationDoubleCover_manifoldOrientation M)).2 inferInstance inferInstance
      some ⟨Fhat, hFhat_spec.1, hFhat_spec.2.1, hFhat_spec.2.2.1,
        hclosed.1 (Fhat '' centralSection) hFhat_spec.2.2.2⟩
    else none
  let signedFinal : Option (SignedAxisCode A) := signedRes.map Sigma.fst
  let reflFinal : Option (ModTwoClass (OrientationDoubleCover M) 2) :=
    reflLift.map (fun s =>
      ModTwoHomologyMap (s.1 '' centralSection) 2 (Classical.choose s.2.2.2.2))
  let code : MarkingCode A V :=
    { kind := kind
      J := J
      Cstar := Cstar
      Creg := Creg
      n := n
      cstar := cstar
      Tminus := Tminus
      Tplus := Tplus
      tensor := ⟨v, hv_mem⟩
      signed := signedFinal
      refl := reflFinal
      Cstar_pos := hCstar_pos
      Creg_pos := hCreg_pos
      n_pos := hn_pos
      tensor_ne := hv_ne
      kind_consistent := ⟨fun hk => by simp [signedFinal, signedRes, reflFinal, reflLift, hk],
        fun hk => by simp [signedFinal, signedRes, hk]⟩
      bounds_pos := ⟨hcstar_pos, hTm_pos, hTm_lt⟩
      cond_radius := hrad
      cond_integral := hint
      cond_small := hsm }
  let L := codeToMarkingWith ECyl betaCyl EUnder hbeta kHarmonic hkH kOrder hkOrder
    A gRef V hV_dense hV_cnt code
  have hCreg_e_le : (Creg_e : ℝ) ≤ (Creg : ℝ) := by
    exact_mod_cast le_max_left Creg_e Creg_lip
  have hCreg_lip_le : (Creg_lip : ℝ) ≤ (Creg : ℝ) := by
    exact_mod_cast le_max_right Creg_e Creg_lip
  let markY : Option ℝ := signedRes.map fun p => Classical.choose p.2.2.2.2.2.1
  let markP : Option M := match signedRes with
    | none => none
    | some p => some (p.1.toSignedAxisData.ambientArc (Classical.choose p.2.2.2.2.2.1))
  refine ⟨code, rfl, {
      metric := g
      T := T
      T_pos := hT
      T_eq := hTeq
      T_mem := ⟨hTm_le, hTp_ge⟩
      flow := S
      kernel := K
      isClosed := hclosed
      start := hstart
      terminal := z
      entropyFast := hfast
      tangent := hSec05_tan
      chart := F
      chart_smooth := hF
      chart_joint_smooth := hJoint_J
      chart_immersion := hinj
      velocity := fun s p => dilationVec p + Zvec s p
      velocityError := Zvec
      velocityForm := Zform
      velocity_eq := fun _ _ => rfl
      chart_deck := hdeck
      chart_quotient_emb := hQemb_J
      charts := hFB_J
      graph := φ
      graph_material := hGraph1
      graph_bound := hGraphC2
      scalar_coeff_bound := fun _ => hCoeff
      forced_axis := hForced
      intrinsic := hICB_J
      functionals := funcs
      func_time := hfunc_time
      func_shape := hfunc_shape
      func_is_chart_response := hfunc_resp
      response := hresp
      mark_point := markP
      mark_arc := markY
      signed_mark := fun s hs => by
        dsimp [L, codeToMarkingWith, code, signedFinal] at hs ⊢
        have hknot : ¬ kind.isReflected := by
          intro hkr
          simp only [signedRes, hkr, ↓reduceDIte, Option.map_none] at hs
          cases hs
        rcases hSR : signedRes with _ | ⟨sc_w, C_w, hCw_pos, hbox_w, hlip_w, hmat_w, hlift_w⟩
        · simp [signedRes, hknot] at hSR
        · rw [hSR] at hs
          simp only [Option.map_some, Option.some.injEq] at hs
          rw [← hs]
          refine ⟨hbox_w, ?_, hlift_w⟩
          let y_w := Classical.choose hmat_w
          have hy_w := Classical.choose_spec hmat_w
          refine ⟨sc_w.toSignedAxisData.ambientArc y_w, y_w, ?_, ?_, rfl,
            hy_w.1.1, hy_w.1.2, hy_w.2⟩
          · dsimp [markP]; rw [hSR]
          · dsimp [markY]; rw [hSR]; rfl
      reflected_mark := fun r hr => by
        have hk : kind.isReflected := by
          by_contra hnot
          change (if kind.isReflected then Option.map (⟨·⟩) reflFinal else none) =
            some r at hr
          simp only [hnot, ↓reduceIte] at hr
          cases hr
        rcases hRL : reflLift with _ | ⟨Fhat, hFhat_sm, hFhat_proj, hFhat_deck, hExC⟩
        · simp [reflLift, hk] at hRL
        · have hr_eq : r.planeClass =
              ModTwoHomologyMap (Fhat '' centralSection) 2 (Classical.choose hExC) := by
            change (if kind.isReflected then Option.map (⟨·⟩) reflFinal else none) =
              some r at hr
            simp only [hk, ↓reduceIte] at hr
            dsimp [reflFinal] at hr
            rw [hRL] at hr
            simp only [Option.map_some, Option.some.injEq] at hr
            exact congrArg ReflectedAxisData.planeClass hr.symm
          have hcP_spec := Classical.choose_spec hExC
          refine ⟨⟨F (J : ℝ) '' centralSection, rfl, Fhat, hFhat_sm.continuous,
            hFhat_proj, fun p _ => hFhat_deck p, Fhat '' centralSection, rfl,
            ModTwoHomologyMap (Fhat '' centralSection) 2 (Classical.choose hExC),
            ⟨Classical.choose hExC, hcP_spec.1, rfl⟩, hcP_spec.2⟩, hr_eq.symm⟩
      regular := ⟨functionalBoundedBy_mono gRef funcs.time hCreg_e_le hreg_t,
        functionalBoundedBy_mono gRef funcs.shape hCreg_e_le hreg_s⟩
      graph_lipschitz := fun s hs => by
        dsimp [L, codeToMarkingWith, code, signedFinal] at hs ⊢
        have hknot : ¬ kind.isReflected := by
          intro hkr
          simp only [signedRes, hkr, ↓reduceDIte, Option.map_none] at hs
          cases hs
        rcases hSR : signedRes with _ | ⟨sc_w, C_w, hCw_pos, hbox_w, hlip_w, hmat_w, hlift_w⟩
        · simp [signedRes, hknot] at hSR
        · rw [hSR] at hs
          simp only [Option.map_some, Option.some.injEq] at hs
          have hC_eq : Creg_lip = C_w := by dsimp [Creg_lip]; rw [hSR]
          rw [← hs]
          exact graphLipschitzOnBox_mono (F (J : ℝ)) (tensor0Fun (φ (J : ℝ)))
            (axialTube (cstar : ℝ) X.m (J : ℝ)) sc_w.toSignedAxisData
            (hC_eq ▸ hCreg_lip_le) hlip_w }, rfl⟩

/-- Specialization of `exists_markingCode_witness_of_coherentChart_with` to `defaultExponents`
(`kHarmonic = 4`, `k = 8`). -/
theorem exists_markingCode_witness_of_coherentChart
    {M : Type u} [TopologicalSpace M] [ChartedSpace MainE3 M]
    [IsManifold MainI3 (∞ : ℕ∞ω) M] [CompactSpace M] [T2Space M] [ConnectedSpace M]
    (hFreeGraph : LemFreeMaterialGraphStatement.{u})
    (hReflPlane : LemReflectedPlaneClassStatement.{u})
    (hEarlyBridge : EarlySeedBridge M)
    (A : AmbientAtlas M) (gRef : SmoothRiemannianMetric MainI3 M)
    (V : Set (SymmTensor02Field MainI3 M)) (hV_dense : Dense V) (hV_cnt : V.Countable)
    (ECyl betaCyl EUnder : ℝ) (hbeta : 0 < betaCyl)
    (g : Met MainI3 M)
    (T : ℝ) (hT : 0 < T) (hTeq : maximalTime g.toMetric = ENNReal.ofReal T)
    (S : SolutionOn (I := MainI3) (M := M) (RealTimeInterval.closedOpen 0 1 one_pos))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel S K)
    (hclosed : IsClosedRicciFlowHeatKernel (S := S) (K := K))
    (hstart : S.base.metric 0 = scaleMetric T⁻¹ (inv_pos.mpr hT) g.toMetric)
    (hfast : HasFastEntropyDecay (S := S) (K := K) z)
    (kind : CylinderType) (F : ℝ → Cylinder → M)
    (hF : ∀ s, ContMDiff CylinderModel MainI3 (∞ : ℕ∞ω) (F s))
    (hinj : ∀ s p, Function.Injective (mfderiv CylinderModel MainI3 (F s) p))
    (Zvec : ℝ → (p : Cylinder) → TangentSpace CylinderModel p)
    (Zform : ℝ → CylinderTensor 1) (J_raw c_raw C_raw C0_raw : ℝ)
    (hcoh_raw :
      letI : IsManifold MainI3 1 M :=
        IsManifold.of_le (I := MainI3) (M := M) (n := (∞ : ℕ∞ω)) (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      HasCoherentChartFamilyData (defaultExponents ECyl betaCyl EUnder hbeta)
        S K z F hF hinj Zvec Zform J_raw c_raw C_raw C0_raw kind) :
    let _ : IsManifold MainI3 1 M :=
      IsManifold.of_le (I := MainI3) (M := M) (n := (∞ : ℕ∞ω)) (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    let _ : MeasurableSpace M := borel M
    let _ : BorelSpace M := ⟨rfl⟩
    ∃ c : MarkingCode (M := M) A V,
      c.kind = kind ∧
      ∃ w : MarkedWitness (M := M) (defaultExponents ECyl betaCyl EUnder hbeta)
        (codeToMarking ECyl betaCyl EUnder hbeta A gRef V hV_dense hV_cnt c),
        w.metric = g :=
  exists_markingCode_witness_of_coherentChart_with hFreeGraph hReflPlane hEarlyBridge
    A gRef V hV_dense hV_cnt ECyl betaCyl EUnder hbeta 4 le_rfl (fun _ _ => 8)
    (fun _ _ _ _ => le_rfl) g T hT hTeq S K z hclosed hstart hfast kind F hF hinj
    Zvec Zform J_raw c_raw C_raw C0_raw hcoh_raw

/-- **`s38` finished-witness consumer check:** from a coherent chart family at any
horizon-chosen derivative precision `defaultExponentsWith`, the finished `MarkedWitness` directly
certifies:
1. joint spacetime smoothness `ChartFamilySmoothOn w.chart U` on an open neighborhood `U` of
   `{(s, q) | L.J ≤ s ∧ q ∈ axialTube L.cstar X.m s}` (`paper/generic-type-i.tex:15237`),
2. parabolic tangent-flow uniqueness `CylindricalTangentsUniqueAt w.terminal Q` tied to the
   marked model `L.kind.toCylinderKind` (`paper/generic-type-i.tex:14566--14568`), and
3. strict derivative order dominance `X.kHarmonic + 3 < X.k` and `X.kHarmonic + 2 < X.k - 1`
   in `w.charts` (`paper/generic-type-i.tex:15624, 16025`). -/
theorem markedWitness_jointSmooth_uniqueTangent_orders_from_bridge
    {M : Type u} [TopologicalSpace M] [ChartedSpace MainE3 M]
    [IsManifold MainI3 (∞ : ℕ∞ω) M] [CompactSpace M] [T2Space M] [ConnectedSpace M]
    (hFreeGraph : LemFreeMaterialGraphStatement.{u})
    (hReflPlane : LemReflectedPlaneClassStatement.{u})
    (hEarlyBridge : EarlySeedBridge M)
    (A : AmbientAtlas M) (gRef : SmoothRiemannianMetric MainI3 M)
    (V : Set (SymmTensor02Field MainI3 M)) (hV_dense : Dense V) (hV_cnt : V.Countable)
    (ECyl betaCyl EUnder : ℝ) (hbeta : 0 < betaCyl)
    (kHarmonic : ℕ) (hkH : 4 ≤ kHarmonic)
    (kOrder : ℝ → ℝ → ℕ)
    (hkOrder : ∀ K_signed K_ref : ℝ, 1 < K_signed → 1 < K_ref →
      kHarmonic + 4 ≤ kOrder K_signed K_ref)
    (g : Met MainI3 M)
    (T : ℝ) (hT : 0 < T) (hTeq : maximalTime g.toMetric = ENNReal.ofReal T)
    (S : SolutionOn (I := MainI3) (M := M) (RealTimeInterval.closedOpen 0 1 one_pos))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel S K)
    (hclosed : IsClosedRicciFlowHeatKernel (S := S) (K := K))
    (hstart : S.base.metric 0 = scaleMetric T⁻¹ (inv_pos.mpr hT) g.toMetric)
    (hfast : HasFastEntropyDecay (S := S) (K := K) z)
    (kind : CylinderType) (F : ℝ → Cylinder → M)
    (hF : ∀ s, ContMDiff CylinderModel MainI3 (∞ : ℕ∞ω) (F s))
    (hinj : ∀ s p, Function.Injective (mfderiv CylinderModel MainI3 (F s) p))
    (Zvec : ℝ → (p : Cylinder) → TangentSpace CylinderModel p)
    (Zform : ℝ → CylinderTensor 1) (J_raw c_raw C_raw C0_raw : ℝ)
    (hcoh_raw :
      letI : IsManifold MainI3 1 M :=
        IsManifold.of_le (I := MainI3) (M := M) (n := (∞ : ℕ∞ω)) (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      HasCoherentChartFamilyData
        (defaultExponentsWith ECyl betaCyl EUnder hbeta kHarmonic hkH kOrder hkOrder)
        S K z F hF hinj Zvec Zform J_raw c_raw C_raw C0_raw kind) :
    let _ : IsManifold MainI3 1 M :=
      IsManifold.of_le (I := MainI3) (M := M) (n := (∞ : ℕ∞ω)) (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    let _ : MeasurableSpace M := borel M
    let _ : BorelSpace M := ⟨rfl⟩
    let X := defaultExponentsWith ECyl betaCyl EUnder hbeta kHarmonic hkH kOrder hkOrder
    ∃ c : MarkingCode (M := M) A V,
      let L := codeToMarkingWith ECyl betaCyl EUnder hbeta kHarmonic hkH kOrder hkOrder
        A gRef V hV_dense hV_cnt c
      ∃ w : MarkedWitness (M := M) X L,
        w.metric = g ∧
        (∃ U : Set (ℝ × Cylinder), IsOpen U ∧
          Set.ofPred (fun p : ℝ × Cylinder =>
            (L.J : ℝ) ≤ p.1 ∧ p.2 ∈ axialTube (L.cstar : ℝ) X.m p.1) ⊆ U ∧
          ChartFamilySmoothOn (I := MainI3) w.chart U) ∧
        (∃ Q : MetricFlowPair.{u},
          IsStandardWeightedCylinderPair L.kind.toCylinderKind Q ∧
          HasCylindricalTangentFlow (S := w.flow) (K := w.kernel) (T := 1) (hT := one_pos)
            w.terminal Q ∧
          CylindricalTangentsUniqueAt (S := w.flow) (K := w.kernel) (T := 1) (hT := one_pos)
            w.terminal Q) ∧
        X.kHarmonic + 3 < X.k ∧ X.kHarmonic + 2 < X.k - 1 := by
  let _ : IsManifold MainI3 1 M :=
    IsManifold.of_le (I := MainI3) (M := M) (n := (∞ : ℕ∞ω)) (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let X := defaultExponentsWith ECyl betaCyl EUnder hbeta kHarmonic hkH kOrder hkOrder
  obtain ⟨c, _, w, hw⟩ := exists_markingCode_witness_of_coherentChart_with hFreeGraph hReflPlane
    hEarlyBridge A gRef V hV_dense hV_cnt ECyl betaCyl EUnder hbeta kHarmonic hkH kOrder hkOrder
    g T hT hTeq S K z hclosed hstart hfast kind F hF hinj Zvec Zform J_raw c_raw C_raw C0_raw
    hcoh_raw
  exact ⟨c, w, hw, w.chart_joint_smooth, w.tangent, X.harmonic_metric_order_lt_k,
    X.harmonic_velocity_order_lt_k_sub_one⟩

/-- **`s37` finished-witness regression:** for any signed-axis coherent chart family,
`exists_markingCode_witness_of_coherentChart` constructs a finished `MarkedWitness` whose
`w.scalar_coeff_bound` certifies the actual pointwise (M1) scalar-equation coefficient
inequality at `(L.J, L.cstar, L.Cstar)` (`paper/generic-type-i.tex:14710--14715, 15242`). -/
theorem markedWitness_signed_scalarCoeff_at_Cstar_from_bridge
    {M : Type u} [TopologicalSpace M] [ChartedSpace MainE3 M]
    [IsManifold MainI3 (∞ : ℕ∞ω) M] [CompactSpace M] [T2Space M] [ConnectedSpace M]
    (hFreeGraph : LemFreeMaterialGraphStatement.{u})
    (hReflPlane : LemReflectedPlaneClassStatement.{u})
    (hEarlyBridge : EarlySeedBridge M)
    (A : AmbientAtlas M) (gRef : SmoothRiemannianMetric MainI3 M)
    (V : Set (SymmTensor02Field MainI3 M)) (hV_dense : Dense V) (hV_cnt : V.Countable)
    (ECyl betaCyl EUnder : ℝ) (hbeta : 0 < betaCyl)
    (g : Met MainI3 M)
    (T : ℝ) (hT : 0 < T) (hTeq : maximalTime g.toMetric = ENNReal.ofReal T)
    (S : SolutionOn (I := MainI3) (M := M) (RealTimeInterval.closedOpen 0 1 one_pos))
    (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel S K)
    (hclosed : IsClosedRicciFlowHeatKernel (S := S) (K := K))
    (hstart : S.base.metric 0 = scaleMetric T⁻¹ (inv_pos.mpr hT) g.toMetric)
    (hfast : HasFastEntropyDecay (S := S) (K := K) z)
    (kind : CylinderType) (hsigned : ¬ kind.isReflected) (F : ℝ → Cylinder → M)
    (hF : ∀ s, ContMDiff CylinderModel MainI3 (∞ : ℕ∞ω) (F s))
    (hinj : ∀ s p, Function.Injective (mfderiv CylinderModel MainI3 (F s) p))
    (Zvec : ℝ → (p : Cylinder) → TangentSpace CylinderModel p)
    (Zform : ℝ → CylinderTensor 1) (J_raw c_raw C_raw C0_raw : ℝ)
    (hcoh_raw :
      letI : IsManifold MainI3 1 M :=
        IsManifold.of_le (I := MainI3) (M := M) (n := (∞ : ℕ∞ω)) (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      HasCoherentChartFamilyData (defaultExponents ECyl betaCyl EUnder hbeta)
        S K z F hF hinj Zvec Zform J_raw c_raw C_raw C0_raw kind) :
    let _ : IsManifold MainI3 1 M :=
      IsManifold.of_le (I := MainI3) (M := M) (n := (∞ : ℕ∞ω)) (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    let _ : MeasurableSpace M := borel M
    let _ : BorelSpace M := ⟨rfl⟩
    let X := defaultExponents ECyl betaCyl EUnder hbeta
    ∃ c : MarkingCode (M := M) A V,
      let L := codeToMarking ECyl betaCyl EUnder hbeta A gRef V hV_dense hV_cnt c
      ∃ w : MarkedWitness (M := M) X L,
        w.metric = g ∧
        ∀ s : ℝ, (L.J : ℝ) ≤ s → ∀ q ∈ axialTube (L.cstar : ℝ) X.m s,
          |tangentAxial (w.velocityError s q) -
              tangentAxial (w.velocityError s (q.1, tensor0Fun (w.graph s) q.1))| +
            |show ℝ from mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (tensor0Fun (w.graph s)) q.1
              ((w.velocityError s q).1 -
                (w.velocityError s (q.1, tensor0Fun (w.graph s) q.1)).1)| ≤
            (L.Cstar : ℝ) * s ^ (-X.P) * |axial q - tensor0Fun (w.graph s) q.1| := by
  let _ : IsManifold MainI3 1 M :=
    IsManifold.of_le (I := MainI3) (M := M) (n := (∞ : ℕ∞ω)) (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  obtain ⟨c, hckind, w, hw⟩ := exists_markingCode_witness_of_coherentChart hFreeGraph hReflPlane
    hEarlyBridge A gRef V hV_dense hV_cnt ECyl betaCyl EUnder hbeta g T hT hTeq S K z
    hclosed hstart hfast kind F hF hinj Zvec Zform J_raw c_raw C_raw C0_raw hcoh_raw
  refine ⟨c, w, hw, ?_⟩
  have hLsigned :
      ¬ (codeToMarking ECyl betaCyl EUnder hbeta A gRef V hV_dense hV_cnt c).kind.isReflected := by
    change ¬ c.kind.isReflected
    rw [hckind]
    exact hsigned
  exact w.scalar_coeff_bound hLsigned

/-- **OUT-of-closure `thm:fast-meagre` assembly (`the project notes:162`)** from
`exists_markingCode_witness_of_coherentChart`.  Retained for the OUT row `thm:fast-meagre`
and `nonorientable_manifold_e2_gap_test`; `thmMain_of` does **not** route through this theorem. -/
theorem thmFastMeagre_of_s20
    (hExcl : PropFixedSourceExclusionStatement.{u})
    (hFreeGraph : LemFreeMaterialGraphStatement.{u})
    (hReflPlane : LemReflectedPlaneClassStatement.{u})
    (hEarlyBridge : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace MainE3 M]
      [IsManifold MainI3 (∞ : ℕ∞ω) M] [CompactSpace M] [T2Space M] [ConnectedSpace M],
      EarlySeedBridge M) :
    ThmFastMeagreStatement.{u} := by
  refine thmFastMeagre_of hExcl (fastEndpointMarkingCover_of_pointwise ?_ ?_)
  · intro M _ _ _ _ _
    exact ⟨exists_countable_dense_symmTensor02Field M,
      countable_modTwoClass_two (OrientationDoubleCover M)⟩
  · intro M _ _ _ _ _ _ A gRef V hV_dense hV_cnt _hMod ECyl betaCyl EUnder hbeta g hg
    let _ : IsManifold MainI3 1 M :=
      IsManifold.of_le (I := MainI3) (M := M) (n := (∞ : ℕ∞ω)) (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    let _ : MeasurableSpace M := borel M
    let _ : BorelSpace M := ⟨rfl⟩
    rcases hg with ⟨_hfin, T, hT, hTeq, S, K, z, hclosed, hstart, hfast,
      kind, ⟨F, hF, hinj, Zvec, Zform, J_raw, c_raw, C_raw, C0_raw, hcoh_raw⟩, _⟩
    obtain ⟨code, _, w, hw⟩ := exists_markingCode_witness_of_coherentChart hFreeGraph hReflPlane
      (hEarlyBridge M) A gRef V hV_dense hV_cnt ECyl betaCyl EUnder hbeta g T hT hTeq S K z
      hclosed hstart hfast kind F hF hinj Zvec Zform J_raw c_raw C_raw C0_raw hcoh_raw
    exact ⟨code, w, hw⟩

private noncomputable def flowToOneOfMaximal
    {M : Type u} [TopologicalSpace M] [ChartedSpace MainE3 M] [IsManifold MainI3 (∞ : ℕ∞ω) M]
    [IsManifold MainI3 1 M] [SigmaCompactSpace M] [T2Space M] [CompactSpace M]
    (b : SmoothRiemannianMetric MainI3 M)
    (hmax : maximalTime (I := MainI3) (M := M) b = ENNReal.ofReal 1) :
    FlowTo (I := MainI3) (M := M) b 1 := by
  have hfin : maximalTime (I := MainI3) (M := M) b < ⊤ := by rw [hmax]; exact ENNReal.ofReal_lt_top
  let P := (exists_flowTo_at_maximalTime_of_lt_top (I := MainI3) (M := M) b hfin).choose
  have hT1 : (maximalTime (I := MainI3) (M := M) b).toReal = 1 := by
    rw [hmax, ENNReal.toReal_ofReal zero_le_one]
  exact hT1 ▸ P

/-- Connects `s20` statements `(a₁)`–`(d)`, `GenericTypeI.Blackbox.heatKernel_exists_unique`,
`RapidToFastEntropyDecayBridge`, and `SurvivorToFastChartBridge` on a connected closed 3-manifold
`M` directly to ONE selected terminal kernel `z` and ONE coherent chart family
`HasCoherentChartFamilyData` at any horizon-chosen derivative precision `defaultExponentsWith`
(`paper/generic-type-i.tex:14566, 15237, 15624, 18191--18205`).  Derives joint spacetime
smoothness `HasJointChartSmoothness`, quotient-tube embedding `IsQuotientTubeEmbedding`, deck
invariance, and parabolic tangent-flow uniqueness `Sec05RestHasUniqueCylindricalTangent`
(`CylindricalTangentsUniqueAt` from qualitative entry tied to `kind`) **unconditionally**
directly from Section 10 and Section 5, requiring **no** uniqueness among coherent chart families
and **not** routing through the OUT row `thm:fast-meagre`. -/
theorem exists_coherentChart_of_typeII_connected_with
    {M : Type u} [TopologicalSpace M] [ChartedSpace MainE3 M] [IsManifold MainI3 (∞ : ℕ∞ω) M]
    [IsManifold MainI3 1 M] [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [BoundarylessManifold MainI3 M] [T3Space M]
    (hBrTerm : ∀ {T : ℝ} {hT : 0 < T}
      (S : SolutionOn (I := MainI3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
      (K : M → ℝ → M → ℝ → ℝ),
      LemBrTerminalMeasuresStatement (E := MainE3) (H := MainE3) (I := MainI3) (M := M)
        (T := T) (hT := hT) (S := S) (K := K))
    (hBrQual : PropBrQualitativeEntryStatement (M := M))
    (hNonrapid : CorNonrapidFixedTestStatement (M := M))
    (hSurv : ∀ {T : ℝ} {hT : 0 < T}
      (S : SolutionOn (I := MainI3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
      (K : M → ℝ → M → ℝ → ℝ),
      ThmSurvivorFastChartsStatement (M := M) (T := T) (hT := hT) S K)
    (hBalls : ∀ {T : ℝ} {hT : 0 < T}
      (S : SolutionOn (I := MainI3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
      (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel S K),
      CorFastCenterBallsStatement (M := M) (T := T) (hT := hT) S K z)
    (hFastEnt : RapidToFastEntropyDecayBridge M)
    (hSurvBridge : SurvivorToFastChartBridge M)
    (ECyl betaCyl EUnder : ℝ) (hbeta : 0 < betaCyl)
    (kHarmonic : ℕ) (hkH : 4 ≤ kHarmonic)
    (kOrder : ℝ → ℝ → ℕ)
    (hkOrder : ∀ K_signed K_ref : ℝ, 1 < K_signed → 1 < K_ref →
      kHarmonic + 4 ≤ kOrder K_signed K_ref)
    (g : Met MainI3 M) (hII : HasTypeIISingularity (I := MainI3) (M := M) g.toMetric) :
    let _ : MeasurableSpace M := borel M
    let _ : BorelSpace M := ⟨rfl⟩
    ∃ (T : ℝ) (hT : 0 < T)
      (S : SolutionOn (I := MainI3) (M := M) (RealTimeInterval.closedOpen 0 1 one_pos))
      (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel S K)
      (kind : CylinderType) (F : ℝ → Cylinder → M)
      (hF : ∀ s, ContMDiff CylinderModel MainI3 (∞ : ℕ∞ω) (F s))
      (hinj : ∀ s p, Function.Injective (mfderiv CylinderModel MainI3 (F s) p))
      (Zvec : ℝ → (p : Cylinder) → TangentSpace CylinderModel p)
      (Zform : ℝ → CylinderTensor 1) (J c C C₀ : ℝ),
      maximalTime g.toMetric = ENNReal.ofReal T ∧
      IsClosedRicciFlowHeatKernel (S := S) (K := K) ∧
      S.base.metric 0 = scaleMetric T⁻¹ (inv_pos.mpr hT) g.toMetric ∧
      HasFastEntropyDecay (S := S) (K := K) z ∧
      HasCoherentChartFamilyData
        (defaultExponentsWith ECyl betaCyl EUnder hbeta kHarmonic hkH kOrder hkOrder)
        S K z F hF hinj Zvec Zform J c C C₀ kind := by
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let X := defaultExponentsWith ECyl betaCyl EUnder hbeta kHarmonic hkH kOrder hkOrder
  let T : ℝ := (maximalTime (I := MainI3) (M := M) g.toMetric).toReal
  have hT : 0 < T := ENNReal.toReal_pos (maximalTime_pos g.toMetric).ne' hII.1.ne
  have hTeq : maximalTime (I := MainI3) (M := M) g.toMetric = ENNReal.ofReal T :=
    (ENNReal.ofReal_toReal hII.1.ne).symm
  let b : SmoothRiemannianMetric MainI3 M := scaleMetric T⁻¹ (inv_pos.mpr hT) g.toMetric
  obtain ⟨hb_max, hb_II⟩ := normalizedFlow_hasTypeIISingularity g.toMetric hII
  have hfin_b : maximalTime (I := MainI3) (M := M) b < ⊤ := by
    rw [hb_max]; exact ENNReal.ofReal_lt_top
  have hb_toReal : (maximalTime (I := MainI3) (M := M) b).toReal = 1 := by
    rw [hb_max, ENNReal.toReal_ofReal zero_le_one]
  let P_flow : FlowTo (I := MainI3) (M := M) b 1 := flowToOneOfMaximal b hb_max
  let S : SolutionOn (I := MainI3) (M := M) (RealTimeInterval.closedOpen 0 1 one_pos) := P_flow.S
  have hS_sol : IsSolutionOn (I := MainI3) S := P_flow.isSolution
  have hD : (RealTimeInterval.closedOpen 0 1 one_pos).IsGenuine :=
    RealTimeInterval.closedOpen_isGenuine one_pos
  obtain ⟨K, hK, hKsm, hKunit, hKsemi, _hKuniq⟩ :=
    GenericTypeI.Blackbox.heatKernel_exists_unique (E := MainE3) (H := MainE3) (I := MainI3)
      (M := M) (RealTimeInterval.closedOpen 0 1 one_pos) hD S hS_sol
  have hKpos : IsHeatKernelPositive (RealTimeInterval.closedOpen 0 1 one_pos) K :=
    heatKernel_positive (RealTimeInterval.closedOpen 0 1 one_pos) hD S hS_sol K hK hKsm
  have hclosed : IsClosedRicciFlowHeatKernel (S := S) (K := K) :=
    ⟨inferInstance, hS_sol, hK, hKsm, hKpos, hKunit, hKsemi⟩
  have hS0 : S.base.metric 0 = b := P_flow.start
  have hS_max : ∀ t ∈ Set.Ico 0 1,
      S.base.metric t = maximalFlowMetric (I := MainI3) b t := fun t ht =>
    (maximalFlowMetric_eq_flow (I := MainI3) (M := M) b P_flow ht.1 ht.2).symm
  have hsetup : IsFiniteFlowSetup (M := M) (T := 1) (hT := one_pos) b S K :=
    ⟨one_pos, hclosed, hb_max, hS_max⟩
  let Tj : ℕ → ℝ := fun j => 1 - (1 : ℝ) / ((j : ℝ) + 2)
  have hTj0 : ∀ j, 0 ≤ Tj j := fun j => by
    dsimp [Tj]
    have hle : (1 : ℝ) / ((j : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have hTjT : ∀ j, Tj j < (maximalTime (I := MainI3) (M := M) b).toReal := fun j => by
    rw [hb_toReal]
    dsimp [Tj]
    have hpos : (0 : ℝ) < 1 / ((j : ℝ) + 2) := by positivity
    linarith
  have hTj_lim : Tendsto Tj atTop (𝓝 (maximalTime (I := MainI3) (M := M) b).toReal) := by
    rw [hb_toReal]
    have hzero : Tendsto (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [Tj] using tendsto_const_nhds.sub hzero
  have hne : Nonempty M := by
    by_contra hnot
    have hEmpty : IsEmpty M := not_nonempty_iff.mp hnot
    obtain ⟨t, _ht0, _htT, hlt⟩ := hb_II.2 0
    have hrange : Set.range (curvatureNormAt (I := MainI3) (M := M) b t) = ∅ :=
      Set.range_eq_empty _
    have hcurv0 : curvatureMax (I := MainI3) (M := M) b t = 0 := by
      rw [curvatureMax, hrange, Real.sSup_empty]
    rw [hcurv0, mul_zero] at hlt
    linarith
  obtain ⟨p, tseq, Q, A, ht_bnd, hQ_eq, hA_eq, _hmax_on, hQ_nn,
      hQ_lim, hA_lim, ht_lim, _hQt_lim, _hrb⟩ :=
    typeII_point_picking (M := M) b hb_II Tj hTj0 hTjT hTj_lim
  have ht_mem : ∀ j, tseq j ∈ Set.Ico (0 : ℝ) 1 := fun j =>
    ⟨(ht_bnd j).1, lt_of_le_of_lt (ht_bnd j).2 (by simpa [hb_toReal] using hTjT j)⟩
  have ht_lim1 : Tendsto tseq atTop (𝓝 1) := by simpa [hb_toReal] using ht_lim
  obtain ⟨φ, hφ_mono, z, hz_smooth, hz_conv⟩ :=
    (hBrTerm S K (by simp) hclosed).1 p tseq ht_mem ht_lim1
  let p' : ℕ → M := fun j => p (φ j)
  let t' : ℕ → ℝ := fun j => tseq (φ j)
  have ht'_mem : ∀ j, t' j ∈ Set.Ico (0 : ℝ) 1 := fun j => ht_mem (φ j)
  have ht'_lim : Tendsto t' atTop (𝓝 1) := ht_lim1.comp hφ_mono.tendsto_atTop
  obtain ⟨hreg_poles, hpole_lim, hterm_lim⟩ :=
    poleLimits_of_densityConvergesOnSpacetime hclosed ht'_mem ht'_lim hz_smooth hz_conv
  have hQ'_eq : ∀ i, riemannNormAt (S.base.metric (t' i)) (p' i) = Q (φ i) := fun i => by
    rw [hQ_eq (φ i)]
    exact (curvatureNormAt_eq_flow (I := MainI3) (M := M) b P_flow
      (ht'_mem i).1 (ht'_mem i).2 (p' i)).symm
  have hA_le : ∀ i, A (φ i) ≤ (1 - t' i) * riemannNormAt (S.base.metric (t' i)) (p' i) := by
    intro i
    rw [hQ'_eq i, hA_eq (φ i)]
    have hTjlt : Tj (φ i) < 1 := by simpa [hb_toReal] using hTjT (φ i)
    exact mul_le_mul_of_nonneg_right (by linarith) (hQ_nn (φ i))
  have hscaled_lim : Tendsto
      (fun i => (1 - t' i) * riemannNormAt (S.base.metric (t' i)) (p' i)) atTop atTop :=
    tendsto_atTop_mono hA_le (hA_lim.comp hφ_mono.tendsto_atTop)
  have hunscaled_lim :
      Tendsto (fun i => riemannNormAt (S.base.metric (t' i)) (p' i)) atTop atTop := by
    refine tendsto_atTop_mono (fun i => ?_) (hQ_lim.comp hφ_mono.tendsto_atTop)
    simp only [Function.comp_apply, hQ'_eq i, le_refl]
  have hblow_unscaled : HasCurvatureBlowUpPoles (S := S) (T := 1) p' t' :=
    ⟨ht'_mem, ht'_lim, hunscaled_lim⟩
  obtain ⟨kindQ, Qpair, _hkind_mem, hQ_std, hQ_uniq, hEveryQ⟩ :=
    hBrQual b 1 one_pos S K hsetup hb_II z p' t' hreg_poles hblow_unscaled
  have hcyl_tan : HasCylindricalTangent P_flow K z :=
    hasCylindricalTangent_of_everyScale P_flow K z kindQ Qpair hQ_std hEveryQ
  have hrapid : RapidEntropyDecay (F := P_flow) (K := K) z := by
    by_contra hnot
    have hfail : FailsRapidEntropyDecay (F := P_flow) (K := K) z := by
      obtain ⟨B, hB⟩ := not_forall.mp hnot
      obtain ⟨hBpos, hnotC⟩ := not_imp.mp hB
      exact ⟨B, hBpos, hnotC⟩
    have hscaled_flow : ∀ C : ℝ, ∀ᶠ i in atTop,
        C < (1 - t' i) * flowCurvatureNorm P_flow (t' i) (p' i) := fun C =>
      hscaled_lim.eventually_gt_atTop C
    have hrap := (hNonrapid b 1 P_flow K z hfin_b hb_toReal.symm hclosed hcyl_tan hfail).2
      p' t' ht'_mem ht'_lim hscaled_flow hterm_lim
    exact hnot hrap
  have hfast_ent : HasFastEntropyDecay (S := S) (K := K) z :=
    hFastEnt b P_flow K z hclosed hrapid
  have hsurv_z : SurvivorFastChartConclusion (S := S) (K := K) z :=
    (hSurv S K hclosed).1 p' t' ht'_mem ht'_lim hscaled_lim z hz_smooth hpole_lim
  obtain ⟨q_s, C_s10, V_s10, Vf_s10, hTan_s10, hq_s10, hSm_s10, hMat_s10, hVel_s10, hAll_s10⟩ :=
    hsurv_z
  let kind : CylinderType := q_s.toCylinderType
  let F : ℝ → Cylinder → M := fun s p => (C_s10 s).toFun p
  let hF : ∀ s, ContMDiff CylinderModel MainI3 (∞ : ℕ∞ω) (F s) := fun s => (C_s10 s).smooth
  obtain ⟨hinj, Zvec, Zform, J_s, c_s, C_s, C₀_s,
      hJ_pos, _hc_pos, hc_le_one, _hC_pos, _hC₀_nn, hFB_s, hICen_s, hISc_s⟩ :=
    hSurvBridge X S K z q_s C_s10 V_s10 Vf_s10 hclosed hfast_ent hTan_s10 hq_s10 hSm_s10
      hMat_s10 hVel_s10 hAll_s10
  have hXm_pos : (0 : ℝ) < (X.m : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) X.m_ge_two
  have hXP_pos : (0 : ℝ) < X.P := lt_trans (by linarith [hXm_pos]) X.P_gt
  have hXk_ge2 : 2 ≤ X.k := le_trans (by norm_num) X.k_ge_five
  obtain ⟨s0_sm, _Cb_sm, _hCb_sm, ⟨U_sm, hU_sm_open, hU_sm_sub, hU_sm_cont⟩, hEmb_s10, _⟩ :=
    hAll_s10 (X.m : ℝ) X.P X.k hXm_pos hXP_pos hXk_ge2
  have hfast10 : IsFastEndpoint (S := S) (K := K) z :=
    ⟨survivorFastChartConclusion_to_sec10
        ⟨q_s, C_s10, V_s10, Vf_s10, hTan_s10, hq_s10, hSm_s10, hMat_s10, hVel_s10, hAll_s10⟩,
      hasFastEntropyDecay_to_sec10 hfast_ent⟩
  obtain ⟨J_c, C_c, hJc_1, hCc_pos, hICv_c⟩ :=
    intrinsicCurvatureBounds_of_corFastCenterBalls X S K z hclosed hS_sol hz_smooth hfast10
      (hBalls S K z)
  let J : ℝ := max (max J_s J_c) (max s0_sm 1)
  let C : ℝ := max C_s C_c
  have hJ_ge_s : J_s ≤ J := (le_max_left J_s J_c).trans (le_max_left _ _)
  have hJ_ge_c : J_c ≤ J := (le_max_right J_s J_c).trans (le_max_left _ _)
  have hJ_ge_s0 : s0_sm ≤ J := (le_max_left s0_sm 1).trans (le_max_right _ _)
  have hJ_ge_1 : 1 ≤ J := (le_max_right s0_sm 1).trans (le_max_right _ _)
  have hJ_pos' : 0 < J := lt_of_lt_of_le one_pos hJ_ge_1
  have hFB : FastChartBounds X (fun t => S.base.metric t) F hF hinj Zvec Zform J c_s C :=
    fastChartBounds_mono X _ F hF hinj Zvec Zform hJ_ge_s (le_max_left C_s C_c) hJ_pos' hFB_s
  have hJoint : HasJointChartSmoothness (I := MainI3) X F J c_s := by
    refine ⟨U_sm, hU_sm_open, fun p hp => hU_sm_sub ⟨hJ_ge_s0.trans hp.1, ?_⟩, hU_sm_cont⟩
    have hs_pos : 0 < p.1 := lt_of_lt_of_le hJ_pos' hp.1
    have hlt : |p.2.2| < c_s * p.1 ^ X.m := hp.2
    have hle : c_s * p.1 ^ X.m ≤ p.1 ^ (X.m : ℝ) := by
      rw [Real.rpow_natCast]
      calc c_s * p.1 ^ X.m ≤ 1 * p.1 ^ X.m :=
            mul_le_mul_of_nonneg_right hc_le_one (pow_nonneg hs_pos.le _)
        _ = p.1 ^ X.m := one_mul _
    exact le_of_lt (lt_of_lt_of_le hlt hle)
  have hICen : IntrinsicCenterBounds F S K z J C₀_s :=
    intrinsicCenterBounds_mono F S K z hJ_ge_s le_rfl hICen_s
  have hISc : IntrinsicScalarBounds X S K z J C :=
    intrinsicScalarBounds_mono X S K z hJ_ge_s (le_max_left C_s C_c) hISc_s
  have hICv : IntrinsicCurvatureBounds X S K z J C :=
    intrinsicCurvatureBounds_mono X S K z hJ_ge_c (le_max_right C_s C_c) hICv_c
  have hdeck_eq : ∀ y : Cylinder, kind.deck y = q_s.act y := by
    intro y
    cases q_s <;> rfl
  have hdeck : ∀ (s : ℝ) (y : Cylinder), F s (kind.deck y) = F s y := fun s y => by
    dsimp only [F]
    rw [hdeck_eq y, ← hq_s10 s]
    exact (C_s10 s).equivariant y
  have hQemb : IsQuotientTubeEmbedding X F J c_s kind := by
    intro s hs
    have hs0 : s0_sm ≤ s := hJ_ge_s0.trans hs
    have hs_pos : 0 < s := lt_of_lt_of_le hJ_pos' hs
    have hsub : axialTube c_s X.m s ⊆ tube (s ^ (X.m : ℝ)) := by
      intro y hy
      have hlt : |y.2| < c_s * s ^ X.m := hy
      have hle : c_s * s ^ X.m ≤ s ^ (X.m : ℝ) := by
        rw [Real.rpow_natCast]
        calc c_s * s ^ X.m ≤ 1 * s ^ X.m :=
              mul_le_mul_of_nonneg_right hc_le_one (pow_nonneg hs_pos.le _)
          _ = s ^ X.m := one_mul _
      exact le_of_lt (lt_of_lt_of_le hlt hle)
    refine ⟨fun y _ => hdeck s y, fun y hy y' hy' => ?_, ?_⟩
    · have h1 := (hEmb_s10 s hs0).1 y (hsub hy) y' (hsub hy')
      rwa [hq_s10 s, ← hdeck_eq y'] at h1
    · intro U hU _
      exact (C_s10 s).localDiff.isOpenMap _ (hU.inter (isOpen_axialTube c_s X.m s))
  have hkind_eq : kind.toCylinderKind = q_s.toCylinderKind := by
    cases q_s <;> rfl
  have hUniqueTan : Sec05RestHasUniqueCylindricalTangent (S := S) (K := K) (T := 1)
      (hT := one_pos) z kind.toCylinderKind := by
    rw [hkind_eq]
    exact sec05RestHasUniqueCylindricalTangent_of_has_and_unique hTan_s10 hQ_uniq
  exact ⟨T, hT, S, K, z, kind, F, hF, hinj, Zvec, Zform, J, c_s, C, C₀_s,
    hTeq, hclosed, hS0, hfast_ent,
    ⟨hFB, hJoint, hICen, hISc, hICv, hdeck, hQemb, hUniqueTan⟩⟩

/-- Specialization of `exists_coherentChart_of_typeII_connected_with` to `defaultExponents`
(`kHarmonic = 4`, `k = 8`). -/
theorem exists_coherentChart_of_typeII_connected
    {M : Type u} [TopologicalSpace M] [ChartedSpace MainE3 M] [IsManifold MainI3 (∞ : ℕ∞ω) M]
    [IsManifold MainI3 1 M] [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [BoundarylessManifold MainI3 M] [T3Space M]
    (hBrTerm : ∀ {T : ℝ} {hT : 0 < T}
      (S : SolutionOn (I := MainI3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
      (K : M → ℝ → M → ℝ → ℝ),
      LemBrTerminalMeasuresStatement (E := MainE3) (H := MainE3) (I := MainI3) (M := M)
        (T := T) (hT := hT) (S := S) (K := K))
    (hBrQual : PropBrQualitativeEntryStatement (M := M))
    (hNonrapid : CorNonrapidFixedTestStatement (M := M))
    (hSurv : ∀ {T : ℝ} {hT : 0 < T}
      (S : SolutionOn (I := MainI3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
      (K : M → ℝ → M → ℝ → ℝ),
      ThmSurvivorFastChartsStatement (M := M) (T := T) (hT := hT) S K)
    (hBalls : ∀ {T : ℝ} {hT : 0 < T}
      (S : SolutionOn (I := MainI3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
      (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel S K),
      CorFastCenterBallsStatement (M := M) (T := T) (hT := hT) S K z)
    (hFastEnt : RapidToFastEntropyDecayBridge M)
    (hSurvBridge : SurvivorToFastChartBridge M)
    (ECyl betaCyl EUnder : ℝ) (hbeta : 0 < betaCyl)
    (g : Met MainI3 M) (hII : HasTypeIISingularity (I := MainI3) (M := M) g.toMetric) :
    let _ : MeasurableSpace M := borel M
    let _ : BorelSpace M := ⟨rfl⟩
    ∃ (T : ℝ) (hT : 0 < T)
      (S : SolutionOn (I := MainI3) (M := M) (RealTimeInterval.closedOpen 0 1 one_pos))
      (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel S K)
      (kind : CylinderType) (F : ℝ → Cylinder → M)
      (hF : ∀ s, ContMDiff CylinderModel MainI3 (∞ : ℕ∞ω) (F s))
      (hinj : ∀ s p, Function.Injective (mfderiv CylinderModel MainI3 (F s) p))
      (Zvec : ℝ → (p : Cylinder) → TangentSpace CylinderModel p)
      (Zform : ℝ → CylinderTensor 1) (J c C C₀ : ℝ),
      maximalTime g.toMetric = ENNReal.ofReal T ∧
      IsClosedRicciFlowHeatKernel (S := S) (K := K) ∧
      S.base.metric 0 = scaleMetric T⁻¹ (inv_pos.mpr hT) g.toMetric ∧
      HasFastEntropyDecay (S := S) (K := K) z ∧
      HasCoherentChartFamilyData (defaultExponents ECyl betaCyl EUnder hbeta)
        S K z F hF hinj Zvec Zform J c C C₀ kind :=
  exists_coherentChart_of_typeII_connected_with hBrTerm hBrQual hNonrapid hSurv hBalls
    hFastEnt hSurvBridge ECyl betaCyl EUnder hbeta 4 le_rfl (fun _ _ => 8)
    (fun _ _ _ _ => le_rfl) g hII

/-- **Horizon-parameterized top-down proof of `GenericTypeI.ThmMainStatement`
(`paper/generic-type-i.tex:15624, 18189--18231`)** for ANY admissible harmonic-map order
`kHarmonic ≥ 4` and ANY chart derivative order `kOrder K_signed K_ref ≥ kHarmonic + 4` chosen
after the comparison horizons `K_signed = D / a₀` and `K_ref = D_ref / a₀` are known.
Passes the single selected Section 10 chart family (carrying joint spacetime smoothness,
unique parabolic tangent flow tied to `L.kind`, and derivative orders `k > kHarmonic + 3` and
`k - 1 > kHarmonic + 2`) directly to the marking and fixed-source exclusion argument without
routing through the OUT row `thm:fast-meagre` (`the project notes:162`). -/
theorem thmMain_of_with_precision
    (kHarmonic : ℕ) (hkH : 4 ≤ kHarmonic)
    (kOrder : ℝ → ℝ → ℕ)
    (hkOrder : ∀ K_signed K_ref : ℝ, 1 < K_signed → 1 < K_ref →
      kHarmonic + 4 ≤ kOrder K_signed K_ref)
    (hBrTerm : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace MainE3 M]
      [IsManifold MainI3 (∞ : ℕ∞ω) M] [SigmaCompactSpace M] [T2Space M] [CompactSpace M]
      [ConnectedSpace M] {T : ℝ} {hT : 0 < T}
      (S : SolutionOn (I := MainI3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
      (K : M → ℝ → M → ℝ → ℝ),
      letI : IsManifold MainI3 1 M := IsManifold.of_le (I := MainI3) (M := M) (n := (∞ : ℕ∞ω))
        (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
      LemBrTerminalMeasuresStatement (E := MainE3) (H := MainE3) (I := MainI3) (M := M)
        (T := T) (hT := hT) (S := S) (K := K))
    (hBrQual : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace MainE3 M]
      [IsManifold MainI3 (∞ : ℕ∞ω) M] [SigmaCompactSpace M] [T2Space M] [CompactSpace M]
      [ConnectedSpace M],
      PropBrQualitativeEntryStatement (M := M))
    (hNonrapid : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace MainE3 M]
      [IsManifold MainI3 (∞ : ℕ∞ω) M] [SigmaCompactSpace M] [T2Space M] [CompactSpace M]
      [ConnectedSpace M] [BoundarylessManifold MainI3 M],
      CorNonrapidFixedTestStatement (M := M))
    (hSurv : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace MainE3 M]
      [IsManifold MainI3 (∞ : ℕ∞ω) M] [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M]
      [T3Space M] {T : ℝ} {hT : 0 < T}
      (S : SolutionOn (I := MainI3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
      (K : M → ℝ → M → ℝ → ℝ),
      ThmSurvivorFastChartsStatement (M := M) (T := T) (hT := hT) S K)
    (hBalls : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace MainE3 M]
      [IsManifold MainI3 (∞ : ℕ∞ω) M] [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M]
      [T3Space M] {T : ℝ} {hT : 0 < T}
      (S : SolutionOn (I := MainI3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
      (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel S K),
      CorFastCenterBallsStatement (M := M) (T := T) (hT := hT) S K z)
    (hFreeGraph : LemFreeMaterialGraphStatement.{u})
    (hReflPlane : LemReflectedPlaneClassStatement.{u})
    (hExcl : PropFixedSourceExclusionStatement.{u})
    (hFastEnt : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace MainE3 M]
      [IsManifold MainI3 (∞ : ℕ∞ω) M] [CompactSpace M] [T2Space M] [ConnectedSpace M],
      RapidToFastEntropyDecayBridge M)
    (hSurvBridge : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace MainE3 M]
      [IsManifold MainI3 (∞ : ℕ∞ω) M] [CompactSpace M] [T2Space M] [ConnectedSpace M],
      SurvivorToFastChartBridge M)
    (hEarlyBridge : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace MainE3 M]
      [IsManifold MainI3 (∞ : ℕ∞ω) M] [CompactSpace M] [T2Space M] [ConnectedSpace M],
      EarlySeedBridge M) :
    ThmMainStatement.{u} := by
  obtain ⟨E_min, _hE_min_nn, _⟩ := GenericTypeI.Blackbox.bk_strong_stability
  refine thmMain_of_typeII_meagre_on_connected fun M _ _ _ _ _ _ => ?_
  let _ : IsManifold MainI3 1 M :=
    IsManifold.of_le (I := MainI3) (M := M) (n := (∞ : ℕ∞ω)) (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  have _ : BoundarylessManifold MainI3 M := inferInstance
  have _ : T3Space M := inferInstance
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  obtain ⟨V, hV_dense, hV_cnt⟩ := exists_countable_dense_symmTensor02Field M
  have hMod : Countable (ModTwoClass (OrientationDoubleCover M) 2) :=
    countable_modTwoClass_two (OrientationDoubleCover M)
  obtain ⟨A⟩ := exists_ambientAtlas M
  obtain ⟨gRef⟩ := exists_smoothRiemannianMetric (I := MainI3) (M := M)
  obtain ⟨L, hL_ne, hsub⟩ :=
    exists_markingSequence_of_set_pointwise_with (M := M) 2 (1 / 9216) E_min (by norm_num)
      kHarmonic hkH kOrder hkOrder
      A gRef V hV_dense hV_cnt hMod
      (Set.ofPred (fun g : Met MainI3 M =>
        HasTypeIISingularity (I := MainI3) (M := M) g.toMetric))
      (fun g hg => by
        obtain ⟨T, hT, S, K, z, kind, F, hF, hinj, Zvec, Zform, J, c_s, C, C₀_s,
            hTeq, hclosed, hS0, hfast_ent, hcoh⟩ :=
          exists_coherentChart_of_typeII_connected_with
            (hBrTerm M) (hBrQual M) (hNonrapid M) (hSurv M) (hBalls M)
            (hFastEnt M) (hSurvBridge M)
            2 (1 / 9216) E_min (by norm_num) kHarmonic hkH kOrder hkOrder g hg
        obtain ⟨code, _, w, hw⟩ := exists_markingCode_witness_of_coherentChart_with
          hFreeGraph hReflPlane (hEarlyBridge M) A gRef V hV_dense hV_cnt
          2 (1 / 9216) E_min (by norm_num) kHarmonic hkH kOrder hkOrder
          g T hT hTeq S K z hclosed hS0 hfast_ent kind F hF hinj Zvec Zform J c_s C C₀_s hcoh
        exact ⟨code, w, hw⟩)
  refine (isMeagre_iUnion fun n => ?_).mono hsub
  exact markedMetricSet_isMeagre
    (defaultExponentsWith 2 (1 / 9216) E_min (by norm_num) kHarmonic hkH kOrder hkOrder)
    (L n) (hL_ne n) hExcl

/-- **Top-down proof of `GenericTypeI.ThmMainStatement` (`paper/generic-type-i.tex:18189--18231`)**
instantiating `thmMain_of_with_precision` at `kHarmonic = 4` and `k = 8` (strictly exceeding
the `k_hm + 3 = 7` metric and `k_hm + 2 = 6` velocity orders of `lem:signed-long-harmonic`),
from:
- `(a₁)` `LemBrTerminalMeasuresStatement`, `(a₂)` `PropBrQualitativeEntryStatement`
- `(b)` `CorNonrapidFixedTestStatement`
- `(c)` `ThmSurvivorFastChartsStatement`
- `(d)` `CorFastCenterBallsStatement`
- `(e₁)` `LemFreeMaterialGraphStatement`, `(e₂)` `LemReflectedPlaneClassStatement`
- `(h)` `PropFixedSourceExclusionStatement`
- the 3 remaining bridges (`RapidToFastEntropyDecayBridge`, `SurvivorToFastChartBridge` [pinned
  to the Section 10 chart family `C`, without returning a fresh `F` or imposing uniqueness among
  coherent chart families], `EarlySeedBridge`).
Passes the single selected chart family and its estimates directly to the marking and
fixed-source category argument, without routing through the OUT row `thm:fast-meagre`
(`the project notes:162`). -/
theorem thmMain_of
    (hBrTerm : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace MainE3 M]
      [IsManifold MainI3 (∞ : ℕ∞ω) M] [SigmaCompactSpace M] [T2Space M] [CompactSpace M]
      [ConnectedSpace M] {T : ℝ} {hT : 0 < T}
      (S : SolutionOn (I := MainI3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
      (K : M → ℝ → M → ℝ → ℝ),
      letI : IsManifold MainI3 1 M := IsManifold.of_le (I := MainI3) (M := M) (n := (∞ : ℕ∞ω))
        (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
      LemBrTerminalMeasuresStatement (E := MainE3) (H := MainE3) (I := MainI3) (M := M)
        (T := T) (hT := hT) (S := S) (K := K))
    (hBrQual : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace MainE3 M]
      [IsManifold MainI3 (∞ : ℕ∞ω) M] [SigmaCompactSpace M] [T2Space M] [CompactSpace M]
      [ConnectedSpace M],
      PropBrQualitativeEntryStatement (M := M))
    (hNonrapid : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace MainE3 M]
      [IsManifold MainI3 (∞ : ℕ∞ω) M] [SigmaCompactSpace M] [T2Space M] [CompactSpace M]
      [ConnectedSpace M] [BoundarylessManifold MainI3 M],
      CorNonrapidFixedTestStatement (M := M))
    (hSurv : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace MainE3 M]
      [IsManifold MainI3 (∞ : ℕ∞ω) M] [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M]
      [T3Space M] {T : ℝ} {hT : 0 < T}
      (S : SolutionOn (I := MainI3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
      (K : M → ℝ → M → ℝ → ℝ),
      ThmSurvivorFastChartsStatement (M := M) (T := T) (hT := hT) S K)
    (hBalls : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace MainE3 M]
      [IsManifold MainI3 (∞ : ℕ∞ω) M] [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M]
      [T3Space M] {T : ℝ} {hT : 0 < T}
      (S : SolutionOn (I := MainI3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
      (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel S K),
      CorFastCenterBallsStatement (M := M) (T := T) (hT := hT) S K z)
    (hFreeGraph : LemFreeMaterialGraphStatement.{u})
    (hReflPlane : LemReflectedPlaneClassStatement.{u})
    (hExcl : PropFixedSourceExclusionStatement.{u})
    (hFastEnt : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace MainE3 M]
      [IsManifold MainI3 (∞ : ℕ∞ω) M] [CompactSpace M] [T2Space M] [ConnectedSpace M],
      RapidToFastEntropyDecayBridge M)
    (hSurvBridge : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace MainE3 M]
      [IsManifold MainI3 (∞ : ℕ∞ω) M] [CompactSpace M] [T2Space M] [ConnectedSpace M],
      SurvivorToFastChartBridge M)
    (hEarlyBridge : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace MainE3 M]
      [IsManifold MainI3 (∞ : ℕ∞ω) M] [CompactSpace M] [T2Space M] [ConnectedSpace M],
      EarlySeedBridge M) :
    ThmMainStatement.{u} :=
  thmMain_of_with_precision 4 le_rfl (fun _ _ => 8) (fun _ _ _ _ => le_rfl)
    hBrTerm hBrQual hNonrapid hSurv hBalls hFreeGraph hReflPlane hExcl
    hFastEnt hSurvBridge hEarlyBridge

/-- **Level-1 wired closure `thmMain_of_l1_wired`** substituting all existing `s20` Level-1
reductions (`corNonrapidFixedTest_of`, `thmSurvivorFastCharts_of`, `corFastCenterBalls_of`,
and `propFixedSourceExclusion_of`) directly into `thmMain_of`. -/
theorem thmMain_of_l1_wired
    (hBrTerm : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace MainE3 M]
      [IsManifold MainI3 (∞ : ℕ∞ω) M] [SigmaCompactSpace M] [T2Space M] [CompactSpace M]
      [ConnectedSpace M] {T : ℝ} {hT : 0 < T}
      (S : SolutionOn (I := MainI3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
      (K : M → ℝ → M → ℝ → ℝ),
      letI : IsManifold MainI3 1 M := IsManifold.of_le (I := MainI3) (M := M) (n := (∞ : ℕ∞ω))
        (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
      LemBrTerminalMeasuresStatement (E := MainE3) (H := MainE3) (I := MainI3) (M := M)
        (T := T) (hT := hT) (S := S) (K := K))
    (hBrQual : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace MainE3 M]
      [IsManifold MainI3 (∞ : ℕ∞ω) M] [SigmaCompactSpace M] [T2Space M] [CompactSpace M]
      [ConnectedSpace M],
      PropBrQualitativeEntryStatement (M := M))
    (hSec09Chart : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace MainE3 M]
      [IsManifold MainI3 (∞ : ℕ∞ω) M] [SigmaCompactSpace M] [T2Space M] [CompactSpace M]
      [ConnectedSpace M] [BoundarylessManifold MainI3 M],
      Sec09NonrapidChartAndCutoff (M := M))
    (hSlowNeck : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace MainE3 M]
      [IsManifold MainI3 (∞ : ℕ∞ω) M] [SigmaCompactSpace M] [T2Space M] [CompactSpace M]
      [ConnectedSpace M] [BoundarylessManifold MainI3 M],
      LemSlowNeckRegionStatementFixed (M := M))
    (hFwdHeat : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace MainE3 M]
      [IsManifold MainI3 (∞ : ℕ∞ω) M] [SigmaCompactSpace M] [T2Space M] [CompactSpace M]
      [ConnectedSpace M] [BoundarylessManifold MainI3 M],
      Sec09ForwardHeatDensityProp (M := M))
    (hCoh : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace MainE3 M]
      [IsManifold MainI3 (∞ : ℕ∞ω) M] [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M]
      [T3Space M] {T : ℝ} {hT : 0 < T}
      (S : SolutionOn (I := MainI3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
      (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel S K),
      PropCoherentGrowingChartsStatement (M := M) S K z)
    (hStep3 : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace MainE3 M]
      [IsManifold MainI3 (∞ : ℕ∞ω) M] [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M]
      [T3Space M] {T : ℝ} {hT : 0 < T}
      (S : SolutionOn (I := MainI3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
      (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel S K),
      Sec10Step3SimultaneousGluing (M := M) S K z)
    (hGapTan : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace MainE3 M]
      [IsManifold MainI3 (∞ : ℕ∞ω) M] [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M]
      [T3Space M] {T : ℝ} {hT : 0 < T}
      (S : SolutionOn (I := MainI3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
      (K : M → ℝ → M → ℝ → ℝ),
      Sec10TypeIILimitHasCylindricalTangentGap (M := M) S K)
    (hGapEnt : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace MainE3 M]
      [IsManifold MainI3 (∞ : ℕ∞ω) M] [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M]
      [T3Space M] {T : ℝ} {hT : 0 < T}
      (S : SolutionOn (I := MainI3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
      (K : M → ℝ → M → ℝ → ℝ),
      Sec10TypeIILimitSec10RapidEntropyDecayGap (M := M) S K)
    (hGauss : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace MainE3 M]
      [IsManifold MainI3 (∞ : ℕ∞ω) M] [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M]
      [T3Space M] {T : ℝ} {hT : 0 < T}
      (S : SolutionOn (I := MainI3) (M := M) (RealTimeInterval.closedOpen 0 T hT)),
      Sec11GaussianEstimateUniform (M := M) S 1 (1 / 2))
    (hBarrier : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace MainE3 M]
      [IsManifold MainI3 (∞ : ℕ∞ω) M] [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M]
      [T3Space M] {T : ℝ} {hT : 0 < T}
      (S : SolutionOn (I := MainI3) (M := M) (RealTimeInterval.closedOpen 0 T hT)),
      Sec11BarrierEstimateUniform (M := M) S 1 (1 / 2) fun a' => 1 / 1152 * ((4 - a') / 2) ^ 2)
    (hOde : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace MainE3 M]
      [IsManifold MainI3 (∞ : ℕ∞ω) M] [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M]
      [T3Space M] {T : ℝ} {hT : 0 < T}
      (S : SolutionOn (I := MainI3) (M := M) (RealTimeInterval.closedOpen 0 T hT)),
      Sec11ScalarODEBound (M := M) S 1 fun a' => 1 / 1152 * ((4 - a') / 2) ^ 2)
    (hComm : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace MainE3 M]
      [IsManifold MainI3 (∞ : ℕ∞ω) M] [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M]
      [T3Space M] {T : ℝ} {hT : 0 < T}
      (S : SolutionOn (I := MainI3) (M := M) (RealTimeInterval.closedOpen 0 T hT)),
      Sec11RicciCommutatorBound (M := M) S 1 fun a' => 1 / 1152 * ((4 - a') / 2) ^ 2)
    (hBallTube : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace MainE3 M]
      [IsManifold MainI3 (∞ : ℕ∞ω) M] [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M]
      [T3Space M] {T : ℝ} {hT : 0 < T}
      (S : SolutionOn (I := MainI3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
      (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel S K)
      (F : ℝ → Sec10CylChart M) (m m' : ℝ),
      0 < m → 1 / 2 < m' → m < m' → Sec11BallTubeBridge (M := M) S K z m m' F)
    (hScScale : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace MainE3 M]
      [IsManifold MainI3 (∞ : ℕ∞ω) M] [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M]
      [T3Space M] {T : ℝ} {hT : 0 < T}
      (S : SolutionOn (I := MainI3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
      (F : ℝ → Sec10CylChart M), Sec11ScalarScalingEstimate (M := M) S F)
    (hRmBridge : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace MainE3 M]
      [IsManifold MainI3 (∞ : ℕ∞ω) M] [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M]
      [T3Space M] {T : ℝ} {hT : 0 < T}
      (S : SolutionOn (I := MainI3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
      (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel S K),
      Sec11RmBoundBridge (M := M) S z)
    (hFreeGraph : LemFreeMaterialGraphStatement.{u})
    (hReflPlane : LemReflectedPlaneClassStatement.{u})
    (hSecants : LemUniformFastSecantsStatement.{u})
    (hDecay : StoppedTerminalScalarDecay.{u})
    (hFastEnt : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace MainE3 M]
      [IsManifold MainI3 (∞ : ℕ∞ω) M] [CompactSpace M] [T2Space M] [ConnectedSpace M],
      RapidToFastEntropyDecayBridge M)
    (hSurvBridge : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace MainE3 M]
      [IsManifold MainI3 (∞ : ℕ∞ω) M] [CompactSpace M] [T2Space M] [ConnectedSpace M],
      SurvivorToFastChartBridge M)
    (hEarlyBridge : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace MainE3 M]
      [IsManifold MainI3 (∞ : ℕ∞ω) M] [CompactSpace M] [T2Space M] [ConnectedSpace M],
      EarlySeedBridge M) :
    ThmMainStatement.{u} := by
  have hNonrapid : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace MainE3 M]
      [IsManifold MainI3 (∞ : ℕ∞ω) M] [SigmaCompactSpace M] [T2Space M] [CompactSpace M]
      [ConnectedSpace M] [BoundarylessManifold MainI3 M],
      CorNonrapidFixedTestStatement (M := M) := fun M _ _ _ _ _ _ _ _ =>
    corNonrapidFixedTest_of (hSec09Chart M) (hSlowNeck M) (hFwdHeat M)
  have hSurv : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace MainE3 M]
      [IsManifold MainI3 (∞ : ℕ∞ω) M] [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M]
      [T3Space M] {T : ℝ} {hT : 0 < T}
      (S : SolutionOn (I := MainI3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
      (K : M → ℝ → M → ℝ → ℝ),
      ThmSurvivorFastChartsStatement (M := M) (T := T) (hT := hT) S K :=
    fun M _ _ _ _ _ _ _ T hT S K =>
      thmSurvivorFastCharts_of S K (hCoh M S K) (hStep3 M S K) (hGapTan M S K) (hGapEnt M S K)
  have hBalls : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace MainE3 M]
      [IsManifold MainI3 (∞ : ℕ∞ω) M] [SigmaCompactSpace M] [CompactSpace M] [ConnectedSpace M]
      [T3Space M] {T : ℝ} {hT : 0 < T}
      (S : SolutionOn (I := MainI3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
      (K : M → ℝ → M → ℝ → ℝ) (z : TerminalKernel S K),
      CorFastCenterBallsStatement (M := M) (T := T) (hT := hT) S K z :=
    fun M _ _ _ _ _ _ _ T hT S K z =>
      corFastCenterBalls_of z (hSurv M S K) (hGauss M S) (hBarrier M S) (hOde M S) (hComm M S)
        (hBallTube M S K z) (hScScale M S) (hRmBridge M S K z)
  have hExcl : PropFixedSourceExclusionStatement.{u} :=
    propFixedSourceExclusion_of hSecants hDecay
  exact thmMain_of hBrTerm hBrQual hNonrapid hSurv hBalls hFreeGraph hReflPlane hExcl
    hFastEnt hSurvBridge hEarlyBridge

end MainWiringAndTests

section NonOrientableConcrete

open DifferentialGeometry.Geometry.Riemannian

theorem exists_pos_smul_add_mem_range_met
    {M : Type u} [TopologicalSpace M] [ChartedSpace MainE3 M] [IsManifold MainI3 (∞ : ℕ∞ω) M]
    [T2Space M] [CompactSpace M]
    (gRef : SmoothRiemannianMetric MainI3 M) (A : SymmTensor02Field MainI3 M) :
    ∃ (ε : ℝ) (gB : Met MainI3 M),
      0 < ε ∧ gB.toSymmTensor02Field = gRef.toSymmTensor02Field + ε • A := by
  have hU : IsOpen (Set.range (Met.toSymmTensor02Field (I := MainI3) (M := M))) :=
    Met.isOpen_range_toSymmTensor02Field
  have h0 : gRef.toSymmTensor02Field ∈
      Set.range (Met.toSymmTensor02Field (I := MainI3) (M := M)) := ⟨⟨gRef⟩, rfl⟩
  have hcont : Continuous (fun t : ℝ => gRef.toSymmTensor02Field + t • A) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have htend : Tendsto (fun t : ℝ => gRef.toSymmTensor02Field + t • A) (𝓝 (0 : ℝ))
      (𝓝 gRef.toSymmTensor02Field) := by
    simpa only [zero_smul, add_zero] using hcont.tendsto (0 : ℝ)
  have hev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      gRef.toSymmTensor02Field + t • A ∈
        Set.range (Met.toSymmTensor02Field (I := MainI3) (M := M)) :=
    htend (hU.mem_nhds h0)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  let ε : ℝ := δ / 2
  have hε : 0 < ε := half_pos hδ
  have hdist : dist ε 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε]
    exact half_lt_self hδ
  obtain ⟨gB, hgB⟩ := hball hdist
  exact ⟨ε, gB, hε, hgB⟩

/-- Deck involution `τ : OrientationDoubleCover M → OrientationDoubleCover M` swapping the two
orientations over each point of `M`. -/
def orientationDoubleCover_deck
    (M : Type u) [TopologicalSpace M] [ChartedSpace MainE3 M] [IsManifold MainI3 (∞ : ℕ∞ω) M] :
    OrientationDoubleCover M → OrientationDoubleCover M :=
  DifferentialGeometry.Topology.Manifold.tangentOrientationDeck (M := M) threeSpace_finrank

/-- Deck involution on `OrientationDoubleCover M` as a smooth diffeomorphism. -/
def orientationDoubleCover_deckDiffeomorph
    (M : Type u) [TopologicalSpace M] [ChartedSpace MainE3 M] [IsManifold MainI3 (∞ : ℕ∞ω) M] :
    OrientationDoubleCover M ≃ₘ⟮MainI3, MainI3⟯ OrientationDoubleCover M :=
  DifferentialGeometry.Topology.Manifold.tangentOrientationDeckDiffeomorph (M := M)
    threeSpace_finrank

theorem orientationDoubleCover_deck_involutive
    (M : Type u) [TopologicalSpace M] [ChartedSpace MainE3 M] [IsManifold MainI3 (∞ : ℕ∞ω) M] :
    Function.Involutive (orientationDoubleCover_deck M) :=
  DifferentialGeometry.Topology.Manifold.tangentOrientationDeck_involutive threeSpace_finrank

theorem orientationDoubleCover_deck_projects
    (M : Type u) [TopologicalSpace M] [ChartedSpace MainE3 M] [IsManifold MainI3 (∞ : ℕ∞ω) M]
    (y : OrientationDoubleCover M) :
    orientationDoubleCoverProj M (orientationDoubleCover_deck M y) =
      orientationDoubleCoverProj M y :=
  DifferentialGeometry.Topology.Manifold.tangentOrientationDeck_projects threeSpace_finrank y

noncomputable def coverRefMetric
    (M : Type u) [TopologicalSpace M] [ChartedSpace MainE3 M] [IsManifold MainI3 (∞ : ℕ∞ω) M]
    [T2Space M] [CompactSpace M] :
    SmoothRiemannianMetric MainI3 M :=
  Classical.choice (exists_smoothRiemannianMetric (I := MainI3) (M := M))

/-- Pull back a smooth symmetric `(0,2)`-tensor field on a closed 3-manifold `M` along
`orientationDoubleCoverProj M`. -/
def pullbackSymmTensorCover
    {M : Type u} [TopologicalSpace M] [ChartedSpace MainE3 M] [IsManifold MainI3 (∞ : ℕ∞ω) M]
    [T2Space M] [CompactSpace M]
    (A : SymmTensor02Field MainI3 M) :
    SymmTensor02Field MainI3 (OrientationDoubleCover M) :=
  let gRef := coverRefMetric M
  let hEx := exists_pos_smul_add_mem_range_met gRef A
  let ε : ℝ := Classical.choose hEx
  let gB : Met MainI3 M := Classical.choose (Classical.choose_spec hEx)
  ε⁻¹ • ((pullbackCoverMetric gB.toMetric).toSymmTensor02Field -
    (pullbackCoverMetric gRef).toSymmTensor02Field)

theorem pullbackSymmTensorCover_apply
    {M : Type u} [TopologicalSpace M] [ChartedSpace MainE3 M] [IsManifold MainI3 (∞ : ℕ∞ω) M]
    [T2Space M] [CompactSpace M]
    (A : SymmTensor02Field MainI3 M) (y : OrientationDoubleCover M)
    (v w : TangentSpace MainI3 y) :
    (pullbackSymmTensorCover A).apply y v w =
      A.apply (orientationDoubleCoverProj M y)
        (mfderiv MainI3 MainI3 (orientationDoubleCoverProj M) y v)
        (mfderiv MainI3 MainI3 (orientationDoubleCoverProj M) y w) := by
  dsimp only [pullbackSymmTensorCover]
  set gRef := coverRefMetric M
  set hEx := exists_pos_smul_add_mem_range_met gRef A
  set ε : ℝ := Classical.choose hEx
  set gB : Met MainI3 M := Classical.choose (Classical.choose_spec hEx)
  have hspec := Classical.choose_spec (Classical.choose_spec hEx)
  have hε : 0 < ε := hspec.1
  have hgB : gB.toSymmTensor02Field = gRef.toSymmTensor02Field + ε • A := hspec.2
  rw [SymmTensor02Field.apply_smul, SymmTensor02Field.apply_sub,
    SmoothRiemannianMetric.toSymmTensor02Field_apply,
    SmoothRiemannianMetric.toSymmTensor02Field_apply,
    pullbackCoverMetric_inner, pullbackCoverMetric_inner]
  let v' := mfderiv MainI3 MainI3 (orientationDoubleCoverProj M) y v
  let w' := mfderiv MainI3 MainI3 (orientationDoubleCoverProj M) y w
  have hpt := congrArg (fun T : SymmTensor02Field MainI3 M =>
    T.apply (orientationDoubleCoverProj M y) v' w') hgB
  simp only [Met.toSymmTensor02Field_apply, SymmTensor02Field.apply_add,
    SymmTensor02Field.apply_smul, SmoothRiemannianMetric.toSymmTensor02Field_apply] at hpt
  rw [hpt]
  have hne : ε ≠ 0 := hε.ne'
  dsimp only [ε, gRef, v', w'] at *
  field_simp [hne]
  ring

/-- Pull back a smooth symmetric `(0,2)`-tensor field on `OrientationDoubleCover M` along
`orientationDoubleCover_deckDiffeomorph M`. -/
def pullbackSymmTensorDeck
    {M : Type u} [TopologicalSpace M] [ChartedSpace MainE3 M] [IsManifold MainI3 (∞ : ℕ∞ω) M]
    [T2Space M]
    (B : SymmTensor02Field MainI3 (OrientationDoubleCover M)) :
    SymmTensor02Field MainI3 (OrientationDoubleCover M) where
  toTensor0SField := Geometry.Metric.Convergence.pullbackTensor02FieldCross
    (orientationDoubleCover_deckDiffeomorph M) B.toTensor0SField
  symm' y v w := by
    change (Geometry.Metric.Convergence.pullbackTensor02FieldCross
        (orientationDoubleCover_deckDiffeomorph M) B.toTensor0SField) y ![v, w] =
      (Geometry.Metric.Convergence.pullbackTensor02FieldCross
        (orientationDoubleCover_deckDiffeomorph M) B.toTensor0SField) y ![w, v]
    rw [Geometry.Metric.Convergence.pullbackTensor02FieldCross_apply,
      Geometry.Metric.Convergence.pullbackTensor02FieldCross_apply]
    have hfun1 : (fun j : Fin 2 =>
        mfderiv MainI3 MainI3 (orientationDoubleCover_deckDiffeomorph M :
          OrientationDoubleCover M → OrientationDoubleCover M) y (![v, w] j)) =
        ![mfderiv MainI3 MainI3 (orientationDoubleCover_deck M) y v,
          mfderiv MainI3 MainI3 (orientationDoubleCover_deck M) y w] := by
      ext j
      fin_cases j <;> rfl
    have hfun2 : (fun j : Fin 2 =>
        mfderiv MainI3 MainI3 (orientationDoubleCover_deckDiffeomorph M :
          OrientationDoubleCover M → OrientationDoubleCover M) y (![w, v] j)) =
        ![mfderiv MainI3 MainI3 (orientationDoubleCover_deck M) y w,
          mfderiv MainI3 MainI3 (orientationDoubleCover_deck M) y v] := by
      ext j
      fin_cases j <;> rfl
    rw [hfun1, hfun2]
    exact B.symm' (orientationDoubleCover_deck M y) _ _

theorem pullbackSymmTensorDeck_apply
    {M : Type u} [TopologicalSpace M] [ChartedSpace MainE3 M] [IsManifold MainI3 (∞ : ℕ∞ω) M]
    [T2Space M]
    (B : SymmTensor02Field MainI3 (OrientationDoubleCover M))
    (y : OrientationDoubleCover M) (v w : TangentSpace MainI3 y) :
    (pullbackSymmTensorDeck B).apply y v w =
      B.apply (orientationDoubleCover_deck M y)
        (mfderiv MainI3 MainI3 (orientationDoubleCover_deck M) y v)
        (mfderiv MainI3 MainI3 (orientationDoubleCover_deck M) y w) := by
  change (Geometry.Metric.Convergence.pullbackTensor02FieldCross
    (orientationDoubleCover_deckDiffeomorph M) B.toTensor0SField) y ![v, w] = _
  rw [Geometry.Metric.Convergence.pullbackTensor02FieldCross_apply]
  have hfun : (fun j : Fin 2 =>
      mfderiv MainI3 MainI3 (orientationDoubleCover_deckDiffeomorph M :
        OrientationDoubleCover M → OrientationDoubleCover M) y (![v, w] j)) =
      ![mfderiv MainI3 MainI3 (orientationDoubleCover_deck M) y v,
        mfderiv MainI3 MainI3 (orientationDoubleCover_deck M) y w] := by
    ext j
    fin_cases j <;> rfl
  rw [hfun]
  rfl

theorem pullbackSymmTensorDeck_involutive
    {M : Type u} [TopologicalSpace M] [ChartedSpace MainE3 M] [IsManifold MainI3 (∞ : ℕ∞ω) M]
    [T2Space M]
    (B : SymmTensor02Field MainI3 (OrientationDoubleCover M)) :
    pullbackSymmTensorDeck (pullbackSymmTensorDeck B) = B := by
  apply SymmTensor02Field.ext_apply
  intro y v w
  rw [pullbackSymmTensorDeck_apply, pullbackSymmTensorDeck_apply]
  let τ := orientationDoubleCover_deckDiffeomorph M
  have hcomp : (τ : OrientationDoubleCover M → OrientationDoubleCover M) ∘ τ = id := by
    funext z
    exact orientationDoubleCover_deck_involutive M z
  have hd1 := mfderiv_comp_apply (x := y)
    (τ.contMDiff.mdifferentiableAt (by simp))
    (τ.contMDiff.mdifferentiableAt (by simp)) v
  have hd2 := mfderiv_comp_apply (x := y)
    (τ.contMDiff.mdifferentiableAt (by simp))
    (τ.contMDiff.mdifferentiableAt (by simp)) w
  change B.apply ((τ ∘ τ) y) (mfderiv MainI3 MainI3 τ (τ y) (mfderiv MainI3 MainI3 τ y v))
      (mfderiv MainI3 MainI3 τ (τ y) (mfderiv MainI3 MainI3 τ y w)) = B.apply y v w
  rw [← hd1, ← hd2, hcomp]
  simp [mfderiv_id]

/-- Deck invariance of `pullbackSymmTensorCover A`. -/
theorem pullbackSymmTensorCover_deck_invariant
    {M : Type u} [TopologicalSpace M] [ChartedSpace MainE3 M] [IsManifold MainI3 (∞ : ℕ∞ω) M]
    [T2Space M] [CompactSpace M]
    (A : SymmTensor02Field MainI3 M) :
    pullbackSymmTensorDeck (pullbackSymmTensorCover A) = pullbackSymmTensorCover A := by
  apply SymmTensor02Field.ext_apply
  intro y v w
  rw [pullbackSymmTensorDeck_apply, pullbackSymmTensorCover_apply, pullbackSymmTensorCover_apply]
  set proj := orientationDoubleCoverProj M
  set deck := orientationDoubleCover_deck M
  have hcomp : proj ∘ deck = proj := funext (orientationDoubleCover_deck_projects M)
  have hv : mfderiv MainI3 MainI3 proj (deck y) (mfderiv MainI3 MainI3 deck y v) =
      mfderiv MainI3 MainI3 (proj ∘ deck) y v :=
    (mfderiv_comp_apply (x := y)
      ((orientationDoubleCoverProj_isLocalDiffeomorph M).contMDiff.mdifferentiableAt (by simp))
      ((orientationDoubleCover_deckDiffeomorph M).contMDiff.mdifferentiableAt (by simp)) v).symm
  have hw : mfderiv MainI3 MainI3 proj (deck y) (mfderiv MainI3 MainI3 deck y w) =
      mfderiv MainI3 MainI3 (proj ∘ deck) y w :=
    (mfderiv_comp_apply (x := y)
      ((orientationDoubleCoverProj_isLocalDiffeomorph M).contMDiff.mdifferentiableAt (by simp))
      ((orientationDoubleCover_deckDiffeomorph M).contMDiff.mdifferentiableAt (by simp)) w).symm
  change A.apply ((proj ∘ deck) y)
      (mfderiv MainI3 MainI3 proj (deck y) (mfderiv MainI3 MainI3 deck y v))
      (mfderiv MainI3 MainI3 proj (deck y) (mfderiv MainI3 MainI3 deck y w)) =
    A.apply (proj y) (mfderiv MainI3 MainI3 proj y v) (mfderiv MainI3 MainI3 proj y w)
  rw [hv, hw, hcomp]

/-- Deck-symmetrized symmetric `(0,2)`-tensor field on `OrientationDoubleCover M`. -/
def symmetrizeCoverTensor
    {M : Type u} [TopologicalSpace M] [ChartedSpace MainE3 M] [IsManifold MainI3 (∞ : ℕ∞ω) M]
    [T2Space M]
    (B : SymmTensor02Field MainI3 (OrientationDoubleCover M)) :
    SymmTensor02Field MainI3 (OrientationDoubleCover M) :=
  (1 / 2 : ℝ) • (B + pullbackSymmTensorDeck B)

theorem symmetrizeCoverTensor_deck_invariant
    {M : Type u} [TopologicalSpace M] [ChartedSpace MainE3 M] [IsManifold MainI3 (∞ : ℕ∞ω) M]
    [T2Space M]
    (B : SymmTensor02Field MainI3 (OrientationDoubleCover M)) :
    pullbackSymmTensorDeck (symmetrizeCoverTensor B) = symmetrizeCoverTensor B := by
  apply SymmTensor02Field.ext_apply
  intro y v w
  dsimp only [symmetrizeCoverTensor]
  rw [pullbackSymmTensorDeck_apply, SymmTensor02Field.apply_smul, SymmTensor02Field.apply_add,
    SymmTensor02Field.apply_smul, SymmTensor02Field.apply_add]
  have hlin : (pullbackSymmTensorDeck B).apply (orientationDoubleCover_deck M y)
      (mfderiv MainI3 MainI3 (orientationDoubleCover_deck M) y v)
      (mfderiv MainI3 MainI3 (orientationDoubleCover_deck M) y w) = B.apply y v w := by
    have hinv := congrArg (fun T : SymmTensor02Field MainI3 (OrientationDoubleCover M) =>
      T.apply y v w) (pullbackSymmTensorDeck_involutive B)
    simpa only [pullbackSymmTensorDeck_apply] using hinv
  rw [hlin, ← pullbackSymmTensorDeck_apply B y v w, add_comm]

/-- Linear equivalence `(EuclideanSpace ℝ (Fin 2) × ℝ) ≃L[ℝ] MainE3`. -/
def rp2CircleModelEquiv : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃L[ℝ] MainE3 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![p.1 0, p.1 1, p.2]
      map_add' := fun p q => by ext i; fin_cases i <;> simp
      map_smul' := fun c p => by ext i; fin_cases i <;> simp
      invFun := fun x => ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x 0, x 1], x 2)
      left_inv := fun p => by
        ext i
        · fin_cases i <;> simp
        · simp
      right_inv := fun x => by
        ext i
        fin_cases i <;> simp }

private local instance : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

section
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

private local instance sphereAntipodalQuotient_compactSpace :
    CompactSpace SphereAntipodalQuotient :=
  ⟨by
    rw [← SphereAntipodalQuotient.surjective_proj.range_eq]
    exact isCompact_range SphereAntipodalQuotient.continuous_proj⟩

private local instance sphereAntipodalQuotient_connectedSpace :
    ConnectedSpace SphereAntipodalQuotient :=
  letI : PreconnectedSpace SphereAntipodalQuotient :=
    ⟨by
      rw [← SphereAntipodalQuotient.surjective_proj.range_eq, ← Set.image_univ]
      exact isPreconnected_univ.image _ SphereAntipodalQuotient.continuous_proj.continuousOn⟩
  ⟨inferInstance⟩

/-- `StandardModelCopy` backing `RP2TimesCircle` (`ℝP² × S¹`) over `MainI3`. -/
def rp2CircleCopy :
    DifferentialGeometry.Geometry.Topology.StandardModelCopy
      (ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ))
      (SphereAntipodalQuotient × AddCircle (1 : ℝ)) MainE3 :=
  DifferentialGeometry.Geometry.Topology.standardModelCopy rp2CircleModelEquiv

/-- Concrete closed connected non-orientable smooth 3-manifold `ℝP² × S¹` modeled on `MainE3`. -/
abbrev RP2TimesCircle : Type := rp2CircleCopy.Q

instance RP2TimesCircle_compact : CompactSpace RP2TimesCircle :=
  rp2CircleCopy.compactSpace

instance RP2TimesCircle_connected : ConnectedSpace RP2TimesCircle := by
  have hne : Nonempty RP2TimesCircle :=
    ⟨rp2CircleCopy.equiv
      (SphereAntipodalQuotient.proj ⟨EuclideanSpace.single 0 1, by simp⟩, 0)⟩
  have hpre : PreconnectedSpace RP2TimesCircle :=
    ⟨by
      rw [← rp2CircleCopy.equiv.surjective.range_eq, ← Set.image_univ]
      exact isPreconnected_univ.image rp2CircleCopy.equiv
        rp2CircleCopy.equiv.continuous.continuousOn⟩
  exact ⟨hne⟩

/-- Proof that `RP2TimesCircle` (`ℝP² × S¹`) is non-orientable. -/
theorem RP2TimesCircle_nonorientable :
    IsEmpty (ManifoldOrientation MainI3 RP2TimesCircle 3) := by
  refine ⟨fun o => ?_⟩
  let q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → RP2TimesCircle :=
    fun p => rp2CircleCopy.equiv (SphereAntipodalQuotient.proj p.1, (p.2 : AddCircle (1 : ℝ)))
  have hq : IsLocalDiffeomorph (ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)) MainI3 (∞ : ℕ∞ω) q :=
    DifferentialGeometry.isLocalDiffeomorph_comp rp2CircleCopy.equiv.isLocalDiffeomorph
      (IsLocalDiffeomorph.prodMap SphereAntipodalQuotient.isLocalDiffeomorph_proj
        AddCircle.isLocalDiffeomorph_coe)
  have hantipodal : ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ,
      q (-p.1, p.2) = q p := by
    intro p
    dsimp [q]
    congr 2
    exact (SphereAntipodalQuotient.proj_eq_iff (-p.1) p.1).mpr (Or.inr (neg_neg p.1).symm)
  exact DifferentialGeometry.ProjectiveSpace.not_antipodal_product_localDiffeomorph
    (DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection.ofManifoldOrientation
      o)
    q hq hantipodal

end

end NonOrientableConcrete

/-- **Unconditional concrete reflected-chart witness test** (using no bridges):
on the concrete reflected quotient `CylinderDiagonalQuotient`, the quotient map `F_refl` is a
smooth immersion that satisfies `IsQuotientTubeEmbedding` for `.reflected` and is rejected for
`.product` and `.projective`; alongside `F_prod` and `F_proj`, all three cylinder types are
unconditionally separated. -/
theorem concrete_reflected_chart_model_test
    (X : CylinderExponents) {J c : ℝ} (hcJ : 0 < c * J ^ X.m) :
    (∀ s : ℝ, ContMDiff CylinderModel CylinderModel ∞ (F_refl s)) ∧
    (∀ (s : ℝ) (p : Cylinder),
      Function.Injective (mfderiv CylinderModel CylinderModel (F_refl s) p)) ∧
    IsQuotientTubeEmbedding X F_refl J c .reflected ∧
    ¬ IsQuotientTubeEmbedding X F_refl J c .product ∧
    ¬ IsQuotientTubeEmbedding X F_refl J c .projective ∧
    ((IsQuotientTubeEmbedding X F_prod J c .product ∧
      ¬ IsQuotientTubeEmbedding X F_prod J c .projective ∧
      ¬ IsQuotientTubeEmbedding X F_prod J c .reflected) ∧
    (IsQuotientTubeEmbedding X F_proj J c .projective ∧
      ¬ IsQuotientTubeEmbedding X F_proj J c .product ∧
      ¬ IsQuotientTubeEmbedding X F_proj J c .reflected) ∧
    (IsQuotientTubeEmbedding X F_refl J c .reflected ∧
      ¬ IsQuotientTubeEmbedding X F_refl J c .product ∧
      ¬ IsQuotientTubeEmbedding X F_refl J c .projective)) :=
  ⟨F_refl_smooth, F_refl_immersion, F_refl_isQuotientTubeEmbedding X J c,
    F_refl_not_product X hcJ, F_refl_not_projective X hcJ,
    three_cylinder_models_distinguished X hcJ⟩

/-- **Conditional non-orientable manifold test (`RP2TimesCircle` / `ℝP² × S¹`)**:
Directly verifies unconditionally that `RP2TimesCircle` is closed, connected, and non-orientable,
and verifies conditionally on `(hExcl, hFreeGraph, hReflPlane, hEarlyBridge)` (with table (e)'s
`hReflPlane : LemReflectedPlaneClassStatement` explicitly applied on the orientable double cover
`OrientationDoubleCover RP2TimesCircle`) that `thmFastMeagre_of_s20` proves
`IsMeagre (fastEndpointMetricSet ...)` on `RP2TimesCircle`. -/
theorem nonorientable_manifold_e2_gap_test
    (hExcl : PropFixedSourceExclusionStatement.{0})
    (hFreeGraph : LemFreeMaterialGraphStatement.{0})
    (hReflPlane : LemReflectedPlaneClassStatement.{0})
    (hEarlyBridge : ∀ (N : Type) [TopologicalSpace N] [ChartedSpace MainE3 N]
      [IsManifold MainI3 (∞ : ℕ∞ω) N] [CompactSpace N] [T2Space N] [ConnectedSpace N],
      EarlySeedBridge N) :
    (¬ Nonempty (ManifoldOrientation MainI3 RP2TimesCircle 3)) ∧
      (∀ (ECyl betaCyl EUnder : ℝ) (hbeta : 0 < betaCyl),
        let _ : IsManifold MainI3 1 RP2TimesCircle := IsManifold.of_le (I := MainI3)
          (M := RP2TimesCircle) (n := (∞ : ℕ∞ω)) (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
        let _ : MeasurableSpace RP2TimesCircle := borel RP2TimesCircle
        let _ : BorelSpace RP2TimesCircle := ⟨rfl⟩
        IsMeagre (fastEndpointMetricSet (M := RP2TimesCircle)
          ECyl betaCyl EUnder hbeta)) := by
  refine ⟨not_nonempty_iff.mpr RP2TimesCircle_nonorientable, ?_⟩
  intro ECyl betaCyl EUnder hbeta
  exact thmFastMeagre_of_s20 hExcl hFreeGraph hReflPlane hEarlyBridge
    RP2TimesCircle ECyl betaCyl EUnder hbeta

end GenericTypeI
