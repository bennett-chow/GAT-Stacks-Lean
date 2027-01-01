/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.VectorGreen
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.TestL2

/-! # The weighted vector Laplacian on compactly supported test sections -/

noncomputable section
open Bundle Filter Set Manifold MeasureTheory
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.DeTurck DifferentialGeometry.PDE.RicciFlow.Pullback
open DifferentialGeometry.TensorLieDeriv

namespace BryantBlueprint

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] [SigmaCompactSpace M]
local notation "Vec" => Cₛ^∞⟮I₄; Euc 4, (TangentSpace I₄ : M → Type _)⟯
local notation "μ" => riemannianVolumeMeasure I₄ M
variable (g : SmoothRiemannianMetric I₄ M) (p : C^∞⟮I₄, M; ℝ⟯)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A smooth realization of the weighted vector Laplacian. -/
def weightedVectorLaplacianSection (V : Vec) : Vec :=
  let α := metricDualOneForm g V
  sharpOneForm g (roughLap0SField g α - partialEval0SField (metricNabla0S g α) (gradG g p))

omit [SigmaCompactSpace M] in
theorem weightedVectorLaplacianSection_apply (V : Vec) (x : M) :
    weightedVectorLaplacianSection g p V x = weightedVectorLaplacian g p V x := by
  apply SmoothRiemannianMetric.eq_of_inner_eq g
  intro v
  rw [weightedVectorLaplacianSection, sharpOneForm_inner,
    ← weightedRoughLaplacian_metricDualOneForm]
  rfl

omit [SigmaCompactSpace M] [T3Space M] in
private theorem cov_zero_of_eventually_zero (U : Vec) (x : M)
    (he : ∀ᶠ y in 𝓝 x, U y = (0 : TangentSpace I₄ y)) :
    (LeviCivita g) U x = 0 :=
  ((LeviCivita g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq U.mdifferentiableAt
    ((0 : Vec).mdifferentiableAt (x := x)) Filter.univ_mem he).trans
    (congrFun (LeviCivita g).zero x)

omit [SigmaCompactSpace M] in
theorem weightedVectorLaplacianSection_zero (V : Vec) {x : M}
    (he : ∀ᶠ y in 𝓝 x, V y = (0 : TangentSpace I₄ y)) :
    weightedVectorLaplacianSection g p V x = 0 := by
  let B (i : Fin (Module.finrank ℝ (Euc 4))) : Vec :=
    ⟨smoothOrthoFrame g x i, smoothOrthoFrame_isSmooth g x i⟩
  have hd : ∀ᶠ y in 𝓝 x, (LeviCivita g) V y = 0 :=
    he.eventually_nhds.mono fun y hy => cov_zero_of_eventually_zero g V y hy
  have h2 (i) : (LeviCivita g) (smoothNablaAlong g (B i) V) x = 0 := by
    apply cov_zero_of_eventually_zero
    filter_upwards [hd] with y hy
    change (LeviCivita g) V y (B i y) = 0
    rw [hy, zero_apply]
  rw [weightedVectorLaplacianSection_apply, weightedVectorLaplacian, connLaplacianVector,
    localConnLapVector, hd.self_of_nhds]
  simp only [zero_apply, sub_zero]
  apply Finset.sum_eq_zero
  intro i _
  change (LeviCivita g) (smoothNablaAlong g (B i) V) x (B i x) = 0
  rw [h2, zero_apply]

omit [SigmaCompactSpace M] in
/-- The local operator preserves the test space on every open set, and even on
every arbitrary set in which the original field has compact support. -/
def dirichletTestLaplacian {Ω : Set M} (V : dirichletTestFields Ω) : dirichletTestFields Ω :=
  ⟨weightedVectorLaplacianSection g p V.val, by
    obtain ⟨K, hK, hKO, hV⟩ := V.property
    exact ⟨K, hK, hKO, fun x hx => weightedVectorLaplacianSection_zero g p _
      (Filter.eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hx) (fun y hy => hV y hy))⟩⟩

/-- The Hilbert-space equality expressing the weighted Green formula for two tests. -/
theorem valueL2_testLaplacian {Ω : Set M} (F : MeasurableTangentFrame g)
    (U V : dirichletTestFields Ω) :
    inner ℝ (F.valueL2 p U) (F.valueL2 p (dirichletTestLaplacian g (-p) V)) =
      -inner ℝ (F.derivL2 p U) (F.derivL2 p V) := by
  have H := integral_weightedVectorLaplacian_add_pairing g (-p) U.val V.val
    (dirichletTestFields_hasCompactSupport U)
  let e := fun x => Real.exp (p x)
  let T := dirichletTestLaplacian g (-p) V
  have hV := dirichletTestFields_hasCompactSupport V
  have hT (x : M) : T.val x = weightedVectorLaplacian g (-p) V.val x :=
    weightedVectorLaplacianSection_apply g _ _ x
  have hEq (x : M) : Real.exp (-(-p) x) * (g.inner x (weightedVectorLaplacian g (-p) V.val x)
      (U.val x) + vectorDerivativePairing g V.val U.val x) =
      e x * g.inner x (U.val x) (T.val x) + e x * vectorDerivativePairing g V.val U.val x := by
    rw [hT, g.symm x (U.val x)]
    change Real.exp (- -p x) * _ = _
    simp only [neg_neg, e, mul_add]
  have hI₁ : Integrable (fun x => e x * g.inner x (U.val x) (T.val x)) (μ g) :=
    weighted_pairing_integrable g p U.val T.val (dirichletTestFields_hasCompactSupport T)
  have hI₂ : Integrable (fun x => e x * vectorDerivativePairing g V.val U.val x) (μ g) :=
    integrable_mul_vectorDerivativePairing g (Real.continuous_exp.comp p.contMDiff.continuous)
      V.val U.val hV
  rw [integral_congr_ae (.of_forall hEq), integral_add hI₁ hI₂] at H
  rw [real_inner_comm (F.derivL2 p V) (F.derivL2 p U), F.inner_derivL2, F.inner_valueL2]
  change _ = -∫ x, e x * vectorDerivativePairing g V.val U.val x ∂μ g
  exact eq_neg_of_add_eq_zero_left H

end BryantBlueprint
