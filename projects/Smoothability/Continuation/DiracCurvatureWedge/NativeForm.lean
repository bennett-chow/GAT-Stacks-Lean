import Continuation.DiracCurvatureSymbol.NativeTangent
import Continuation.DiracCurvatureWedge.PairedWedge
import TauCeti.Analysis.Normed.Module.Trace
import TauCeti.LinearAlgebra.BilinearForm.Multilinear

/-! The genuine two-form and traced wedge of the original tangent curvature. -/
noncomputable section
open Bundle
open scoped Manifold ContDiff Matrix
namespace Smoothability.TangentSpinLift
private def ofBilinear {E W : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    [IsTopologicalAddGroup W] [ContinuousSMul ℝ W]
    (B : E →L[ℝ] E →L[ℝ] W) (hB : LinearMap.IsAlt B.toLinearMap₁₂)
    (hcont : Continuous (fun q : E × E => B q.1 q.2)) : E [⋀^Fin 2]→L[ℝ] W :=
  { hB.toAlternatingMap with
    cont := by
      change Continuous (fun v : Fin 2 → E => B (v 0) (v 1))
      have hp : Continuous (fun v : Fin 2 → E => (v 0, v 1)) :=
        (continuous_apply 0).prodMk (continuous_apply 1)
      exact hcont.comp hp }

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] (s : TangentSpinLift I M)
private local instance smoothTangentConnection :
    CovariantDerivative.ContMDiffCovariantDerivative s.tangentMetricConnection ∞ :=
  s.tangentMetricConnection_contMDiff

private def curvatureBilinear (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ]
      (TangentSpace I x →L[ℝ] TangentSpace I x) := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  let V := TangentSpace I x
  let End := V →L[ℝ] V
  let L : V →ₗ[ℝ] V →ₗ[ℝ] End := LinearMap.mk₂ ℝ
    (fun u v => (s.tangentMetricConnection.curvatureTensor x u v).toContinuousLinearMap)
    (by intro u v w; ext z; simp only [map_add,
      LinearMap.add_apply])
    (by intro a u v; ext z; simp only [map_smul,
      LinearMap.smul_apply])
    (by intro u v w; ext z; simp only [map_add])
    (by intro a u v; ext z; simp only [map_smul])
  let e : (V →ₗ[ℝ] End) ≃ₗ[ℝ] (V →L[ℝ] End) := LinearMap.toContinuousLinearMap
  exact (e.toLinearMap.comp L).toContinuousLinearMap

private theorem curvatureBilinear_continuous (x : M) :
    Continuous (fun q : TangentSpace I x × TangentSpace I x =>
      curvatureBilinear s x q.1 q.2) := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  exact ContinuousLinearMap.continuous₂ (𝕜 := ℝ) (E := TangentSpace I x)
    (F := TangentSpace I x) (G := TangentSpace I x →L[ℝ] TangentSpace I x)
    (curvatureBilinear s x)

private theorem curvatureBilinear_isAlt (x : M) :
    LinearMap.IsAlt (curvatureBilinear s x).toLinearMap₁₂ := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  intro v
  ext w
  change s.tangentMetricConnection.curvatureTensor x v v w = 0
  rw [s.tangentMetricConnection.curvatureTensor_self, LinearMap.zero_apply]

/-- The original tangent Levi-Civita curvature, bundled as an endomorphism-valued
continuous alternating two-form on the original tangent space. -/
def tangentCurvatureTwoForm (x : M) :
    TangentSpace I x [⋀^Fin 2]→L[ℝ] (TangentSpace I x →L[ℝ] TangentSpace I x) :=
  ofBilinear (curvatureBilinear s x) (curvatureBilinear_isAlt s x)
    (curvatureBilinear_continuous s x)

/-- The bundled two-form evaluates to the independently defined original curvature tensor. -/
theorem tangentCurvatureTwoForm_apply (x : M)
    (v : Fin 2 → TangentSpace I x) (w : TangentSpace I x) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    s.tangentCurvatureTwoForm x v w = s.tangentMetricConnection.curvatureTensor x (v 0) (v 1) w :=
  rfl

private def tracePairing (x : M) :
    (TangentSpace I x →L[ℝ] TangentSpace I x) →L[ℝ]
      (TangentSpace I x →L[ℝ] TangentSpace I x) →L[ℝ] ℝ := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  let V := TangentSpace I x
  let End := V →L[ℝ] V
  exact (ContinuousLinearMap.compL ℝ End End ℝ (TauCeti.traceCLM ℝ V)).comp
    (ContinuousLinearMap.compL ℝ V V V)

omit [T2Space M] in
private theorem tracePairing_continuous (x : M) :
    Continuous (Function.uncurry fun a b => tracePairing s x a b) := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  exact ContinuousLinearMap.continuous₂ (𝕜 := ℝ)
    (E := TangentSpace I x →L[ℝ] TangentSpace I x)
    (F := TangentSpace I x →L[ℝ] TangentSpace I x) (G := ℝ) (tracePairing s x)

/-- The trace of the genuine wedge of the original tangent curvature with itself.
The paired wedge uses its established determinant normalization. -/
def tangentCurvatureTraceFourForm (x : M) : TangentSpace I x [⋀^Fin 4]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.pairedWedge (tracePairing s x) (tracePairing_continuous s x)
    (s.tangentCurvatureTwoForm x) (s.tangentCurvatureTwoForm x)

/-- Evaluation of the original curvature trace four-form in any four tangent vectors
uses the actual curvature tensor and the exact one-quarter determinant coefficient. -/
theorem tangentCurvatureTraceFourForm_apply (x : M) (v : Fin 4 → TangentSpace I x) :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    s.tangentCurvatureTraceFourForm x v =
      (1 / 4 : ℝ) * ∑ k : Fin 4, ∑ l : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
        LinearMap.trace ℝ (TangentSpace I x)
          ((s.tangentMetricConnection.curvatureTensor x (v i) (v j)).comp
            (s.tangentMetricConnection.curvatureTensor x (v k) (v l))) *
          Matrix.det ![Pi.single i 1, Pi.single j 1, Pi.single k 1, Pi.single l 1] := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  rw [tangentCurvatureTraceFourForm, ContinuousAlternatingMap.pairedWedge_apply_two_two]
  apply congrArg ((1 / 4 : ℝ) * ·)
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change _ * LinearMap.trace ℝ (TangentSpace I x)
    ((s.tangentMetricConnection.curvatureTensor x (v i) (v j)).comp
      (s.tangentMetricConnection.curvatureTensor x (v k) (v l))) = _
  exact mul_comm _ _

end Smoothability.TangentSpinLift
