/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.DiffeomorphNaturality
import RicciFlow.Geometry.Metric.Family.ModelChange
import RicciFlow.Geometry.Metric.Family.NormalDensity

/-! # Genuine Euclidean normal coordinates on an arbitrary original normed model -/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open RicciFlow.Geometry.Metric
namespace RicciFlow.Geometry.Exponential
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance (e : E ≃L[ℝ] F) : (I.transContinuousLinearEquiv e).Boundaryless :=
  boundaryless_modelChange e

/-- The actual exponential in the changed model is the original exponential
of the genuine inverse-identity tangent map. The original norm is retained. -/
theorem expMap_modelChange (e : E ≃L[ℝ] F) (g : SmoothRiemannianMetric I M)
    (y : M) (v : TangentSpace (I.transContinuousLinearEquiv e) y) :
    expMap (modelChangeMetric e g) y v =
      expMap g y (mfderiv (I.transContinuousLinearEquiv e) I
        (e.toTransContinuousLinearEquiv (n := ∞) I M).symm y v) := by
  let : NeZero (Module.finrank ℝ F) := ⟨by
    rw [← e.toLinearEquiv.finrank_eq]
    exact NeZero.ne _⟩
  exact expMap_pullbackMetricCross g (e.toTransContinuousLinearEquiv (n := ∞) I M).symm y v

/-- The actual Euclidean frame vectors, expressed in the original tangent bundle. -/
def originalNormalFrame (e : E ≃L[ℝ] F)
    (f : Fin (Module.finrank ℝ F) → ∀ p : ℝ × M,
      TangentSpace (I.transContinuousLinearEquiv e) p.2)
    (i : Fin (Module.finrank ℝ F)) (p : ℝ × M) : TangentSpace I p.2 :=
  mfderiv (I.transContinuousLinearEquiv e) I
    (e.toTransContinuousLinearEquiv (n := ∞) I M).symm p.2 (f i p)

/-- Actual normal coordinates use a Euclidean vector variable independently
of the norm on the original manifold model. -/
def originalNormalMap (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (f : Fin (Module.finrank ℝ F) → ∀ p : ℝ × M, TangentSpace I p.2)
    (g : ℝ → SmoothRiemannianMetric I M) (p : ℝ × M) (v : F) : M :=
  expMap (g p.1) p.2 (∑ i, ⟪b i, v⟫_ℝ • f i p)

/-- The transported normal map is exactly the original exponential, globally
as a function of its Euclidean vector. -/
theorem originalNormalMap_modelChange (e : E ≃L[ℝ] F)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (f : Fin (Module.finrank ℝ F) → ∀ p : ℝ × M,
      TangentSpace (I.transContinuousLinearEquiv e) p.2)
    (g : ℝ → SmoothRiemannianMetric I M) (p : ℝ × M) :
    originalNormalMap b (originalNormalFrame e f) g p =
      fun v => expMap (modelChangeMetric e (g p.1)) p.2 (orthonormalFrameVector b f p v) := by
  funext v
  rw [expMap_modelChange]
  simp only [originalNormalMap, originalNormalFrame, orthonormalFrameVector, map_sum, map_smul]
  rfl

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [CompactSpace M] in
/-- The actual pulled-back frame is orthonormal for the original metric. -/
theorem originalNormalFrame_inner (e : E ≃L[ℝ] F)
    (f : Fin (Module.finrank ℝ F) → ∀ p : ℝ × M,
      TangentSpace (I.transContinuousLinearEquiv e) p.2)
    (g : ℝ → SmoothRiemannianMetric I M) (p : ℝ × M) (i j : Fin (Module.finrank ℝ F)) :
    (g p.1).inner p.2 (originalNormalFrame e f i p) (originalNormalFrame e f j p) =
      (modelChangeMetric e (g p.1)).inner p.2 (f i p) (f j p) :=
  (Diffeomorph.pullbackMetricCross_inner (g p.1)
    (e.toTransContinuousLinearEquiv (n := ∞) I M).symm p.2 (f i p) (f j p)).symm

/-- The actual Euclidean Gram determinant of the original normal map. -/
def originalNormalDensity (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (f : Fin (Module.finrank ℝ F) → ∀ p : ℝ × M, TangentSpace I p.2)
    (g : ℝ → SmoothRiemannianMetric I M) (p : ℝ × M) (v : F) : ℝ :=
  Real.sqrt (Matrix.of fun i j =>
    (g p.1).inner (originalNormalMap b f g p v)
      (mfderiv 𝓘(ℝ, F) I (originalNormalMap b f g p) v (b i))
      (mfderiv 𝓘(ℝ, F) I (originalNormalMap b f g p) v (b j))).det

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [FiniteDimensional ℝ F]
  [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- Smoothness of the actual orthonormal frame is preserved on the original
base manifold, including its original model topology. -/
theorem originalNormalFrame_contMDiffOn (e : E ≃L[ℝ] F)
    (f : Fin (Module.finrank ℝ F) → ∀ p : ℝ × M,
      TangentSpace (I.transContinuousLinearEquiv e) p.2) {U : Set (ℝ × M)}
    (hf : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod (I.transContinuousLinearEquiv e))
      (I.transContinuousLinearEquiv e).tangent ∞
      (fun p => (⟨p.2, f i p⟩ : TangentBundle (I.transContinuousLinearEquiv e) M)) U) :
    ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p => (⟨p.2, originalNormalFrame e f i p⟩ : TangentBundle I M)) U := by
  let Φ := e.toTransContinuousLinearEquiv (n := ∞) I M
  have hp : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod (I.transContinuousLinearEquiv e)) ∞
      (fun p : ℝ × M => (p.1, Φ p.2)) :=
    contMDiff_fst.prodMk (Φ.contMDiff.comp contMDiff_snd)
  intro i
  have hh := (hf i).comp hp.contMDiffOn (fun _ hx => hx)
  exact (Φ.symm.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp_contMDiffOn hh

/-- The original exponential normal map has joint smoothness in time, pole
and Euclidean vector, without an inner-product hypothesis on the original model. -/
theorem originalNormalMap_contMDiffOn (e : E ≃L[ℝ] F)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (f : Fin (Module.finrank ℝ F) → ∀ p : ℝ × M,
      TangentSpace (I.transContinuousLinearEquiv e) p.2)
    (g : ℝ → SmoothRiemannianMetric I M) {U : Set (ℝ × M)} {r : ℝ}
    (hY : ContMDiffOn
      ((𝓘(ℝ, ℝ).prod (I.transContinuousLinearEquiv e)).prod 𝓘(ℝ, F))
      (I.transContinuousLinearEquiv e) ∞
      (fun q : (ℝ × M) × F => expMap (modelChangeMetric e (g q.1.1)) q.1.2
        (orthonormalFrameVector b f q.1 q.2)) (U ×ˢ Metric.ball 0 r)) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F)) I ∞
      (fun q : (ℝ × M) × F => originalNormalMap b (originalNormalFrame e f) g q.1 q.2)
      (U ×ˢ Metric.ball 0 r) := by
  let Φ := e.toTransContinuousLinearEquiv (n := ∞) I M
  have hp : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod (I.transContinuousLinearEquiv e)) ∞
      (fun p : ℝ × M => (p.1, Φ p.2)) :=
    contMDiff_fst.prodMk (Φ.contMDiff.comp contMDiff_snd)
  have hP : ContMDiff ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F))
      ((𝓘(ℝ, ℝ).prod (I.transContinuousLinearEquiv e)).prod 𝓘(ℝ, F)) ∞
      (fun q : (ℝ × M) × F => ((q.1.1, Φ q.1.2), q.2)) :=
    (hp.comp contMDiff_fst).prodMk contMDiff_snd
  have hc := Φ.symm.contMDiff.comp_contMDiffOn
    (hY.comp hP.contMDiffOn (fun _ hx => hx))
  apply hc.congr
  intro q _
  exact congrFun (originalNormalMap_modelChange e b f g q.1) q.2

/-- The Euclidean Gram density is exactly preserved by the genuine model
transport, wherever the actual normal map is differentiable. -/
theorem originalNormalDensity_modelChange (e : E ≃L[ℝ] F)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (f : Fin (Module.finrank ℝ F) → ∀ p : ℝ × M,
      TangentSpace (I.transContinuousLinearEquiv e) p.2)
    (g : ℝ → SmoothRiemannianMetric I M) (p : ℝ × M) (v : F)
    (hY : MDifferentiableAt 𝓘(ℝ, F) (I.transContinuousLinearEquiv e)
      (fun w => expMap (modelChangeMetric e (g p.1)) p.2 (orthonormalFrameVector b f p w)) v) :
    originalNormalDensity b (originalNormalFrame e f) g p v =
      normalCoordinateDensity b f (fun t => modelChangeMetric e (g t)) p v := by
  let Φ := e.toTransContinuousLinearEquiv (n := ∞) I M
  let Y := fun w => expMap (modelChangeMetric e (g p.1)) p.2 (orthonormalFrameVector b f p w)
  have hc := mfderiv_comp v (Φ.symm.contMDiff.mdifferentiable (by simp) (Y v)) hY
  have he : (Φ.symm : M → M) ∘ Y = Y := rfl
  rw [he] at hc
  unfold originalNormalDensity
  rw [originalNormalMap_modelChange]
  unfold normalCoordinateDensity
  congr 2
  ext i j
  dsimp only [Matrix.of_apply]
  change (g p.1).inner (Y v) (mfderiv 𝓘(ℝ, F) I Y v (b i))
      (mfderiv 𝓘(ℝ, F) I Y v (b j)) =
    (Diffeomorph.pullbackMetricCross (g p.1) Φ.symm).inner (Y v)
      (mfderiv 𝓘(ℝ, F) (I.transContinuousLinearEquiv e) Y v (b i))
      (mfderiv 𝓘(ℝ, F) (I.transContinuousLinearEquiv e) Y v (b j))
  rw [Diffeomorph.pullbackMetricCross_inner]
  erw [hc]
  rfl

/-- The exact density comparison holds throughout the common open normal
domain, as a consequence of joint smoothness of the actual normal map. -/
theorem originalNormalDensity_eqOn_modelChange (e : E ≃L[ℝ] F)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (f : Fin (Module.finrank ℝ F) → ∀ p : ℝ × M,
      TangentSpace (I.transContinuousLinearEquiv e) p.2)
    (g : ℝ → SmoothRiemannianMetric I M) {U : Set (ℝ × M)} {r : ℝ}
    (hU : IsOpen U)
    (hY : ContMDiffOn
      ((𝓘(ℝ, ℝ).prod (I.transContinuousLinearEquiv e)).prod 𝓘(ℝ, F))
      (I.transContinuousLinearEquiv e) ∞
      (fun q : (ℝ × M) × F => expMap (modelChangeMetric e (g q.1.1)) q.1.2
        (orthonormalFrameVector b f q.1 q.2)) (U ×ˢ Metric.ball 0 r)) :
    EqOn (fun q : (ℝ × M) × F => originalNormalDensity b (originalNormalFrame e f) g q.1 q.2)
      (fun q : (ℝ × M) × F =>
        normalCoordinateDensity b f (fun t => modelChangeMetric e (g t)) q.1 q.2)
      (U ×ˢ Metric.ball 0 r) := by
  intro q hq
  apply originalNormalDensity_modelChange
  have hs : ContMDiffAt 𝓘(ℝ, F)
      ((𝓘(ℝ, ℝ).prod (I.transContinuousLinearEquiv e)).prod 𝓘(ℝ, F)) ∞
      (fun v : F => (q.1, v)) q.2 := contMDiffAt_const.prodMk contMDiffAt_id
  exact ((hY.contMDiffAt ((hU.prod Metric.isOpen_ball).mem_nhds hq)).comp q.2 hs).mdifferentiableAt
    (by simp)

/-- Joint smoothness of the actual original Gram density, with all three
variables measured in the original manifold model and the fixed Euclidean source. -/
theorem originalNormalDensity_contMDiffOn (e : E ≃L[ℝ] F)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (f : Fin (Module.finrank ℝ F) → ∀ p : ℝ × M,
      TangentSpace (I.transContinuousLinearEquiv e) p.2)
    (g : ℝ → SmoothRiemannianMetric I M) {U : Set (ℝ × M)} {r : ℝ}
    (hU : IsOpen U)
    (hY : ContMDiffOn
      ((𝓘(ℝ, ℝ).prod (I.transContinuousLinearEquiv e)).prod 𝓘(ℝ, F))
      (I.transContinuousLinearEquiv e) ∞
      (fun q : (ℝ × M) × F => expMap (modelChangeMetric e (g q.1.1)) q.1.2
        (orthonormalFrameVector b f q.1 q.2)) (U ×ˢ Metric.ball 0 r))
    (hD : ContMDiffOn
      ((𝓘(ℝ, ℝ).prod (I.transContinuousLinearEquiv e)).prod 𝓘(ℝ, F)) 𝓘(ℝ, ℝ) ∞
      (fun q : (ℝ × M) × F =>
        normalCoordinateDensity b f (fun t => modelChangeMetric e (g t)) q.1 q.2)
      (U ×ˢ Metric.ball 0 r)) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F)) 𝓘(ℝ, ℝ) ∞
      (fun q : (ℝ × M) × F => originalNormalDensity b (originalNormalFrame e f) g q.1 q.2)
      (U ×ˢ Metric.ball 0 r) := by
  let Φ := e.toTransContinuousLinearEquiv (n := ∞) I M
  have hp : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod (I.transContinuousLinearEquiv e)) ∞
      (fun p : ℝ × M => (p.1, Φ p.2)) :=
    contMDiff_fst.prodMk (Φ.contMDiff.comp contMDiff_snd)
  have hP : ContMDiff ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F))
      ((𝓘(ℝ, ℝ).prod (I.transContinuousLinearEquiv e)).prod 𝓘(ℝ, F)) ∞
      (fun q : (ℝ × M) × F => ((q.1.1, Φ q.1.2), q.2)) :=
    (hp.comp contMDiff_fst).prodMk contMDiff_snd
  exact (hD.comp hP.contMDiffOn (fun _ hx => hx)).congr
    (originalNormalDensity_eqOn_modelChange e b f g hU hY)

end RicciFlow.Geometry.Exponential
