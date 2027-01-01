import Continuation.DiracChiralGraph.Iteration
import Continuation.DiracNativeCurvature.SmoothSquare
import Continuation.SpinCCompatibility.L2Compatibility

/-! Actual original smooth L2 chiral projections retain the norm and graph polynomial. -/
noncomputable section
open Bundle Set IndexTheory.Index
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology Matrix
namespace Smoothability.SpinSpinCCompatibility
open PositiveCliffordQuaternionic
attribute [local instance] NativeChiralCompatibility_local_1 NativeChiralCompatibility_local_2
  NativeChiralCompatibility_local_3 NativeChiralCompatibility_local_4
  NativeChiralCompatibility_local_5 NativeChiralCompatibility_local_6
  NativeChiralCompatibility_local_7 NativeChiralCompatibility_local_8
  NativeChiralCompatibility_local_9 NativeChiralCompatibility_local_10
  NativeChiralCompatibility_local_11 NativeChiralCompatibility_local_12
  NativeChiralCompatibility_local_13 NativeChiralCompatibility_local_14
  NativeChiralCompatibility_local_15
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S" => Fin 4 → ℂ
local notation "E₊" => Module.End.eigenspace (Matrix.toLin' chirality) (1 : ℂ)
local notation "E₋" => Module.End.eigenspace (Matrix.toLin' chirality) (-1 : ℂ)
variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [I.Boundaryless] (s : TangentSpinLift I M)
local notation "Cₛ" => spinCCocycle s.smoothFrameLiftCover
local notation "V₊" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.positiveCore Cₛ)
local notation "V₋" => VectorBundleCore.Fiber (Spin4.SpinCCocycle4.negativeCore Cₛ)

local notation "Aₛ" => spinCConnectionForms s.smoothFrameLiftCover

private local instance fullFiberNorm (x : M) : NormedAddCommGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup S)
private local instance fullFiberReal (x : M) : NormedSpace ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℝ S)
private local instance fullFiberFinite (x : M) : FiniteDimensional ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (FiniteDimensional ℝ S)

private local instance positiveFiberAdd (x : M) : IsTopologicalAddGroup (V₊ x) :=
  inferInstanceAs (IsTopologicalAddGroup Spin4.positiveSpinors)
private local instance negativeFiberAdd (x : M) : IsTopologicalAddGroup (V₋ x) :=
  inferInstanceAs (IsTopologicalAddGroup Spin4.negativeSpinors)
private local instance positiveFiberSMul (x : M) : ContinuousSMul ℝ (V₊ x) :=
  inferInstanceAs (ContinuousSMul ℝ Spin4.positiveSpinors)
private local instance negativeFiberSMul (x : M) : ContinuousSMul ℝ (V₋ x) :=
  inferInstanceAs (ContinuousSMul ℝ Spin4.negativeSpinors)

private local instance originalBorel : MeasurableSpace M := borel M
private local instance originalBorelSpace : BorelSpace M := ⟨rfl⟩

local notation "S₊" => Spin4.PositiveSmoothL2 Cₛ s.metric
local notation "S₋" => Spin4.NegativeSmoothL2 Cₛ s.metric
local notation "e₊" => Spin4.positiveSmoothEmbedding Cₛ s.metric
local notation "e₋" => Spin4.negativeSmoothEmbedding Cₛ s.metric


/-- The actual positive native projection with the original smooth L2 carriers. -/
def positiveNativeSmoothL2Projection : s.SmoothSpinorL2 →ₗ[ℂ] S₊ :=
  (positiveSmoothL2Equiv s).toLinearMap.comp s.nativePositiveSpinorProjection

omit [I.Boundaryless] in
/-- The smooth L2 map evaluates to the actual original fiber projection. -/
@[simp] theorem positiveNativeSmoothL2Projection_apply (ψ : s.SmoothSpinorL2) (x : M) :
    HermitianSectionL2.toSection I _ (positiveNativeSmoothL2Projection s ψ) x =
      positiveNativeSpinorProjection s x (s.toSpinorSection ψ x) := rfl

omit [I.Boundaryless] in
private theorem positive_projection_original_norm (ψ : s.SmoothSpinorL2) :
    ‖e₊ (positiveNativeSmoothL2Projection s ψ)‖ =
      ‖s.spinorL2Embedding (s.smoothSpinorL2Positive ψ)‖ := by
  change ‖e₊ (positiveSmoothSectionEquiv s
    (s.nativePositiveSpinorProjection (s.toSpinorSection ψ)))‖ = _
  rw [positiveL2Embedding_norm]
  change ‖(s.positiveSpinorL2Embedding
    (s.nativePositiveSpinorProjection (s.toSpinorSection ψ)) : s.SpinorL2)‖ = _
  rw [s.positiveSpinorL2Embedding_apply]
  rfl

omit [I.Boundaryless] in
/-- Projection into the actual positive L2 space contracts the original full-spinor L2 norm. -/
theorem norm_positiveNativeSmoothL2Projection_le (ψ : s.SmoothSpinorL2) :
    ‖e₊ (positiveNativeSmoothL2Projection s ψ)‖ ≤ ‖s.spinorL2Embedding ψ‖ := by
  rw [positive_projection_original_norm, s.spinorL2Embedding.norm_map,
    s.spinorL2Embedding.norm_map]
  exact (s.norm_smoothSpinorL2_chiral_le ψ).1

/-- The actual positive smooth graph polynomial is the projection of the full original forcing. -/
theorem positiveNativeSmoothL2Projection_graph (ψ Φ : s.SmoothSpinorL2)
    (hΦ : ∀ x,
      let L := fun σ y => rawBundleConnLap s.metric s.spinConnection σ y -
        s.spinCurvatureEndomorphism y (σ y)
      s.toSpinorSection Φ x = s.toSpinorSection ψ x -
        (2 : ℝ) • L (s.toSpinorSection ψ) x + L (L (s.toSpinorSection ψ)) x) :
    positiveNativeSmoothL2Projection s Φ =
      positiveNativeSmoothL2Projection s ψ -
        (2 : ℂ) • positiveSmoothConnectionLaplace s (positiveNativeSmoothL2Projection s ψ) +
      positiveSmoothConnectionLaplace s
        (positiveSmoothConnectionLaplace s (positiveNativeSmoothL2Projection s ψ)) := by
  apply ContMDiffSection.ext
  intro x
  have h := positiveNativeConnectionLaplace_graph_projection s
    (s.toSpinorSection ψ) (s.toSpinorSection ψ).contMDiff x
  dsimp only at h
  change positiveNativeSpinorProjection s x (s.toSpinorSection Φ x) = _
  rw [hΦ x]
  have hp : (HermitianSectionL2.toSection I _
      (positiveNativeSmoothL2Projection s ψ) : ∀ y, V₊ y) =
      (fun y => positiveNativeSpinorProjection s y (s.toSpinorSection ψ y)) := by
    funext y
    exact positiveNativeSmoothL2Projection_apply s ψ y
  have hL : (HermitianSectionL2.toSection I _
      (positiveSmoothConnectionLaplace s (positiveNativeSmoothL2Projection s ψ)) : ∀ y, V₊ y) =
      (fun y => rawBundleConnLap s.metric (Aₛ).positiveCovariantDerivative
        (fun z => positiveNativeSpinorProjection s z (s.toSpinorSection ψ z)) y -
        positiveNativeCurvatureEndomorphism s y
          (positiveNativeSpinorProjection s y (s.toSpinorSection ψ y))) := by
    funext y
    rw [positiveSmoothConnectionLaplace_apply, hp]
  convert h using 1
  simp only [ofNat_smul_eq_nsmul, two_nsmul]
  change HermitianSectionL2.toSection I _ (positiveNativeSmoothL2Projection s ψ) x -
      (HermitianSectionL2.toSection I _
        (positiveSmoothConnectionLaplace s (positiveNativeSmoothL2Projection s ψ)) x +
       HermitianSectionL2.toSection I _
        (positiveSmoothConnectionLaplace s (positiveNativeSmoothL2Projection s ψ)) x) +
      HermitianSectionL2.toSection I _ (positiveSmoothConnectionLaplace s
        (positiveSmoothConnectionLaplace s (positiveNativeSmoothL2Projection s ψ))) x = _
  simp only [positiveSmoothConnectionLaplace_apply, positiveNativeSmoothL2Projection_apply]
  rw [hp, hL]


/-- The actual negative native projection with the original smooth L2 carriers. -/
def negativeNativeSmoothL2Projection : s.SmoothSpinorL2 →ₗ[ℂ] S₋ :=
  (negativeSmoothL2Equiv s).toLinearMap.comp s.nativeNegativeSpinorProjection

omit [I.Boundaryless] in
/-- The smooth L2 map evaluates to the actual original fiber projection. -/
@[simp] theorem negativeNativeSmoothL2Projection_apply (ψ : s.SmoothSpinorL2) (x : M) :
    HermitianSectionL2.toSection I _ (negativeNativeSmoothL2Projection s ψ) x =
      negativeNativeSpinorProjection s x (s.toSpinorSection ψ x) := rfl

omit [I.Boundaryless] in
private theorem negative_projection_original_norm (ψ : s.SmoothSpinorL2) :
    ‖e₋ (negativeNativeSmoothL2Projection s ψ)‖ =
      ‖s.spinorL2Embedding (s.smoothSpinorL2Negative ψ)‖ := by
  change ‖e₋ (negativeSmoothSectionEquiv s
    (s.nativeNegativeSpinorProjection (s.toSpinorSection ψ)))‖ = _
  rw [negativeL2Embedding_norm]
  change ‖(s.negativeSpinorL2Embedding
    (s.nativeNegativeSpinorProjection (s.toSpinorSection ψ)) : s.SpinorL2)‖ = _
  rw [s.negativeSpinorL2Embedding_apply]
  rfl

omit [I.Boundaryless] in
/-- Projection into the actual negative L2 space contracts the original full-spinor L2 norm. -/
theorem norm_negativeNativeSmoothL2Projection_le (ψ : s.SmoothSpinorL2) :
    ‖e₋ (negativeNativeSmoothL2Projection s ψ)‖ ≤ ‖s.spinorL2Embedding ψ‖ := by
  rw [negative_projection_original_norm, s.spinorL2Embedding.norm_map,
    s.spinorL2Embedding.norm_map]
  exact (s.norm_smoothSpinorL2_chiral_le ψ).2

/-- The actual negative smooth graph polynomial is the projection of the full original forcing. -/
theorem negativeNativeSmoothL2Projection_graph (ψ Φ : s.SmoothSpinorL2)
    (hΦ : ∀ x,
      let L := fun σ y => rawBundleConnLap s.metric s.spinConnection σ y -
        s.spinCurvatureEndomorphism y (σ y)
      s.toSpinorSection Φ x = s.toSpinorSection ψ x -
        (2 : ℝ) • L (s.toSpinorSection ψ) x + L (L (s.toSpinorSection ψ)) x) :
    negativeNativeSmoothL2Projection s Φ =
      negativeNativeSmoothL2Projection s ψ -
        (2 : ℂ) • negativeSmoothConnectionLaplace s (negativeNativeSmoothL2Projection s ψ) +
      negativeSmoothConnectionLaplace s
        (negativeSmoothConnectionLaplace s (negativeNativeSmoothL2Projection s ψ)) := by
  apply ContMDiffSection.ext
  intro x
  have h := negativeNativeConnectionLaplace_graph_projection s
    (s.toSpinorSection ψ) (s.toSpinorSection ψ).contMDiff x
  dsimp only at h
  change negativeNativeSpinorProjection s x (s.toSpinorSection Φ x) = _
  rw [hΦ x]
  have hp : (HermitianSectionL2.toSection I _
      (negativeNativeSmoothL2Projection s ψ) : ∀ y, V₋ y) =
      (fun y => negativeNativeSpinorProjection s y (s.toSpinorSection ψ y)) := by
    funext y
    exact negativeNativeSmoothL2Projection_apply s ψ y
  have hL : (HermitianSectionL2.toSection I _
      (negativeSmoothConnectionLaplace s (negativeNativeSmoothL2Projection s ψ)) : ∀ y, V₋ y) =
      (fun y => rawBundleConnLap s.metric (Aₛ).negativeCovariantDerivative
        (fun z => negativeNativeSpinorProjection s z (s.toSpinorSection ψ z)) y -
        negativeNativeCurvatureEndomorphism s y
          (negativeNativeSpinorProjection s y (s.toSpinorSection ψ y))) := by
    funext y
    rw [negativeSmoothConnectionLaplace_apply, hp]
  convert h using 1
  simp only [ofNat_smul_eq_nsmul, two_nsmul]
  change HermitianSectionL2.toSection I _ (negativeNativeSmoothL2Projection s ψ) x -
      (HermitianSectionL2.toSection I _
        (negativeSmoothConnectionLaplace s (negativeNativeSmoothL2Projection s ψ)) x +
       HermitianSectionL2.toSection I _
        (negativeSmoothConnectionLaplace s (negativeNativeSmoothL2Projection s ψ)) x) +
      HermitianSectionL2.toSection I _ (negativeSmoothConnectionLaplace s
        (negativeSmoothConnectionLaplace s (negativeNativeSmoothL2Projection s ψ))) x = _
  simp only [negativeSmoothConnectionLaplace_apply, negativeNativeSmoothL2Projection_apply]
  rw [hp, hL]

end Smoothability.SpinSpinCCompatibility
