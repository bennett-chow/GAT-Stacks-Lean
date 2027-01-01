/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.CompactFrameForcing

/-! # Local coordinate formula for arbitrary smooth compact fields -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry CovariantDerivative
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.Spectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal BigOperators
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The same frame coefficients represent native forcing on every smooth compact field. -/
def localFrameForcingContract (g : SmoothRiemannianMetric I M)
    (Γ A : compactlySupportedSmoothTangentSections (I := I) (M := M)) {n : ℕ}
    (V : Fin n → compactlySupportedSmoothTangentSections (I := I) (M := M))
    (ξ : Fin n → C^∞⟮I, M; ℝ⟯) (W : Set M) : Prop :=
  ∃ hF : compactFrameForcingContract g Γ A V ξ W,
    let a := hF.choose
    let b := hF.choose_spec.choose
    let F := (compact_vector_first_order_forcing g Γ A).choose_spec.2.choose
    ∀ U : compactlySupportedSmoothTangentSections (I := I) (M := M),
      let φ := fun j x => mvfderiv I (ξ j) x (U.val x)
      ∀ᵐ x ∂riemannianVolumeMeasure I M g, x ∈ W →
        F (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩) x =
          (∑ j, φ j x * (a j).val x) +
          ∑ j, ∑ l, mvfderiv I (φ j) x ((V l).val x) * (b j l).val x

open private forcingScalar forcingScalar_apply from
  RicciFlow.Analysis.Sobolev.CompactFrameForcing
open private covariant_pair from RicciFlow.Analysis.Sobolev.VectorCovariantLeibniz
private abbrev Core := compactlySupportedSmoothTangentSections (I := I) (M := M)

omit [SigmaCompactSpace M] in
private lemma forcing_local (g : SmoothRiemannianMetric I M)
    (Γ A U U' : Core (I := I) (M := M)) {x : M}
    (h : ∀ᶠ y in 𝓝 x, U.val y = U'.val y) :
    (forcingScalar g Γ A U).val x = (forcingScalar g Γ A U').val x := by
  have h0 := h.self_of_nhds
  have h1 := (LeviCivita g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    U.val.mdifferentiableAt U'.val.mdifferentiableAt Filter.univ_mem h
  have ht : (compactTangentTensorEquiv g U).toFun x =
      (compactTangentTensorEquiv g U').toFun x := by
    change TensorRSSpace.toModel (interiorProduct 0 x (U.val x)) =
      TensorRSSpace.toModel (interiorProduct 0 x (U'.val x))
    rw [h0]
  simp only [forcingScalar_apply, covariant_pair, ht, h1]

omit [SigmaCompactSpace M] in
private def coordinate (g : SmoothRiemannianMetric I M) (ξ : C^∞⟮I, M; ℝ⟯)
    (U : Core (I := I) (M := M)) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x => g.inner x (gradFun g ξ x) (U.val x),
    contMDiff_g_inner_of_smooth_sections g (gradG g ξ) U.val⟩

omit [T2Space M] [SigmaCompactSpace M] in
private lemma coordinate_apply (g : SmoothRiemannianMetric I M) (ξ : C^∞⟮I, M; ℝ⟯)
    (U : Core (I := I) (M := M)) (x : M) :
    coordinate g ξ U x = mvfderiv I ξ x (U.val x) := by
  exact inner_gradFun g ξ x (U.val x)

/-- Local germ reconstruction extends the same coefficients to every smooth compact field. -/
theorem local_frame_forcing (g : SmoothRiemannianMetric I M)
    (Γ A : Core (I := I) (M := M)) {n : ℕ}
    (V : Fin n → Core (I := I) (M := M)) (ξ : Fin n → C^∞⟮I, M; ℝ⟯)
    (W : Set M) (hW : IsOpen W)
    (hspan : ∀ x ∈ W, ∀ v : TangentSpace I x,
      v = ∑ l, mvfderiv I (ξ l) x v • (V l).val x) :
    localFrameForcingContract g Γ A V ξ W := by
  classical
  let hF := compact_frame_forcing g Γ A V ξ W hspan
  refine ⟨hF, ?_⟩
  dsimp only
  intro U
  let φ := fun j => coordinate g (ξ j) U
  let U' := ∑ j, compactTangentMul (φ j) (φ j).contMDiff (V j)
  have hloc (x : M) (hx : x ∈ W) : ∀ᶠ y in 𝓝 x, U.val y = U'.val y := by
    filter_upwards [hW.mem_nhds hx] with y hy
    have hs := hspan y hy (U.val y)
    let ev : Core (I := I) (M := M) →+ TangentSpace I y :=
      { toFun := fun Z => Z.val y
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    change U.val y = ev (∑ j, compactTangentMul (φ j) (φ j).contMDiff (V j))
    rw [map_sum]
    change U.val y = ∑ j, φ j y • (V j).val y
    simpa only [φ, coordinate_apply] using hs
  have hcore := (compact_vector_first_order_forcing g Γ A).choose_spec.2.choose_spec.1.1
    (compactTangentTensorEquiv g U)
  have hcore' := (compact_vector_first_order_forcing g Γ A).choose_spec.2.choose_spec.1.1
    (compactTangentTensorEquiv g U')
  have hformula := hF.choose_spec.choose_spec.2.2 φ
  filter_upwards [hcore, hcore', hformula] with x hx hx' hf
  intro hxW
  have hforce := forcing_local g Γ A U U' (hloc x hxW)
  have he : (compact_vector_first_order_forcing g Γ A).choose_spec.2.choose
      (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U⟩) x =
      (compact_vector_first_order_forcing g Γ A).choose_spec.2.choose
      (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g U'⟩) x := by
    exact hx.trans (hforce.trans hx'.symm)
  have hφ (j) : (φ j : M → ℝ) = fun y => mvfderiv I (ξ j) y (U.val y) := by
    funext y
    exact coordinate_apply g (ξ j) U y
  exact he.trans ((hf hxW).trans (by simp only [hφ]))

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
