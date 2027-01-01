/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.CompletedCoframeContraction
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Every-time compact pairings of smooth coframe representatives -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry CovariantDerivative
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology InnerProductSpace NNReal ENNReal BigOperators
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Local AE coframe representation identifies every compact test at every interior time. -/
def coframeContinuousPairingContract (g : SmoothRiemannianMetric I M) {n : ℕ}
    (ξ : Fin n → C^∞⟮I, M; ℝ⟯) (W : Set M) : Prop :=
  ∀ (B : Fin n → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hb : ∀ i x, Real.sqrt (g.inner x (gradFun g (ξ i) x) (gradFun g (ξ i) x)) ≤ B i)
    (ψ : C^∞⟮I, M; ℝ⟯) (C : ℝ) (hC : 0 ≤ C)
    (hc : ∀ x, Real.sqrt (g.inner x (gradFun g ψ x) (gradFun g ψ x)) ≤ C)
    (A : Set ℝ), IsOpen A →
    ∀ (u : ℝ → TensorL2 1 0 g) (Y : ℝ → ∀ x : M, TangentSpace I x),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
        (fun p : ℝ × M => (⟨p.2, Y p.1 p.2⟩ : TangentBundle I M)) (A ×ˢ univ) →
      (∀ᵐ t ∂volume.restrict A, ∀ᵐ x ∂(riemannianVolumeMeasure I M g).restrict W,
        ∀ i, g.inner x (gradFun g (ξ i) x) (Y t x) =
          vectorL2GradientContraction g (ξ i) (ξ i).contMDiff (B i) (hB i) (hb i) (u t) x) →
      ∀ F : SmoothCcTensorH1 g 0 0,
        tsupport (TensorRSField.scalar0 F.toCcTensor.toSection) ⊆ W →
        let fL := scalarH1ToL2 g (smoothToTensorH1Compl g 0 0 F)
        let L := vectorL2GradientContraction g ψ ψ.contMDiff C hC hc
        ContinuousOn (fun t => ⟪L (u t), fL⟫_ℝ) A →
        ∀ t ∈ A,
          (∫ x, g.inner x (gradFun g ψ x) (Y t x) *
            TensorRSField.scalar0 F.toCcTensor.toSection x ∂riemannianVolumeMeasure I M g) =
            ⟪L (u t), fL⟫_ℝ

/-- Upgrade actual local coframe representation using continuous completed compact pairings. -/
def coframeContinuousPairingProducer : Prop :=
  ∀ (g : SmoothRiemannianMetric I M) (n : ℕ)
    (V : Fin n → compactlySupportedSmoothTangentSections (I := I) (M := M))
    (ξ : Fin n → C^∞⟮I, M; ℝ⟯) (W : Set M), IsOpen W →
      (∀ x ∈ W, ∀ v : TangentSpace I x,
        v = ∑ j, mvfderiv I (ξ j) x v • (V j).val x) →
      coframeContinuousPairingContract g ξ W

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [T2Space M] [SigmaCompactSpace M] in
private lemma smooth_gradient_pairing (g : SmoothRiemannianMetric I M)
    (ψ : C^∞⟮I, M; ℝ⟯) (A : Set ℝ) (Y : ℝ → ∀ x : M, TangentSpace I x)
    (hY : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => (⟨p.2, Y p.1 p.2⟩ : TangentBundle I M)) (A ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × M => g.inner p.2 (gradFun g ψ p.2) (Y p.1 p.2))
      (A ×ˢ univ) := by
  let rb : Bundle.RiemannianBundle (TangentSpace I : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => (⟨p.2, gradFun g ψ p.2⟩ : TangentBundle I M))
      (A ×ˢ univ) :=
    ((gradG g ψ).contMDiff.comp contMDiff_snd).contMDiffOn
  have h := ContMDiffOn.inner_bundle (F := E) (B := M)
    (E := (TangentSpace I : M → Type _)) (b := fun p : ℝ × M => p.2)
    (v := fun p => gradFun g ψ p.2) (w := fun p => Y p.1 p.2) hv hY
  exact h.continuousOn

/-- Continuous compact pairings identify the same smooth representative at every interior time. -/
theorem coframe_continuous_pairing (g : SmoothRiemannianMetric I M) (n : ℕ)
    (V : Fin n → compactlySupportedSmoothTangentSections (I := I) (M := M))
    (ξ : Fin n → C^∞⟮I, M; ℝ⟯) (W : Set M) (hW : IsOpen W)
    (hspan : ∀ x ∈ W, ∀ v : TangentSpace I x,
      v = ∑ j, mvfderiv I (ξ j) x v • (V j).val x) :
    coframeContinuousPairingContract g ξ W := by
  classical
  intro B hB hb ψ C hC hc A hA u Y hY hrep F hF fL L hR
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let f := TensorRSField.scalar0 F.toCcTensor.toSection
  have hfL : fL =ᵐ[μ] f := by
    dsimp only [fL]
    rw [scalarH1ToL2_smoothToTensorH1Compl]
    exact (SmoothCcTensor.memLp_scalar0 g F.toCcTensor 2).coeFn_toLp
  obtain ⟨a, ha, hcompleted⟩ := completed_coframe_contraction g n V ξ W hW hspan
    B hB hb ψ C hC hc
  have heq : ∀ᵐ t ∂volume.restrict A,
      (∫ x, g.inner x (gradFun g ψ x) (Y t x) * f x ∂μ) = ⟪L (u t), fL⟫_ℝ := by
    filter_upwards [hrep] with t ht
    have hlocal : ∀ᵐ x ∂μ.restrict W,
        g.inner x (gradFun g ψ x) (Y t x) = L (u t) x := by
      filter_upwards [ht, ae_restrict_of_ae (hcompleted (u t)),
        ae_restrict_mem hW.measurableSet] with x hx hu hxW
      rw [hu hxW]
      have hs := congrArg (g.inner x (gradFun g ψ x)) (hspan x hxW (Y t x))
      simp only [map_sum, map_smul, smul_eq_mul] at hs
      have hd (j) : mvfderiv I (ξ j) x (Y t x) =
          vectorL2GradientContraction g (ξ j) (ξ j).contMDiff (B j) (hB j) (hb j) (u t) x :=
        (inner_gradFun g (ξ j) x (Y t x)).symm.trans (hx j)
      simpa only [hd, ha, mul_comm] using hs
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(ae_restrict_iff' hW.measurableSet).mp hlocal, hfL] with x hx hfx
    simp only [Real.inner_apply, hfx]
    by_cases hxW : x ∈ W
    · rw [hx hxW, mul_comm]
    · have hf0 : f x = 0 := by
        by_contra h
        exact hxW (hF (subset_closure h))
      simp only [hf0, mul_zero]
  have hint : ContinuousOn
      (fun t => ∫ x, g.inner x (gradFun g ψ x) (Y t x) * f x ∂μ) A := by
    apply continuousOn_integral_of_compact_support
      (SmoothCcTensor.scalar0_hasCompactSupport g F.toCcTensor)
    · exact (smooth_gradient_pairing g ψ A Y hY).mul
        ((TensorRSField.scalar0_smooth F.toCcTensor.toSection).continuous.comp
          continuous_snd).continuousOn
    · intro t x _ht hx
      have hf0 : f x = 0 := by
        by_contra h
        exact hx (subset_closure h)
      simp only [hf0, mul_zero]
  exact volume.eqOn_open_of_ae_eq heq hA hint hR

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
