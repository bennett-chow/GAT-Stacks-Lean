/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.CompletedFrameForcing

/-! # Actual coframe contraction identities on completed vector L2 -/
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

/-- Actual coframe coefficients express every bounded gradient contraction on native vector L2. -/
def completedCoframeContractionContract (g : SmoothRiemannianMetric I M) {n : ℕ}
    (V : Fin n → compactlySupportedSmoothTangentSections (I := I) (M := M))
    (ξ : Fin n → C^∞⟮I, M; ℝ⟯) (W : Set M) : Prop :=
  ∀ (B : Fin n → ℝ) (hB : ∀ j, 0 ≤ B j)
    (hb : ∀ j x, Real.sqrt (g.inner x (gradFun g (ξ j) x) (gradFun g (ξ j) x)) ≤ B j)
    (ψ : C^∞⟮I, M; ℝ⟯) (C : ℝ) (hC : 0 ≤ C)
    (hc : ∀ x, Real.sqrt (g.inner x (gradFun g ψ x) (gradFun g ψ x)) ≤ C),
    ∃ a : Fin n → compactlySupportedSmoothFunctions I M,
      (∀ j x, (a j).val x = g.inner x (gradFun g ψ x) ((V j).val x)) ∧
      ∀ u : TensorL2 1 0 g, ∀ᵐ x ∂riemannianVolumeMeasure I M g, x ∈ W →
        vectorL2GradientContraction g ψ ψ.contMDiff C hC hc u x =
          ∑ j, (a j).val x *
            vectorL2GradientContraction g (ξ j) (ξ j).contMDiff (B j) (hB j) (hb j) u x

/-- Extend the actual finite coframe identity to every completed vector input. -/
def completedCoframeContractionProducer : Prop :=
  ∀ (g : SmoothRiemannianMetric I M) (n : ℕ)
    (V : Fin n → compactlySupportedSmoothTangentSections (I := I) (M := M))
    (ξ : Fin n → C^∞⟮I, M; ℝ⟯) (W : Set M), IsOpen W →
      (∀ x ∈ W, ∀ v : TangentSpace I x,
        v = ∑ j, mvfderiv I (ξ j) x v • (V j).val x) →
      completedCoframeContractionContract g V ξ W

open private exists_multiplier sum_realization from
  RicciFlow.Analysis.Sobolev.CompletedFrameForcing
open private pairing_support from RicciFlow.Analysis.Sobolev.VectorH1GradientContraction
private abbrev Core := compactlySupportedSmoothTangentSections (I := I) (M := M)

omit [I.Boundaryless] in
private lemma extend_l2_on_open (g : SmoothRiemannianMetric I M) (W : Set M) (hW : IsOpen W)
    (F R : TensorL2 1 0 g →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hcore : ∀ U : Core (I := I) (M := M),
      ∀ᵐ x ∂riemannianVolumeMeasure I M g, x ∈ W →
        F (compactTangentTensorEquiv g U : TensorL2 1 0 g) x =
          R (compactTangentTensorEquiv g U : TensorL2 1 0 g) x)
    (u : TensorL2 1 0 g) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g, x ∈ W → F u x = R u x := by
  let μ := riemannianVolumeMeasure I M g
  let J : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 (μ.restrict W) :=
    Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) (by simpa using Measure.restrict_le_self)
  have hJ (f : Lp ℝ 2 μ) : J f =ᵐ[μ.restrict W] f :=
    Lp.coeFn_LpToLpOfMeasureLeSMul (by simp : (1 : ℝ≥0∞) ≠ ⊤)
      (by simpa using (Measure.restrict_le_self (μ := μ) (s := W))) f
  have he : J (F u) = J (R u) := by
    refine (denseRange_compactTangentTensorL2 g).induction_on u
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro U
    apply Lp.ext
    filter_upwards [hJ (F (compactTangentTensorEquiv g U : TensorL2 1 0 g)),
      hJ (R (compactTangentTensorEquiv g U : TensorL2 1 0 g)),
      ae_restrict_of_ae (hcore U), ae_restrict_mem hW.measurableSet]
      with x hx hy hh hw
    exact hx.trans ((hh hw).trans hy.symm)
  apply (ae_restrict_iff' hW.measurableSet).mp
  filter_upwards [hJ (F u), hJ (R u)] with x hx hy
  exact hx.symm.trans ((congrArg (fun f : Lp ℝ 2 (μ.restrict W) => f x) he).trans hy)

/-- The native L2 completion preserves the actual local finite coframe formula. -/
theorem completed_coframe_contraction (g : SmoothRiemannianMetric I M) (n : ℕ)
    (V : Fin n → Core (I := I) (M := M)) (ξ : Fin n → C^∞⟮I, M; ℝ⟯)
    (W : Set M) (hW : IsOpen W)
    (hspan : ∀ x ∈ W, ∀ v : TangentSpace I x,
      v = ∑ j, mvfderiv I (ξ j) x v • (V j).val x) :
    completedCoframeContractionContract g V ξ W := by
  classical
  intro B hB hb ψ C hC hc
  let a : Fin n → compactlySupportedSmoothFunctions I M := fun j =>
    ⟨⟨fun x => g.inner x (gradFun g ψ x) ((V j).val x),
      contMDiff_g_inner_of_smooth_sections g (gradG g ψ) (V j).val⟩,
      pairing_support g (gradG g ψ) (V j)⟩
  let L := fun j => vectorL2GradientContraction g (ξ j) (ξ j).contMDiff (B j) (hB j) (hb j)
  let F := vectorL2GradientContraction g ψ ψ.contMDiff C hC hc
  choose P hP using fun j => exists_multiplier g (a j)
  let R : TensorL2 1 0 g →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g) :=
    ∑ j, (P j).comp (L j)
  have hR (u : TensorL2 1 0 g) : R u =ᵐ[riemannianVolumeMeasure I M g]
      fun x => ∑ j, (a j).val x * L j u x := by
    have hs := sum_realization (fun j => P j (L j u))
      (fun j x => L j u x * (a j).val x) (fun j => hP j (L j u))
    simpa only [R, sum_apply, ContinuousLinearMap.comp_apply, mul_comm]
      using hs
  have hcore (U : Core (I := I) (M := M)) :
      ∀ᵐ x ∂riemannianVolumeMeasure I M g, x ∈ W →
        F (compactTangentTensorEquiv g U : TensorL2 1 0 g) x =
          R (compactTangentTensorEquiv g U : TensorL2 1 0 g) x := by
    have hF : F (compactTangentTensorEquiv g U : TensorL2 1 0 g)
        =ᵐ[riemannianVolumeMeasure I M g]
          fun x => g.inner x (gradFun g ψ x) (U.val x) := by
      rw [vectorL2GradientContraction_core]
      exact (memLp_compactTangent_contraction g ψ ψ.contMDiff U).coeFn_toLp
    have hL (j) : L j (compactTangentTensorEquiv g U : TensorL2 1 0 g)
        =ᵐ[riemannianVolumeMeasure I M g]
          fun x => g.inner x (gradFun g (ξ j) x) (U.val x) := by
      rw [vectorL2GradientContraction_core]
      exact (memLp_compactTangent_contraction g (ξ j) (ξ j).contMDiff U).coeFn_toLp
    filter_upwards [hF, ae_all_iff.mpr hL, hR (compactTangentTensorEquiv g U)]
      with x hx hxl hxr
    intro hxW
    rw [hx, hxr]
    simp only [hxl]
    have he := congrArg (g.inner x (gradFun g ψ x)) (hspan x hxW (U.val x))
    simp only [map_sum, map_smul, smul_eq_mul] at he
    change g.inner x (gradFun g ψ x) (U.val x) =
      ∑ j, g.inner x (gradFun g ψ x) ((V j).val x) *
        g.inner x (gradFun g (ξ j) x) (U.val x)
    have hdf (j) : mvfderiv I (ξ j) x (U.val x) =
        g.inner x (gradFun g (ξ j) x) (U.val x) :=
      (inner_gradFun g (ξ j) x (U.val x)).symm
    simpa only [hdf, mul_comm] using he
  refine ⟨a, fun _ _ => rfl, ?_⟩
  intro u
  filter_upwards [extend_l2_on_open g W hW F R hcore u, hR u] with x hx hr
  intro hxW
  exact (hx hxW).trans hr

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
