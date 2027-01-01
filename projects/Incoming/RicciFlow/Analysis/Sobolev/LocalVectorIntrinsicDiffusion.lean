/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorIntrinsicDiffusion
import RicciFlow.Analysis.Sobolev.LocalFrameForcing

/-! # The same local forcing coefficients on arbitrary smooth fields -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry CovariantDerivative
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology InnerProductSpace BigOperators
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual native vector rough Laplacian depends only on the smooth field germ. -/
def vectorRoughLocalityContract (g : SmoothRiemannianMetric I M) : Prop :=
  ∀ U V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯, ∀ x : M,
    (∀ᶠ y in 𝓝 x, U y = V y) →
    rawBundleConnLap g (LeviCivita g) U x = rawBundleConnLap g (LeviCivita g) V x

/-- The same finite-frame coefficients have their intrinsic meaning on all smooth fields. -/
def localVectorIntrinsicDiffusionContract (g : SmoothRiemannianMetric I M) : Prop :=
  ∀ (n : ℕ) (V : Fin n → compactlySupportedSmoothTangentSections (I := I) (M := M))
    (ξ : Fin n → C^∞⟮I, M; ℝ⟯) (W : Set M), IsOpen W →
    (∀ x ∈ W, ∀ v : TangentSpace I x, v = ∑ l, mvfderiv I (ξ l) x v • (V l).val x) →
    ∀ Γ A : compactlySupportedSmoothTangentSections (I := I) (M := M),
      (∀ x, A.val x =
        -vectorReconstructionAt x (rawTensorConnLap g 1 0
          (fun y => (compactTangentTensorEquiv g Γ).toSection y) x) +
          ricciSharp g x (Γ.val x) + metricScalarAt g x • Γ.val x) →
      ∀ hF : compactFrameForcingContract g Γ A V ξ W,
        let a := hF.choose
        let b := hF.choose_spec.choose
        ∀ U : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯, ∀ x ∈ W,
          laplacian (LeviCivita g) g (fun y => g.inner y (Γ.val y) (U y)) x +
            ((∑ j, mvfderiv I (ξ j) x (U x) * (a j).val x) +
              ∑ j, ∑ l, mvfderiv I (fun y => mvfderiv I (ξ j) y (U y)) x ((V l).val x) *
                (b j l).val x) =
            g.inner x (Γ.val x) (rawBundleConnLap g (LeviCivita g) U x -
              ricciSharp g x (U x) - metricScalarAt g x • U x)

omit [SigmaCompactSpace M] [I.Boundaryless] in
/-- Locality of the actual vector rough Laplacian on native smooth tangent fields. -/
theorem vector_rough_laplacian_locality (g : SmoothRiemannianMetric I M) :
    vectorRoughLocalityContract g := by
  intro U V x h
  classical
  let cov := LeviCivita g
  let : ContMDiffCovariantDerivative cov ∞ :=
    leviCivitaConnectionOfMetric_contMDiffCovariantDerivative g
  have hcov : ∀ᶠ y in 𝓝 x, cov.toFun U y = cov.toFun V y := by
    filter_upwards [h.eventually_nhds] with y hy
    exact cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      U.mdifferentiableAt V.mdifferentiableAt Filter.univ_mem hy
  have hpoint := hcov.self_of_nhds
  rw [rawBundleConnLap_def, rawBundleConnLap_def]
  apply Finset.sum_congr rfl
  intro i _
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  let B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨smoothOrthoFrame g x i, smoothOrthoFrame_smooth g x i⟩
  let du : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨covApply cov B U, contMDiffOn_univ.mp
      (covApply_contMDiffOn (cov := cov) B.contMDiff (by simpa using U.contMDiff))⟩
  let dv : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨covApply cov B V, contMDiffOn_univ.mp
      (covApply_contMDiffOn (cov := cov) B.contMDiff (by simpa using V.contMDiff))⟩
  have happly : ∀ᶠ y in 𝓝 x, du y = dv y := by
    filter_upwards [hcov] with y hy
    exact congrArg (fun A => A (B y)) hy
  have hsecond := cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    du.mdifferentiableAt dv.mdifferentiableAt Filter.univ_mem happly
  exact congrArg₂ (fun a b : TangentSpace I x => a - b)
    (congrArg (fun A => A (B x)) hsecond)
    (congrArg (fun A => A (cov B x (B x))) hpoint)

open private forcingScalar from RicciFlow.Analysis.Sobolev.CompactFrameForcing

/-- Finite-frame reconstruction transfers the same intrinsic identity to every smooth field. -/
theorem local_vector_intrinsic_diffusion (g : SmoothRiemannianMetric I M) :
    localVectorIntrinsicDiffusionContract g := by
  intro n V ξ W hW hspan Γ A hA hF
  dsimp only
  intro U
  let a := hF.choose
  let b := hF.choose_spec.choose
  let φ : Fin n → C^∞⟮I, M; ℝ⟯ := fun j =>
    ⟨fun x => mvfderiv I (ξ j) x (U x), fun x =>
      mvfderiv_apply_contMDiffAt_of_section ((ξ j).contMDiff x) (U.contMDiff x)⟩
  let U' := ∑ j, compactTangentMul (φ j) (φ j).contMDiff (V j)
  let rhs : M → ℝ := fun x => (∑ j, φ j x * (a j).val x) +
    ∑ j, ∑ l, mvfderiv I (φ j) x ((V l).val x) * (b j l).val x
  have hdir (j l) : Continuous (fun x => mvfderiv I (φ j) x ((V l).val x)) := by
    have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => mvfderiv I (φ j) x ((V l).val x)) :=
      fun x => mvfderiv_apply_contMDiffAt_of_section ((φ j).contMDiff x) ((V l).val.contMDiff x)
    exact hs.continuous
  have hrhs : Continuous rhs :=
    (continuous_finsetSum _ (fun j _ =>
      (φ j).contMDiff.continuous.mul (a j).val.contMDiff.continuous)).add
      (continuous_finsetSum _ (fun j _ => continuous_finsetSum _ (fun l _ =>
        (hdir j l).mul (b j l).val.contMDiff.continuous)))
  have hloc (x : M) (hx : x ∈ W) : U'.val x = U x := by
    let ev : compactlySupportedSmoothTangentSections (I := I) (M := M) →+
        TangentSpace I x :=
      { toFun := fun Z => Z.val x
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    change ev (∑ j, compactTangentMul (φ j) (φ j).contMDiff (V j)) = U x
    rw [map_sum]
    exact (hspan x hx (U x)).symm
  let μ := riemannianVolumeMeasure I M g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  let f := forcingScalar g Γ A U'
  have hcore := (compact_vector_first_order_forcing g Γ A).choose_spec.2.choose_spec.1.1
    (compactTangentTensorEquiv g U')
  have hformula := hF.choose_spec.choose_spec.2.2 φ
  have he : (f.val : M → ℝ) =ᵐ[μ.restrict W] rhs := by
    apply (ae_restrict_iff' hW.measurableSet).mpr
    filter_upwards [hcore, hformula] with x hc hf
    intro hx
    exact hc.symm.trans (hf hx)
  have hforce := μ.eqOn_open_of_ae_eq he hW f.val.contMDiff.continuous.continuousOn
    hrhs.continuousOn
  have hpoint := (compact_vector_intrinsic_diffusion g Γ A hA U').1
  intro x hx
  have heq : ∀ᶠ y in 𝓝 x, U'.val y = U y :=
    Filter.eventually_of_mem (hW.mem_nhds hx) (fun y hy => hloc y hy)
  have hrough := vector_rough_laplacian_locality g U'.val U x heq
  have hlap := laplacian_congr_of_eventuallyEq (LeviCivita g) g
    (contMDiff_g_inner_of_smooth_sections g Γ.val U'.val x)
    (contMDiff_g_inner_of_smooth_sections g Γ.val U x)
    (heq.mono (fun y hy => congrArg (g.inner y (Γ.val y)) hy))
  have hp : laplacian (LeviCivita g) g (fun y => g.inner y (Γ.val y) (U'.val y)) x +
      f.val x = g.inner x (Γ.val x) (rawBundleConnLap g (LeviCivita g) U'.val x -
        ricciSharp g x (U'.val x) - metricScalarAt g x • U'.val x) := hpoint x
  rw [hforce hx, hlap, hrough, hloc x hx] at hp
  exact hp

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
