/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.MeasureTheory.Function.Jacobian
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPieceGraph

/-! # Volume normalization in arbitrary immersed coordinates -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- Local induced Euclidean volume in regular coordinates with
arbitrary origin and injective differential. -/
def nativeDiscPieceImmersion {N : Type*} [NormedAddCommGroup N] [InnerProductSpace ℂ N]
    [MeasurableSpace N] (S K : Set N) (x : N) : Prop :=
  letI : InnerProductSpace ℝ N := InnerProductSpace.rclikeToReal ℂ N
  ∃ (μ : Measure N) (j : ℕ) (v : N → Fin j → N),
    IsFiniteMeasure μ ∧ (∀ᵐ z ∂μ, z ∈ S) ∧ 0 < j ∧
    (∀ i, Measurable (fun z => v z i)) ∧ (∀ᵐ z ∂μ, Orthonormal ℂ (v z)) ∧
    (∀ᶠ y in 𝓝[S] x,
      ∃ (G : EuclideanSpace ℂ (Fin j) → N) (a : EuclideanSpace ℂ (Fin j))
        (W : Set (EuclideanSpace ℂ (Fin j))),
        IsOpen W ∧ a ∈ W ∧ Measurable G ∧ G a = y ∧ ContDiffAt ℝ 1 G a ∧
        Function.Injective (fderiv ℝ G a) ∧
        Measure.map G ((volume.restrict W).withDensity
          (fun z => ENNReal.ofReal
            (LinearMap.normDet (𝕜 := ℝ) (U := EuclideanSpace ℂ (Fin j)) (V := N)
              (fderiv ℝ G z).toLinearMap))) ≤ μ) ∧
    nativeDiscCompactGreen μ v S K

/-- Orthonormalize the parameter derivative and transform its
volume density at every regular center. -/
def nativeDiscPieceImmersionContract : Prop :=
  ∀ {N : Type*} [NormedAddCommGroup N] [InnerProductSpace ℂ N]
    [MeasurableSpace N] (S K : Set N) (x : N),
    nativeDiscPieceImmersion S K x → nativeDiscPieceGraph S K x

section
variable {P N : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup N] [InnerProductSpace ℝ N]

private lemma jac_cont :
    Continuous (fun A : P →L[ℝ] N => A.toLinearMap.normDet) := by
  let b := stdOrthonormalBasis ℝ P
  have hc : Continuous (fun A : P →L[ℝ] N => Matrix.gram ℝ (fun i => A (b i))) := by
    apply continuous_matrix
    intro i j
    simp only [Matrix.gram_apply]
    exact (continuous_id.clm_apply continuous_const).inner
      (continuous_id.clm_apply continuous_const)
  apply hc.matrix_det.sqrt.congr
  intro A
  have h : A.toLinearMap.normDet ^ 2 = (Matrix.gram ℝ (fun i => A (b i))).det := by
    simpa using A.toLinearMap.normDet_sq_eq_det_gram b
  exact h ▸ Real.sqrt_sq A.toLinearMap.normDet_nonneg

private lemma normalize_injection (D : P →L[ℝ] N) (hi : Function.Injective D) :
    ∃ (R : P ≃L[ℝ] P) (L : P →ₗᵢ[ℝ] N),
      D.comp R.toContinuousLinearMap = L.toContinuousLinearMap ∧
      |R.toContinuousLinearMap.det| * D.toLinearMap.normDet = 1 := by
  let f := D.toLinearMap
  obtain ⟨b⟩ := (f.normDet_ne_zero_tfae.out 5 4).mp hi
  let e := (stdOrthonormalBasis ℝ P).equiv b (Equiv.refl _)
  let R := (e.toLinearEquiv.trans (LinearEquiv.ofInjective f hi).symm).toContinuousLinearEquiv
  let L := f.range.subtypeₗᵢ.comp e.toLinearIsometry
  have he : f.comp R.toContinuousLinearMap.toLinearMap = L.toLinearMap := by
    ext z
    exact LinearEquiv.ofInjective_symm_apply f (h := hi) (e z)
  refine ⟨R, L, ContinuousLinearMap.ext fun z => DFunLike.congr_fun he z, ?_⟩
  have h := LinearMap.normDet_comp_of_finrank_eq R.toContinuousLinearMap.toLinearMap f rfl
  rw [he, L.normDet_eq_one, LinearMap.normDet_eq_abs_det] at h
  rw [mul_comm]
  exact h.symm

omit [NormedAddCommGroup N] [InnerProductSpace ℝ N] in
private lemma affine_volume [MeasurableSpace P] [BorelSpace P] [MeasurableSpace N]
    (G : P → N) (hm : Measurable G) (W : Set P) (hw : IsOpen W)
    (R : P ≃L[ℝ] P) (a : P) (ρ : P → ℝ) :
    let A := fun z => R z + a
    Measure.map (G ∘ A) ((volume.restrict (A ⁻¹' W)).withDensity
      (fun z => ENNReal.ofReal (|R.toContinuousLinearMap.det| * ρ (A z)))) =
      Measure.map G ((volume.restrict W).withDensity (fun z => ENNReal.ofReal (ρ z))) := by
  intro A
  have hc : Continuous A := R.continuous.add continuous_const
  have hd (z) : HasFDerivAt A R.toContinuousLinearMap z := R.hasFDerivAt.add_const a
  have hi : Function.Injective A := fun _ _ h => R.injective (add_right_cancel h)
  have hs : Function.Surjective A := fun z => ⟨R.symm (z - a), by simp [A]⟩
  ext B hB
  rw [Measure.map_apply (hm.comp hc.measurable) hB, Measure.map_apply hm hB,
    withDensity_apply _ ((hm.comp hc.measurable) hB), withDensity_apply _ (hm hB),
    Measure.restrict_restrict ((hm.comp hc.measurable) hB), Measure.restrict_restrict (hm hB)]
  let U := G ⁻¹' B ∩ W
  have hu : MeasurableSet U := (hm hB).inter hw.measurableSet
  have he := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hc.measurable hu)
    (f := A) (f' := fun _ => R.toContinuousLinearMap)
    (fun z _ => (hd z).hasFDerivWithinAt) hi.injOn (fun z => ENNReal.ofReal (ρ z))
  rw [hs.image_preimage] at he
  simp only [ENNReal.ofReal_mul (abs_nonneg _)]
  exact he.symm
end

/-- A chart of the induced volume becomes a normalized chart by
inverting the tangent map in an orthonormal basis of its image. -/
theorem native_disc_piece_immersion : nativeDiscPieceImmersionContract := by
  intro N _ _ _ S K x h
  let : InnerProductSpace ℝ N := InnerProductSpace.rclikeToReal ℂ N
  obtain ⟨μ, j, v, hf, ha, hj, hm, hv, hcharts, hg⟩ := h
  refine ⟨μ, j, v, hf, ha, hj, hm, hv, ?_, hg⟩
  filter_upwards [hcharts] with y hy
  obtain ⟨G, a, W, hw, ha', hm', rfl, hc, hi, hμ⟩ := hy
  obtain ⟨R, L, hL, hdet⟩ := normalize_injection (fderiv ℝ G a) hi
  let A := fun z => R z + a
  have hA : Continuous A := R.continuous.add continuous_const
  have h0 : A 0 = a := by simp [A]
  let ρ := fun z => (fderiv ℝ G z).toLinearMap.normDet
  refine ⟨G ∘ A, L, A ⁻¹' W, fun z => |R.toContinuousLinearMap.det| * ρ (A z),
    (hw.preimage hA).mem_nhds (by simpa only [mem_preimage, h0] using ha'),
    hm'.comp hA.measurable, congrArg G h0, ?_, ?_, ?_, ?_⟩
  · have hd : HasFDerivAt A R.toContinuousLinearMap 0 := R.hasFDerivAt.add_const a
    have hG := (hc.differentiableAt (by norm_num)).hasFDerivAt
    rw [← hL]
    exact (show HasFDerivAt G (fderiv ℝ G a) (A 0) by rw [h0]; exact hG).comp 0 hd
  · have hρ : ContinuousAt ρ a :=
      jac_cont.continuousAt.comp (hc.continuousAt_fderiv (by norm_num))
    exact continuousAt_const.mul ((show ContinuousAt ρ (A 0) by rw [h0]; exact hρ).comp
      hA.continuousAt)
  · simpa only [h0] using (show |R.toContinuousLinearMap.det| * ρ a = 1 from hdet)
  · exact (affine_volume G hm' W hw R a ρ).le.trans hμ

end DifferentialGeometry.PDE.RicciFlow
end
