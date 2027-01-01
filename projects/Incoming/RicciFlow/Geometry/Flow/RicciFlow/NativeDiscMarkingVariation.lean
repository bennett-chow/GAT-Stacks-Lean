/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingFrames
import DifferentialGeometry.Analysis.Integration.Measure.Jacobian.Derivative

/-! # First variation of the real induced volume -/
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

/-- First variation of the actual induced density in arbitrary
parameter bases that map to orthonormal tangent vectors at the point. -/
def nativeDiscMarkingJacobian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (S U : Set E) (x : E) : Prop :=
  letI : MeasurableSpace E := borel E
  letI : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  ∃ (j : ℕ) (K t : Set E) (μ : Measure E) (v : E → Fin j → E),
    let D := EuclideanSpace ℂ (Fin j)
    0 < j ∧ IsCompact K ∧ K ⊆ U ∧ K ∈ 𝓝 x ∧ t.Countable ∧
    IsFiniteMeasure μ ∧ (∀ᵐ z ∂μ, z ∈ K ∩ S) ∧
    (∀ i, Measurable (fun z => v z i)) ∧ (∀ z ∈ K ∩ S, Orthonormal ℂ (v z)) ∧
    (∀ᶠ y in 𝓝[K ∩ S] x,
      ∃ (G : D → E) (b : D) (W : Set D), IsOpen W ∧ b ∈ W ∧ Measurable G ∧ G b = y ∧
        ContDiffAt ℝ 1 G b ∧ Function.Injective (fderiv ℝ G b) ∧
        Measure.map G ((volume.restrict W).withDensity
          (fun z => ENNReal.ofReal (LinearMap.normDet (𝕜 := ℝ)
            (U := D) (V := E) (fderiv ℝ G z).toLinearMap))) ≤ μ) ∧
    ∃ (O : t → Set E) (W : t → Set D) (G : t → D → E) (P : t → E → D),
      K ∩ S ⊆ ⋃ a, O a ∧
      ∀ a, IsOpen (O a) ∧ IsOpen (W a) ∧ G a '' W a = S ∩ O a ∧
        Measurable (G a) ∧ Measurable (P a) ∧
        (∀ z ∈ O a, ContDiffAt ℂ 2 (P a) z) ∧
        (∀ b ∈ W a, ContDiffAt ℂ 2 (G a) b ∧ P a (G a b) = b ∧
          Function.Injective (fderiv ℂ (G a) b) ∧
          (G a b ∈ K → Submodule.span ℂ (range (v (G a b))) =
            LinearMap.range (fderiv ℂ (G a) b).toLinearMap)) ∧
        (let A := fderiv ℝ (G a)
         let J := fun u => (A u).toLinearMap.normDet
         ∀ b ∈ W a, ContDiffAt ℝ 1 J b ∧ 0 < J b ∧
           ∀ {ι : Type} [Fintype ι] (B : Module.Basis ι ℝ D),
             Orthonormal ℝ (fun k => A b (B k)) →
             ∀ u, fderiv ℝ J b u = J b *
               ∑ k, inner ℝ (fderiv ℝ A b u (B k)) (A b (B k))) ∧
        μ.restrict (O a) = Measure.map (G a)
          ((volume.restrict (W a ∩ G a ⁻¹' K)).withDensity
            (fun b => ENNReal.ofReal (LinearMap.normDet (𝕜 := ℝ)
              (U := D) (V := E) (fderiv ℝ (G a) b).toLinearMap)))

/-- Differentiate the real Gram volume in each open chart,
without differentiating the chosen measurable frame. -/
def nativeDiscMarkingVariationContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (S U : Set E) (x : E), nativeDiscMarkingFramed S U x → nativeDiscMarkingJacobian S U x

open scoped Matrix.Norms.Elementwise

section
variable {D F : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private lemma jac_regular {A : D → D →L[ℝ] F} {b : D}
    (ha : ContDiffAt ℝ 1 A b) (hi : Function.Injective (A b)) :
    ContDiffAt ℝ 1 (fun u => (A u).toLinearMap.normDet) b ∧ 0 < (A b).toLinearMap.normDet := by
  have hn : (A b).toLinearMap.normDet ≠ 0 :=
    ((A b).toLinearMap.normDet_ne_zero_tfae.out 5 1).mp hi
  refine ⟨?_, lt_of_le_of_ne (A b).toLinearMap.normDet_nonneg hn.symm⟩
  let e := stdOrthonormalBasis ℝ D
  let H := fun u => Matrix.gram ℝ (fun i => A u (e i))
  have h (u) : (H u).det = (A u).toLinearMap.normDet ^ 2 := by
    simpa using ((A u).toLinearMap.normDet_sq_eq_det_gram e).symm
  have hc : ContDiffAt ℝ 1 H b := by
    exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun k => by
      simp only [H, Matrix.gram_apply]
      exact (ha.clm_apply contDiffAt_const).inner ℝ (ha.clm_apply contDiffAt_const)
  have hr : ContDiffAt ℝ 1 (fun u => Real.sqrt (H u).det) b :=
    ((Matrix.contDiff_det (𝕜 := ℝ) (n := 1)).contDiffAt.comp b hc).sqrt
      (by rw [Function.comp_apply, h]; exact pow_ne_zero _ hn)
  simpa only [h, Real.sqrt_sq (LinearMap.normDet_nonneg _)] using hr

private lemma fixed_change {ι : Type} [Fintype ι] [DecidableEq ι] (B : Module.Basis ι ℝ D) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ L : D →L[ℝ] F,
      Real.sqrt (Matrix.gram ℝ (fun i => L (B i))).det = L.toLinearMap.normDet * c := by
  let e := (stdOrthonormalBasis ℝ D).reindex
    (Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis B).symm).symm
  let R := e.toBasis.equiv B (Equiv.refl _)
  have hR (i) : R (e i) = B i := by
    change R (e.toBasis i) = B i
    simp only [R, Module.Basis.equiv_apply, Equiv.refl_apply]
  refine ⟨R.toLinearMap.normDet, (R.toLinearMap.normDet_ne_zero_tfae.out 5 1).mp
    R.injective, ?_⟩
  intro L
  let M := L.toLinearMap.comp R.toLinearMap
  have hm (i) : M (e i) = L (B i) := by simp [M, hR]
  have hd : M.normDet ^ 2 = (Matrix.gram ℝ (fun i => L (B i))).det := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq, hm] using M.normDet_sq_eq_det_gram e
  rw [← hd, Real.sqrt_sq M.normDet_nonneg]
  exact LinearMap.normDet_comp_of_finrank_eq _ _ rfl
end

private lemma jac_variation {D F : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [FiniteDimensional ℝ D] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {A : D → D →L[ℝ] F} {b : D} (ha : ContDiffAt ℝ 1 A b)
    (hi : Function.Injective (A b)) {ι : Type} [Fintype ι] (B : Module.Basis ι ℝ D)
    (ho : Orthonormal ℝ (fun k => A b (B k))) (u : D) :
    let J := fun z => (A z).toLinearMap.normDet
    fderiv ℝ J b u = J b * ∑ k, inner ℝ (fderiv ℝ A b u (B k)) (A b (B k)) := by
  classical
  intro J
  let γ := fun t : ℝ => b + t • u
  have hγ : HasDerivAt γ u 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add b)
  have hz : γ 0 = b := by simp [γ]
  let R := fun t i => A (γ t) (B i)
  let Y := fun i => fderiv ℝ A b u (B i)
  have hr (i) : HasDerivAt (fun t => R t i) (Y i) 0 := by
    have hd := (ha.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ hz.symm
    exact (hd.clm_apply (hasDerivAt_const 0 (B i))).congr_deriv (by simp [Y])
  let M := fun t => Matrix.gram ℝ (R t)
  let Z := Matrix.of fun i k => inner ℝ (R 0 i) (Y k) + inner ℝ (Y i) (R 0 k)
  have hM : M 0 = 1 := Matrix.gram_eq_one_iff_orthonormal.mpr (by simpa [R, hz] using ho)
  have he := hasDerivAt_sqrt_det_eq_half_trace_inv_mul M Z 0
    (fun i k => by
      simpa only [M, Z, Matrix.gram_apply, Matrix.of_apply] using (hr i).inner ℝ (hr k))
    (by simp [hM])
  let s := ∑ k, inner ℝ (Y k) (A b (B k))
  have htr : Z.trace = 2 * s := by
    unfold s
    rw [Matrix.trace, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Matrix.diag_apply, Z, Matrix.of_apply, R, hz]
    rw [real_inner_comm (A b (B i)), two_mul]
  obtain ⟨c, hc, hc'⟩ := fixed_change (F := F) B
  have hj : HasDerivAt (fun t => J (γ t)) (fderiv ℝ J b u) 0 :=
    ((jac_regular ha hi).1.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq
      0 hγ hz.symm
  have hm : (fun t => Real.sqrt (M t).det) = fun t => J (γ t) * c :=
    funext fun t => hc' (A (γ t))
  have ht : Real.sqrt (M 0).det = J b * c := by rw [← hz]; exact congrFun hm 0
  change HasDerivAt (fun t => Real.sqrt (M t).det) _ 0 at he
  rw [hm, ht, hM, inv_one, one_mul, htr] at he
  apply mul_right_cancel₀ hc
  rw [(hj.mul_const c).unique he]
  change 1 / 2 * (2 * s) * (J b * c) = J b * s * c
  ring

/-- Freeze an orthonormalizing basis at the center. Its volume
factor is constant along the line used to differentiate the Jacobian. -/
theorem native_disc_marking_variation : nativeDiscMarkingVariationContract := by
  intro E _ _ _ S U x h
  let : MeasurableSpace E := borel E
  let : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  obtain ⟨j, K, t, μ, v, hj, hK, hu, hx, ht, hf, ha, hm, ho, hl, O, W, G, P, hc, hs⟩ := h
  refine ⟨j, K, t, μ, v, hj, hK, hu, hx, ht, hf, ha, hm, ho, hl, O, W, G, P, hc, ?_⟩
  intro a
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := hs a
  refine ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, ?_, h₈⟩
  intro A J b hb
  have hg := (h₇ b hb).1
  have hA : ContDiffAt ℝ 1 A b := (hg.restrict_scalars ℝ).fderiv_right (by decide)
  have hi : Function.Injective (A b) := by
    unfold A
    rw [(hg.differentiableAt (by decide)).fderiv_restrictScalars ℝ]
    exact (h₇ b hb).2.2.1
  obtain ⟨hd, hp⟩ := jac_regular hA hi
  exact ⟨hd, hp, fun B hB u => jac_variation hA hi B hB u⟩

end DifferentialGeometry.PDE.RicciFlow
end
