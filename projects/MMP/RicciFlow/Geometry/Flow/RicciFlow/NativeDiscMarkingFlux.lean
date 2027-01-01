/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingVariation

/-! # The real tangential flux on an immersed chart -/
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

/-- Real parameter gradient and the divergence identity with the
normal Hessian contribution still displayed before taking complex pairs. -/
def nativeDiscMarkingGradient {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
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
        (let A := fderiv ℝ (G a)
         let J := fun u => (A u).toLinearMap.normDet
         ∀ f : E → ℝ, ∃ Y : D → D, ∀ b ∈ W a,
           ContDiffAt ℝ 2 f (G a b) →
           ContDiffAt ℝ 1 Y b ∧
           (∀ w, inner ℝ (A b (Y b)) (A b w) = fderiv ℝ f (G a b) (A b w)) ∧
           ∀ {ι : Type} [Fintype ι] (B : Module.Basis ι ℝ D),
             Orthonormal ℝ (fun k => A b (B k)) →
             let H := fderiv ℝ (fderiv ℝ f) (G a b)
             let R := fun z => fderiv ℝ f (G a b) z - inner ℝ (A b (Y b)) z
             LinearMap.trace ℝ D (fderiv ℝ (fun c => J c • Y c) b).toLinearMap =
               J b * ∑ k, (H (A b (B k)) (A b (B k)) + R (fderiv ℝ A b (B k) (B k)))) ∧
        μ.restrict (O a) = Measure.map (G a)
          ((volume.restrict (W a ∩ G a ⁻¹' K)).withDensity
            (fun b => ENNReal.ofReal (LinearMap.normDet (𝕜 := ℝ)
              (U := D) (V := E) (fderiv ℝ (G a) b).toLinearMap)))

/-- Solve for the tangential gradient and differentiate its
defining identity with the actual volume density. -/
def nativeDiscMarkingFluxContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (S U : Set E) (x : E), nativeDiscMarkingJacobian S U x → nativeDiscMarkingGradient S U x

section
variable {D F : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private lemma tangent_gradient (G : D → F) (f : F → ℝ) :
    let A := fderiv ℝ G
    ∃ Y : D → D, ∀ b, ContDiffAt ℝ 2 G b → Function.Injective (A b) →
      ContDiffAt ℝ 2 f (G b) → ContDiffAt ℝ 1 Y b ∧
        ∀ w, inner ℝ (A b (Y b)) (A b w) = fderiv ℝ f (G b) (A b w) := by
  intro A
  let T : (D →L[ℝ] F) ≃ₗᵢ[ℝ] F →L[ℝ] D := ContinuousLinearMap.adjoint
  let R := (InnerProductSpace.toDual ℝ F).symm
  let H := fun b => (T (A b)).comp (A b)
  let g := fun b => R (fderiv ℝ f (G b))
  let Y := fun b => (H b).inverse (T (A b) (g b))
  refine ⟨Y, ?_⟩
  intro b hg hi hf
  have hI : (H b).IsInvertible := by
    have hin : Function.Injective (H b) := (A b).adjoint_comp_self_injective_iff.mpr hi
    have hs : Function.Surjective (H b).toLinearMap := LinearMap.injective_iff_surjective.mp hin
    exact ⟨ContinuousLinearEquiv.ofBijective (H b) (LinearMap.ker_eq_bot.mpr hin)
      (LinearMap.range_eq_top.mpr hs), ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
  constructor
  · have ha : ContDiffAt ℝ 1 A b := hg.fderiv_right (by decide)
    have ht : ContDiffAt ℝ 1 (fun z => T (A z)) b :=
      T.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp b ha
    have hH : ContDiffAt ℝ 1 H b := ht.clm_comp ha
    have hg' : ContDiffAt ℝ 1 g b :=
      R.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp b
        ((hf.fderiv_right (m := 1) (by decide)).comp b (hg.of_le (by decide)))
    exact (hI.contDiffAt_map_inverse.comp b hH).clm_apply (ht.clm_apply hg')
  intro w
  have he : H b (Y b) = T (A b) (g b) := hI.self_apply_inverse _
  have hh := congrArg (fun d => inner ℝ d w) he
  change inner ℝ (ContinuousLinearMap.adjoint (A b) (A b (Y b))) w =
    inner ℝ (ContinuousLinearMap.adjoint (A b) (g b)) w at hh
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left] at hh
  rw [hh]
  exact DFunLike.congr_fun ((InnerProductSpace.toDual ℝ F).apply_symm_apply
    (fderiv ℝ f (G b))) (A b w)
end

section
variable {D F : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private lemma tangent_diagonal {G : D → F} {f : F → ℝ} {Y : D → D} {b : D}
    (hg : ContDiffAt ℝ 2 G b) (hf : ContDiffAt ℝ 2 f (G b))
    (hy : DifferentiableAt ℝ Y b) (w : D)
    (he : ∀ᶠ z in 𝓝 b, inner ℝ (fderiv ℝ G z (Y z)) (fderiv ℝ G z w) =
      fderiv ℝ f (G z) (fderiv ℝ G z w)) :
    let A := fderiv ℝ G
    let H := fderiv ℝ (fderiv ℝ f) (G b)
    let R := fun z => fderiv ℝ f (G b) z - inner ℝ (A b (Y b)) z
    inner ℝ (A b (fderiv ℝ Y b w)) (A b w) +
      inner ℝ (fderiv ℝ A b (Y b) w) (A b w) =
        H (A b w) (A b w) + R (fderiv ℝ A b w w) := by
  intro A H R
  have ha : DifferentiableAt ℝ A b := (hg.fderiv_right (m := 1) (by decide)).differentiableAt_one
  have hd := hg.differentiableAt (by decide)
  have hdf := (hf.fderiv_right (m := 1) (by decide)).differentiableAt_one
  have hw := differentiableAt_const (𝕜 := ℝ) (x := b) w
  have hid : (fun z => inner ℝ (A z (Y z)) (A z w)) =ᶠ[𝓝 b]
      (fun z => (fderiv ℝ f ∘ G) z (A z w)) := he
  have h := DFunLike.congr_fun (hid.fderiv_eq (𝕜 := ℝ)) w
  rw [fderiv_inner_apply ℝ (ha.clm_apply hy) (ha.clm_apply hw),
    fderiv_clm_apply ha hy, fderiv_clm_apply (hdf.comp b hd) (ha.clm_apply hw),
    fderiv_comp b hdf hd, fderiv_clm_apply ha hw] at h
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, fderiv_const_apply, _root_.zero_apply,
    _root_.map_zero, zero_add, inner_add_left, Function.comp_apply] at h
  have hsym : fderiv ℝ A b w (Y b) = fderiv ℝ A b (Y b) w :=
    hg.isSymmSndFDerivAt (by simp) w (Y b)
  rw [hsym] at h
  change inner ℝ (A b (Y b)) (fderiv ℝ A b w w) +
      (inner ℝ (A b (fderiv ℝ Y b w)) (A b w) + inner ℝ (fderiv ℝ A b (Y b) w) (A b w)) =
    fderiv ℝ f (G b) (fderiv ℝ A b w w) + H (A b w) (A b w) at h
  unfold R
  linarith
end

section
variable {D F : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private lemma induced_trace {ι : Type} [Fintype ι] (A : D →L[ℝ] F) (B : Module.Basis ι ℝ D)
    (ho : Orthonormal ℝ (fun k => A (B k))) (L : D →L[ℝ] D) :
    LinearMap.trace ℝ D L.toLinearMap = ∑ i, inner ℝ (A (L (B i))) (A (B i)) := by
  classical
  have he (w : D) (i) : B.repr w i = inner ℝ (A w) (A (B i)) := by
    have h (k) : inner ℝ (A (B k)) (A (B i)) = if k = i then 1 else 0 :=
      orthonormal_iff_ite.mp ho k i
    calc
      _ = inner ℝ (A (∑ k, B.repr w k • B k)) (A (B i)) := by
        rw [_root_.map_sum, sum_inner]
        simp [real_inner_smul_left, h]
      _ = _ := by rw [B.sum_repr]
  rw [LinearMap.trace_eq_matrix_trace ℝ B, Matrix.trace]
  exact Finset.sum_congr rfl fun i _ => by rw [Matrix.diag_apply, LinearMap.toMatrix_apply, he]; rfl

private lemma flux_trace [FiniteDimensional ℝ D] (J : D → ℝ) (Y : D → D) (b : D)
    (hj : DifferentiableAt ℝ J b) (hy : DifferentiableAt ℝ Y b) :
    LinearMap.trace ℝ D (fderiv ℝ (fun c => J c • Y c) b).toLinearMap =
      J b * LinearMap.trace ℝ D (fderiv ℝ Y b).toLinearMap + fderiv ℝ J b (Y b) := by
  rw [fderiv_fun_smul hj hy]
  change LinearMap.trace ℝ D (J b • (fderiv ℝ Y b).toLinearMap +
    (fderiv ℝ J b).toLinearMap.smulRight (Y b)) = _
  rw [_root_.map_add, _root_.map_smul, LinearMap.trace_smulRight, smul_eq_mul]
  rfl
end

/-- Differentiate the defining gradient pairing along each
basis vector. Symmetry of the second derivative supplies exactly
the terms from the derivative of the volume density. -/
theorem native_disc_marking_flux : nativeDiscMarkingFluxContract := by
  intro E _ _ _ S U x h
  let : MeasurableSpace E := borel E
  let : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  let : CompleteSpace E := FiniteDimensional.complete ℂ E
  obtain ⟨j, K, t, μ, v, hj, hK, hu, hx, ht, hf, ha, hm, ho, hl, O, W, G, P, hc, hs⟩ := h
  refine ⟨j, K, t, μ, v, hj, hK, hu, hx, ht, hf, ha, hm, ho, hl, O, W, G, P, hc, ?_⟩
  intro a
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, hJ, h₈⟩ := hs a
  refine ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, hJ, ?_, h₈⟩
  intro A J f
  obtain ⟨Y, hy⟩ := tangent_gradient (G a) f
  have hg (b) (hb : b ∈ W a) := (h₇ b hb).1.restrict_scalars ℝ
  have hi (b) (hb : b ∈ W a) : Function.Injective (A b) := by
    unfold A
    rw [((h₇ b hb).1.differentiableAt (by decide)).fderiv_restrictScalars ℝ]
    exact (h₇ b hb).2.2.1
  refine ⟨Y, ?_⟩
  intro b hb hfb
  obtain ⟨hd, he⟩ := hy b (hg b hb) (hi b hb) hfb
  refine ⟨hd, he, ?_⟩
  intro ι _ B hB H R
  have hy' := hd.differentiableAt_one
  rw [flux_trace J Y b (hJ b hb).1.differentiableAt_one hy',
    induced_trace (A b) B hB, (hJ b hb).2.2 B hB (Y b), ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  apply tangent_diagonal (hg b hb) hfb hy' (B k)
  have ht' := (hg b hb).continuousAt.tendsto.eventually (hfb.eventually (by decide))
  filter_upwards [h₂.mem_nhds hb, ht'] with z hz hz'
  exact (hy z (hg z hz) (hi z hz) hz').2 _

end DifferentialGeometry.PDE.RicciFlow
end
