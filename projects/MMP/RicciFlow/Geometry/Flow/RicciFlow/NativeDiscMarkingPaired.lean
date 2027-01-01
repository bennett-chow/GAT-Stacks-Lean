/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingFlux

/-! # Complex cancellation in the induced divergence -/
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

/-- The ambient tangential trace is the parameter divergence
divided by the real induced density on the regular piece. -/
def nativeDiscMarkingDivergence {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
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
         (∀ b ∈ W a, ContDiffAt ℝ 1 J b ∧ 0 < J b) ∧
         ∀ f : E → ℝ, ∃ Y : D → D, ∀ b ∈ W a, G a b ∈ K →
           ContDiffAt ℝ 2 f (G a b) →
           ContDiffAt ℝ 1 Y b ∧
           (∀ w, inner ℝ (A b (Y b)) (A b w) = fderiv ℝ f (G a b) (A b w)) ∧
           LinearMap.trace ℝ D (fderiv ℝ (fun c => J c • Y c) b).toLinearMap =
             J b * nativeDiscPlaneTrace v f (G a b)) ∧
        μ.restrict (O a) = Measure.map (G a)
          ((volume.restrict (W a ∩ G a ⁻¹' K)).withDensity
            (fun b => ENNReal.ofReal (LinearMap.normDet (𝕜 := ℝ)
              (U := D) (V := E) (fderiv ℝ (G a) b).toLinearMap)))

/-- Pair real directions using the prescribed complex frame.
Cancel the normal contribution without assuming minimality. -/
def nativeDiscMarkingPairedContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (S U : Set E) (x : E), nativeDiscMarkingGradient S U x → nativeDiscMarkingDivergence S U x

open private rotation_cancel from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPullback

section
variable {j : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
local notation "D" => EuclideanSpace ℂ (Fin j)

private lemma real_pairs (v : Fin j → F) (ho : Orthonormal ℂ v) :
    letI : InnerProductSpace ℝ F := InnerProductSpace.rclikeToReal ℂ F
    Orthonormal ℝ (Sum.elim v (fun i => Complex.I • v i)) := by
  let : InnerProductSpace ℝ F := InnerProductSpace.rclikeToReal ℂ F
  rw [orthonormal_iff_ite] at ho ⊢
  intro i k
  change (inner ℂ _ _).re = _
  cases i <;> cases k <;>
    simp [inner_smul_left, inner_smul_right, ho, apply_ite]

private lemma paired_basis (L : D →L[ℂ] F) (v : Fin j → F) (ho : Orthonormal ℂ v)
    (hs : Submodule.span ℂ (range v) = LinearMap.range L.toLinearMap) :
    letI : InnerProductSpace ℝ F := InnerProductSpace.rclikeToReal ℂ F
    ∃ B : Module.Basis (Fin j ⊕ Fin j) ℝ D,
      Orthonormal ℝ (fun i => L (B i)) ∧
      ∀ i, L (B (.inl i)) = v i ∧ B (.inr i) = Complex.I • B (.inl i) := by
  let : InnerProductSpace ℝ F := InnerProductSpace.rclikeToReal ℂ F
  have hex (i) : ∃ w, L w = v i := by
    change v i ∈ LinearMap.range L.toLinearMap
    rw [← hs]
    exact Submodule.subset_span (mem_range_self i)
  choose w hw using hex
  let e := Sum.elim w (fun i => Complex.I • w i)
  have he : (fun i => L (e i)) = Sum.elim v (fun i => Complex.I • v i) := by
    ext i
    cases i <;> simp [e, hw]
  have h : Orthonormal ℝ (fun i => L (e i)) := he.symm ▸ real_pairs v ho
  have hi : LinearIndependent ℝ e :=
    LinearIndependent.of_comp (L.restrictScalars ℝ).toLinearMap h.linearIndependent
  have hd : Fintype.card (Fin j ⊕ Fin j) = Module.finrank ℝ D := by
    rw [← Module.finrank_mul_finrank ℝ ℂ D]
    simp [two_mul]
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' e hi hd, ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank']
  exact ⟨h, fun i => ⟨hw i, rfl⟩⟩
end

/-- Lift the actual complex frame to a paired parameter basis.
Each pair of normal contributions cancels before integration. -/
theorem native_disc_marking_paired : nativeDiscMarkingPairedContract := by
  intro E _ _ _ S U x h
  let : MeasurableSpace E := borel E
  let : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  obtain ⟨j, K, t, μ, v, hj, hK, hu, hx, ht, hf, ha, hm, ho, hl, O, W, G, P, hc, hs⟩ := h
  refine ⟨j, K, t, μ, v, hj, hK, hu, hx, ht, hf, ha, hm, ho, hl, O, W, G, P, hc, ?_⟩
  intro a
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, hJ, hY, h₈⟩ := hs a
  refine ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, ?_, h₈⟩
  intro A J
  refine ⟨fun b hb => ⟨(hJ b hb).1, (hJ b hb).2.1⟩, ?_⟩
  intro f
  obtain ⟨Y, hy⟩ := hY f
  refine ⟨Y, ?_⟩
  intro b hb hk hfb
  obtain ⟨hd, he, hdiv⟩ := hy b hb hfb
  refine ⟨hd, he, ?_⟩
  have hz : G a b ∈ S ∩ O a := by rw [← h₃]; exact ⟨b, hb, rfl⟩
  have hg := (h₇ b hb).1
  obtain ⟨B, hB, hpair⟩ := paired_basis _ _ (ho _ ⟨hk, hz.1⟩) ((h₇ b hb).2.2.2 hk)
  have hA (w) : A b w = fderiv ℂ (G a) b w := by
    unfold A
    rw [(hg.differentiableAt (by decide)).fderiv_restrictScalars ℝ]
    rfl
  have hB' : Orthonormal ℝ (fun i => A b (B i)) := by simp only [hA]; exact hB
  change LinearMap.trace ℝ _ (fderiv ℝ (fun c => J c • Y c) b).toLinearMap = _
  rw [hdiv B hB']
  congr 1
  dsimp only [nativeDiscPlaneTrace, nativeDiscLevi]
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hrot : fderiv ℝ A b (Complex.I • B (.inl i)) (Complex.I • B (.inl i)) =
      -fderiv ℝ A b (B (.inl i)) (B (.inl i)) := rotation_cancel (G a) b _ hg
  rw [(hpair i).2, hrot, hA (Complex.I • B (.inl i)), hA (B (.inl i)),
    _root_.map_smul, (hpair i).1, map_neg, inner_neg_right]
  ring

end DifferentialGeometry.PDE.RicciFlow
end
