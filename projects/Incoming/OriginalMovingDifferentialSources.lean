/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeMovingDifferential
import OriginalVectorGreenSources

/-! # Exact pairing balance for a physical heat solution and a reversed density -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

open DifferentialGeometry.Integral.DivergenceTheorem

open DifferentialGeometry.Geometry.Connection

/-- The endpoint difference in forward time is the negative integrated cutoff error. -/
def nativeExactPairBalanceContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S →
  ∀ (c T : ℝ) (W : ℝ → ∀ x : M, TangentSpace I x),
  ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
    (fun p : ℝ × M => (⟨p.2, W p.1 p.2⟩ : TangentBundle I M)) (Ioo (0 : ℝ) T ×ˢ univ) →
  nativeExactPairRate S.family.metric c T W →
  ∀ U : Set ℝ, IsOpen U → U ⊆ D.regular → U ⊆ Ioo (c - T) c →
    ∀ u : ℝ → C^∞⟮I, M; ℝ⟯,
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (U ×ˢ (univ : Set M)) →
    (∀ t ∈ U, ∀ x, HasDerivAt (fun s => u s x) (ΔG (S.family.metric t) (u t) x) t) →
    ∀ a b : ℝ, 0 < b → (∀ r ∈ Icc 0 b, a + r ∈ U) →
    ∀ χ : C^∞⟮I, M; ℝ⟯, HasCompactSupport χ →
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure I M (g t)
    let P : ℝ → M → ℝ := fun t x => mfderiv I 𝓘(ℝ) (u t) x (W (c - t) x)
    let B := fun t y => gradFun (g t) (u t) y
    let R := fun t x => ΔG (g t) χ x * P t x + 2 * (g t).inner x
      ((LeviCivita (g t)).toFun (B t) x (gradFun (g t) χ x)) (W (c - t) x)
    let F := fun t => ∫ x, χ x * P t x ∂μ t
    let A := fun r => ∫ x, R (a + r) x ∂μ (a + r)
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => P p.1 p.2) (U ×ˢ (univ : Set M)) ∧
    (∀ t ∈ U, Integrable (R t) (μ t)) ∧
    Integrable A (timeMeasure b) ∧ (∫ r, A r ∂timeMeasure b) = F a - F (a + b)

/-- The skew term disappears with the volume derivative on the same proper interval. -/
theorem native_exact_pair_balance {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeExactPairBalanceContract S := by
  intro hS c T W hw hr U ho hj hU u hu hd a b hb ha χ hs g μ P B R F A
  let Y := fun t => W (c - t)
  have hrev : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun p : ℝ × M => (c - p.1, p.2)) :=
    (contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd
  have hy : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => (⟨p.2, Y p.1 p.2⟩ : TangentBundle I M)) (U ×ˢ univ) := by
    refine hw.comp hrev.contMDiffOn ?_
    intro p hp
    have ht := hU hp.1
    exact ⟨⟨by dsimp only; linarith only [ht.2], by dsimp only; linarith only [ht.1]⟩, hp.2⟩
  obtain ⟨hp, hI, hi, ht⟩ :=
    native_moving_differential S hS U ho hj u Y hu hy a b hb ha χ hs
  let G := fun t x => χ x * (deriv (fun s => P s x) t - metricScalarAt (g t) x * P t x)
  have hsp (t : ℝ) (h : t ∈ U) : Integrable (R t) (μ t) ∧
      (∫ x, R t x ∂μ t) = -(∫ x, G t x ∂μ t) := by
    have H : Integrable (fun x => G t x + R t x) (μ t) ∧
        (∫ x, G t x + R t x ∂μ t) = 0 :=
      native_exact_pair_green g c T W hw hr U ho hU u hu hd t h χ hs
    have hg : Integrable (G t) (μ t) := hI t h
    have hR : Integrable (R t) (μ t) := by
      have hsum : Integrable (G t + R t) (μ t) := H.1
      simpa only [add_sub_cancel_left] using hsum.sub hg
    have he := H.2
    rw [integral_add hg hR] at he
    exact ⟨hR, eq_neg_of_add_eq_zero_left ((add_comm _ _).trans he)⟩
  have he : A =ᵐ[timeMeasure b] fun r => -(∫ x, G (a + r) x ∂μ (a + r)) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := b))]
      with r hr'
    exact (hsp _ (ha r hr')).2
  refine ⟨hp, fun t h => (hsp t h).1, hi.neg.congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_neg]
  change -(∫ r, ∫ x, G (a + r) x ∂μ (a + r) ∂timeMeasure b) = F a - F (a + b)
  exact (congrArg Neg.neg ht).trans (neg_sub _ _)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms
  native_exact_pair_balance))


end DifferentialGeometry.PDE.RicciFlow
end
