/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Analysis.Sobolev.ScalarH10PositiveTests

/-! Compact nonnegative Lipschitz data vanishing outside an open ball as actual H¹₀ tests. -/

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.Measure Integral.L2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The H¹ representative of a compact nonnegative Lipschitz function vanishing off U
belongs to the closure of compact smooth tests in U. -/
theorem mem_scalarH10_of_nonnegative_compact_lipschitz (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} {L : ℝ≥0} {U : Set M}
    (hf : ∀ x y, edist (f x) (f y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (hc : HasCompactSupport f) (hpos : ∀ x, 0 ≤ f x) (hout : ∀ x ∉ U, f x = 0)
    (v : TensorH1Compl g 0 0)
    (hv : (tensorH1ScalarLpNoncompact g v : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g] f) :
    v ∈ scalarH10 g U := by
  obtain ⟨W, C, hn, hs, _, ht⟩ := exists_scalarH10_lipschitz_datum_positive_tests g U
    hf hc (fun x hx => (hout x hx).le) v hv 0
  let P := scalarH10 g U
  let J := tensorH1ScalarLpNoncompact g
  let A := J.comp P.subtypeL
  let z (i : ℕ) : P := ⟨smoothToTensorH1Compl g 0 0 (W i), smooth_mem_scalarH10 g (hs i)⟩
  obtain ⟨w, hw, _, _⟩ := Analysis.InnerProductSpace.exists_preimage_of_bounded_graph_limit_le A
    (0 : P →L[ℝ] ℝ) z hn ht (fun _ => (le_refl 0))
  suffices h : (w : TensorH1Compl g 0 0) = v by exact h ▸ w.property
  apply tensorH1ScalarLpNoncompact_injective g
  apply Lp.ext
  change (A w : M → ℝ) =ᵐ[_] J v
  rw [hw]
  have hrep := (LipschitzWith.id.max_const (0 : ℝ)).coeFn_compLp (max_self (0 : ℝ)) (J v)
  simp only [ZeroMemClass.coe_zero, add_zero] at *
  filter_upwards [hrep, hv] with x hx hfx
  have hxpos : 0 ≤ J v x := (hpos x).trans_eq hfx.symm
  simpa only [Function.comp_def, id_eq, max_eq_left hxpos] using hx

end DifferentialGeometry
