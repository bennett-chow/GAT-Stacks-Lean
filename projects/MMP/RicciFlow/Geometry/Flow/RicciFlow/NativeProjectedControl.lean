/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeWeightedPairingLimit

/-! # Physical contractions controlled by the projected action -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Both estimates use the real metric and the same Hermitian projection.
The scalar need only be smooth on the specified open set. -/
def nativeProjectedControlContract (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) : Prop :=
  IsKahler g → ∀ O : Set M, IsOpen O →
    ∀ u : M → ℝ, (∀ x ∈ O, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ u x) →
    let L := laplacian (LeviCivita g) g u
    let R := fun x => 2 * tensorPair g (ricciBilinear g) (hessFun g u) x
    let H := tensorSq g (hermitianHessian g u)
    ContinuousOn L O ∧ ContinuousOn R O ∧ ∀ x ∈ O,
      L x ^ 2 ≤ (Module.finrank ℝ E : ℝ) * H x ∧
      R x ^ 2 ≤ 4 * tensorSq g (ricciBilinear g) x * H x

open private smooth_extension from RicciFlow.Geometry.Flow.RicciFlow.NativeHermitianTest
open private frame_orthonormal ortho_trace from RicciFlow.Geometry.Operator.KahlerDirichletHessian
local notation "II" => 𝓘(ℝ, E)
local notation "Met" => SmoothRiemannianMetric II M
local notation "Sc" => C^∞⟮II, M; ℝ⟯

omit [SigmaCompactSpace M] in
private lemma projected_trace (g : Met) (hg : IsKahler g) (v : Sc) (x : M) :
    ΔG g v x ^ 2 ≤ (Module.finrank ℝ E : ℝ) * tensorSq g (hermitianHessian g v) x := by
  let A := hermitianHessian g v
  let b := smoothOrthoFrameBasis g x
  have he : ΔG g v x = ∑ i, A x (b i) (b i) := by
    rw [← trace_hermitianHessian g hg v x, ortho_trace g x b (frame_orthonormal g x)]
    apply Finset.sum_congr rfl
    intro i _
    rw [g.symm, inner_raised]
  rw [he]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Fin (Module.finrank ℝ E) => (1 : ℝ)) (fun i => A x (b i) (b i))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hc
  refine hc.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  unfold tensorSq tensorPair
  apply Finset.sum_le_sum
  intro i _
  rw [sq]
  exact Finset.single_le_sum (f := fun j => A x (b i) (b j) * A x (b i) (b j))
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)

omit [SigmaCompactSpace M] in
/-- Extend locally near each point. Tracing the Hermitian projection costs
the real dimension. Contracting against Ricci costs the actual Ricci norm. -/
theorem native_projected_control (g : Met) : nativeProjectedControlContract g := by
  intro hg O ho u hu L R H
  have loc (x : M) (hx : x ∈ O) : ∃ v : Sc,
      ΔG g v =ᶠ[𝓝 x] L ∧
      (fun y => 2 * tensorPair g (ricciBilinear g) (hessFun g v) y) =ᶠ[𝓝 x] R ∧
      tensorSq g (hermitianHessian g v) x = H x := by
    obtain ⟨v, hv⟩ := smooth_extension (isCompact_singleton (x := x)) ho
      (singleton_subset_iff.mpr hx) u hu
    have he := hv x (mem_singleton _)
    refine ⟨v, ?_, ?_, ?_⟩
    · filter_upwards [he.eventuallyEq_nhds, ho.mem_nhds hx] with y hy hy'
      refine (show _ = ΔG g v y from laplacian_levi_eq g v.contMDiff y).symm.trans ?_
      exact laplacian_congr_of_eventuallyEq _ _ (v.contMDiff y) (hu y hy') hy
    · filter_upwards [he.eventuallyEq_nhds] with y hy
      simp only [R, tensorPair, hessFun_congr g hy]
    simp only [H, tensorSq, tensorPair, hermitianHessian_apply, hessFun_congr g he]
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨v, hl, _⟩ := loc x hx
    exact ((Δ_g_contMDiff g v).continuous.continuousAt.congr hl).continuousWithinAt
  · obtain ⟨v, _, hr, _⟩ := loc x hx
    exact ((continuous_const.mul (ricci_pair_smooth g hg v).continuous).continuousAt.congr
      hr).continuousWithinAt
  obtain ⟨v, hl, hr, hh⟩ := loc x hx
  rw [← hl.self_of_nhds, ← hr.self_of_nhds, ← hh]
  refine ⟨projected_trace g hg v x, ?_⟩
  rw [mul_pow, ricci_pair_hermitianHessian g hg, mul_assoc, show (2 : ℝ) ^ 2 = 4 by norm_num]
  exact mul_le_mul_of_nonneg_left (tensorPair_sq_le _ _ _ _) (by norm_num)

end DifferentialGeometry.PDE.RicciFlow
end
