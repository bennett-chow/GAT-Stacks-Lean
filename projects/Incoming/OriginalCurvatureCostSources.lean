/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCurvatureCost
import OriginalDiagonalRicciActionSources

/-! # Heat from affine geometry without a curvature action input -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, E)

/-- Only spatial log hypotheses, volume bounds, the affine path and
a scalar lower bound precede the construction of the physical heat. -/
def nativeVarianceFromGeometryContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (α T B : ℝ) (φ v : ℝ → C^∞⟮II, M; ℝ⟯),
    0 ≤ B → nativeAffinePotentialPath S α T φ v →
    (∀ t ∈ Ioo α T, ∀ x, -B ≤ S.scalar t x) →
    let g := S.family.metric
    let m := fun t => riemannianVolumeMeasure II M (g t)
    (∀ s b : ℝ, α < s → s < b → b < T →
      slabLogLaplacian S s (b - s) ∧
      (∃ L : C^∞⟮II, M; ℝ⟯, exceptionalSlabBounds S s (b - s) L) ∧
      ∃ (W : TopologicalSpace.Opens M) (L : M → ℝ) (A V : ℝ),
        nativeProperLog (E := E) W L ∧ 0 ≤ A ∧
        (∀ t ∈ Icc s b, IsFiniteMeasure (m t) ∧ (m t).real univ ≤ V ∧
          ∀ x ∈ (W : Set M), laplacian (LeviCivita (g t)) (g t) L x ≤ A) ∧
        (∀ᵐ r ∂volume.restrict (Ioo 0 (b - s)),
          (∀ x ∈ (W : Set M), ∀ Y, 0 ≤ hermitianHessian (g (s + r)) L x Y Y) ∧
          (∀ᵐ x ∂m (s + r), x ∈ (W : Set M)))) →
    nativeVarianceGeometry S α T ∧
    ∀ s : ℝ, α < s → s < T →
    (∀ (N : ℝ) (f : M → ℝ), Continuous f → 0 ≤ N → (∀ x, |f x| ≤ N) →
      ∃ U, nativeContinuousHeat S s T U ∧ U s = f ∧
        (∀ t ∈ Ico s T, ∀ x, |U t x| ≤ N) ∧
        ∀ V, nativeContinuousHeat S s T V → V s = f → EqOn U V (Ico s T)) ∧
    (PreconnectedSpace M → ∀ q C : ℝ, 1 < q → 0 < C →
      (∀ t ∈ Ioo s T, nativeSupportAll (S.family.metric t) (1 - 1 / q) C) →
      ∃ K : ℝ, 0 < K ∧ nativeScalarSmoothing S s T
        (fun r t => K / (t - r) ^ (q / (q - 1))) (fun r => K / (T - r) ^ (q / (q - 1))))

open Tensor0SBundle
open private ricci_square from RicciFlow.Geometry.Flow.RicciFlow.NativeDirichletEnergyLimit
open private real_trace_bound from OriginalRicciTruncationSources

private lemma curvature_integral {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) (hS : IsSolutionOn S)
    {s b L : ℝ} (hr : Icc s b ⊆ D.regular) :
    let g := S.family.metric
    let μ := fun r => riemannianVolumeMeasure II M (g (s + r))
    let A := fun t x => tensorSq (g t) (ricciBilinear (g t)) x
    nativeActionBound (timeMeasure (b - s)) μ (fun r x => 2 * A (s + r) x) L →
    slabAction S s (b - s) (fun t x => metricScalarAt (g t) x ^ 2 / 2 + A t x) := by
  intro g μ A h
  let R := fun t x => 2 * normSq0S (g t) x 2 (S.ricci t x)
  have he : R = fun t x => 2 * A t x := by
    funext t x
    exact congrArg (2 * ·) (ricci_square (g t) x)
  let n : ℝ := Module.finrank ℝ E
  have hn : 0 ≤ n := by unfold n; positivity
  obtain ⟨hc, ha⟩ := native_curvature_cost S hS
  apply ha s b L (n + 1) hr (by positivity)
  · change nativeActionBound _ μ (fun r => R (s + r)) L
    rw [he]
    exact h
  · have hs := ((scalar_joint S hS).continuousOn.pow 2).div_const 2
    apply ((hs.add (hc.div_const 2)).mono (prod_mono hr (Subset.refl _))).congr
    intro p _
    change S.scalar p.1 p.2 ^ 2 / 2 + A p.1 p.2 = S.scalar p.1 p.2 ^ 2 / 2 + R p.1 p.2 / 2
    rw [he]
    ring
  · intro t _ x
    change metricScalarAt (g t) x ^ 2 / 2 + A t x ∈ Icc 0 ((n + 1) * R t x)
    rw [he]
    have hx : 0 ≤ A t x := tensorSq_nonneg _ _ _
    have ht : metricScalarAt (g t) x ^ 2 ≤ n * A t x := real_trace_bound (g t) x
    exact ⟨by positivity, by nlinarith only [ht, hx, mul_nonneg hn hx]⟩

/-- The original moving curvature cost follows before any scalar heat,
kernel density, or weighted heat identity has been used. -/
theorem native_variance_from_geometry {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeVarianceFromGeometryContract S := by
  intro hS α T B φ v hB ha hl g m hlog
  have hg : nativeVarianceGeometry S α T := by
    refine ⟨ha.1, ?_⟩
    intro s b hα hs hb
    obtain ⟨hL, he, W, L, A, V, hp, hA, hV, hW⟩ := hlog s b hα hs hb
    have hj : Icc s b ⊆ Ioo α T :=
      fun _ ht => ⟨hα.trans_le ht.1, ht.2.trans_lt hb⟩
    have hv : slabVolumeBound S s (b - s) V := by
      intro r hr
      have h := hV (s + r) ⟨le_add_of_nonneg_right hr.1, by linarith [hr.2]⟩
      exact ⟨h.1, h.2.1⟩
    obtain ⟨d, hbd, hd⟩ := exists_between hb
    obtain ⟨Z, hz⟩ := native_physical_ricci_action S hS α s b d T B V φ v hα hs hbd hd
      hB ha hL hv (fun t ht => hl t ⟨ht.1, ht.2.trans hd⟩)
    obtain ⟨hx, ht⟩ := curvature_integral S hS (L := Z) (hj.trans ha.1) hz
    have hm : volume.restrict (Ioo 0 (b - s)) ≤ timeMeasure (b - s) :=
      Measure.restrict_mono Ioo_subset_Icc_self le_rfl
    refine ⟨?_, hL, he, B, hB, fun t h => hl t (hj (Ioo_subset_Icc_self h))⟩
    refine ⟨fun t h => ha.2.1 t (hj (Ioo_subset_Icc_self h)), ht.mono_measure hm,
      W, L, A, V, hp, hA, hV, ?_⟩
    filter_upwards [ae_mono hm hx, hW] with r h₁ h₂
    exact ⟨h₁, h₂⟩
  refine ⟨hg, ?_⟩
  intro s hα hs
  obtain ⟨hu, hk⟩ := native_heat_from_geometry S hS α s T hα hs hg
  exact ⟨hu, fun h q C hq hC => hk h q C B hq hC hB
    (fun t ht => hl t ⟨hα.trans ht.1, ht.2⟩)⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_variance_from_geometry))

end DifferentialGeometry.PDE.RicciFlow
end
