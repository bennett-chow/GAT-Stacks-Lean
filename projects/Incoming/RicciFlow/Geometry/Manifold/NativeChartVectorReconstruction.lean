/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.NativeCompactCoordinateCoframe

/-! # Reconstruction of a smooth chart vector from its actual coframe components -/
noncomputable section
open Bundle Manifold MeasureTheory Filter Function Set
open scoped Manifold ContDiff Topology ENNReal NNReal BigOperators
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.L2
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.CheegerGromovCompactness
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- Actual coframe components determine a jointly smooth vector on the original chart. -/
def nativeChartVectorReconstructionContract (q : SmoothRiemannianMetric I M)
    (α : M) (O Ω : Set Eucl) (hc : nativeCompactCoordinateCoframeContract q α O Ω) : Prop :=
  let η := hc.choose
  let ξ := fun i : Fin (Module.finrank ℝ E) =>
    Chart.chartPullback I α (fun y : Eucl => η y * y i)
  let κ := fun y : Eucl => (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
  let coordinates := fun x : M => toEuclidean (extChartAt I α x)
  let W := (extChartAt I α).source ∩ coordinates ⁻¹' Ω
  ∀ (A : Set ℝ), IsOpen A → IsOpen Ω → Ω ⊆ Chart.chartTargetEuclid (I := I) α →
    ∀ (f : Fin (Module.finrank ℝ E) → ℝ × Eucl → ℝ),
      (∀ i, ContDiffOn ℝ ∞ (f i) (A ×ˢ Ω)) →
      ∃ Z : ℝ → ∀ x : M, TangentSpace I x,
        ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
          (fun p : ℝ × M => (⟨p.2, Z p.1 p.2⟩ : TangentBundle I M)) (A ×ˢ W) ∧
        (∀ t x, Z t x = ∑ i, f i (t, coordinates x) • chartBasisVecFiber (I := I) α i x) ∧
        (∀ t ∈ A, ∀ y ∈ Ω, ∀ i,
          q.inner (κ y) (gradFun q (ξ i) (κ y)) (Z t (κ y)) = f i (t, y)) ∧
        (∀ t ∈ A, ∀ y ∈ Ω, ∀ v : TangentSpace I (κ y),
          (∀ i, q.inner (κ y) (gradFun q (ξ i) (κ y)) v = f i (t, y)) → v = Z t (κ y))

/-- Reconstruct the original chart vector using the existing geometric coframe. -/
def nativeChartVectorReconstructionProducer : Prop :=
  ∀ (q : SmoothRiemannianMetric I M) (α : M) (O Ω : Set Eucl)
    (hc : nativeCompactCoordinateCoframeContract q α O Ω),
    nativeChartVectorReconstructionContract q α O Ω hc

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- Smooth actual coframe components reconstruct a unique vector on the original chart. -/
theorem native_chart_vector_reconstruction (q : SmoothRiemannianMetric I M)
    (α : M) (O Ω : Set Eucl) (hc : nativeCompactCoordinateCoframeContract q α O Ω) :
    nativeChartVectorReconstructionContract q α O Ω hc := by
  classical
  unfold nativeChartVectorReconstructionContract
  intro η ξ κ coordinates W A _hA _hΩ hΩt f hf
  let e := trivializationAt E (TangentSpace I) α
  let F : ℝ × M → E := fun p => ∑ i, f i (p.1, coordinates p.2) • chartModelBasis E i
  let Z : ℝ → ∀ x : M, TangentSpace I x := fun t x => e.symmL ℝ x (F (t, x))
  have hbase {x : M} (hx : x ∈ W) : x ∈ e.baseSet := by
    simpa only [e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hx.1
  have hcoord : ContMDiffOn I 𝓘(ℝ, Eucl) ∞ coordinates (extChartAt I α).source :=
    by
      have hlin : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Eucl) ∞ (toEuclidean (E := E)) :=
        (toEuclidean (E := E)).contDiff.contMDiff
      simpa only [extChartAt_source, coordinates, Function.comp_def] using hlin.comp_contMDiffOn
        (contMDiffOn_extChartAt (I := I) (x := α) (n := ∞))
  have hprod : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × Eucl) ∞
      (fun p : ℝ × M => (p.1, coordinates p.2)) (A ×ˢ W) := by
    have hh : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Eucl)) ∞ (Prod.map id coordinates) (A ×ˢ W) :=
      ((contMDiffOn_id : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ id A).prodMap
      hcoord).mono (fun p hp => ⟨hp.1, hp.2.1⟩)
    exact (contMDiffOn_prod_module_iff _).mpr ((contMDiffOn_prod_iff _).mp hh)
  have hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E) ∞ F (A ×ˢ W) := by
    apply contMDiffOn_finsetSum
    intro i _hi
    exact ((hf i).contMDiffOn.comp hprod (fun p hp => ⟨hp.1, hp.2.2⟩)).smul
      contMDiffOn_const
  have hZ (t : ℝ) (x : M) :
      Z t x = ∑ i, f i (t, coordinates x) • chartBasisVecFiber (I := I) α i x := by
    simp only [Z, F, map_sum, map_smul, chartBasisVecFiber, e]
  have heZ {p : ℝ × M} (hp : p ∈ A ×ˢ W) :
      (e (⟨p.2, Z p.1 p.2⟩ : TangentBundle I M)).2 = F p := by
    dsimp only [Z]
    rw [Trivialization.symmL_apply _ (hbase hp.2)]
    exact congrArg Prod.snd (e.apply_mk_symm (hbase hp.2) (F p))
  have hκ {y : Eucl} (hy : y ∈ Ω) : coordinates (κ y) = y := by
    have hyt : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target := by
      obtain ⟨z, hz, he⟩ := hΩt hy
      rw [← he, ContinuousLinearEquiv.symm_apply_apply]
      exact hz
    dsimp only [coordinates, κ]
    rw [(extChartAt I α).right_inv hyt, ContinuousLinearEquiv.apply_symm_apply]
  have hpair : ∀ y ∈ Ω, ∀ i j,
      q.inner (κ y) (gradFun q (ξ i) (κ y)) (chartBasisVecFiber (I := I) α j (κ y)) =
        if i = j then 1 else 0 := hc.choose_spec.2.2.2.2.2.2.1
  have hrec := hc.choose_spec.2.2.2.2.2.2.2
  refine ⟨Z, ?_, hZ, ?_, ?_⟩
  · apply (e.contMDiffOn_iff (fun p hp => e.mem_source.mpr (hbase hp.2))).mpr
    exact ⟨contMDiffOn_snd, hF.congr (fun p hp => heZ hp)⟩
  · intro t _ht y hy i
    rw [hZ, hκ hy]
    simp only [map_sum, map_smul, smul_eq_mul, hpair y hy]
    simp
  · intro t _ht y hy v hv
    calc
      v = ∑ i, q.inner (κ y) (gradFun q (ξ i) (κ y)) v •
          chartBasisVecFiber (I := I) α i (κ y) := hrec y hy v
      _ = Z t (κ y) := by rw [hZ, hκ hy]; simp only [hv]

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
