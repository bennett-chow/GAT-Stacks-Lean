/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.Compactness.InverseContinuity

/-! # Covariant and contravariant entries of the actual limit metric -/

noncomputable section
open Set Filter Metric Manifold
open scoped Topology ContDiff Manifold Matrix NNReal
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Tensor.Coordinates

variable {n : ℕ} {r m L : ℝ}

def limitEntry (G : C(coordinateBall n r, MetricCoefficients n)) (l t : ModelIndex n) :
    Coordinates n → ℝ :=
  parameterScalar (fun z => G z (modelBasis n l) (modelBasis n t))

def limitMatrix (G : C(coordinateBall n r, MetricCoefficients n)) (x : Coordinates n) :
    Matrix (ModelIndex n) (ModelIndex n) ℝ := Matrix.of fun a b => limitEntry G a b x

def limitInverseEntry (G : C(coordinateBall n r, MetricCoefficients n)) (l t : ModelIndex n)
    (x : Coordinates n) : ℝ :=
  (limitMatrix G x)⁻¹ l t

theorem lipschitzOnWith_limitEntry {G : C(coordinateBall n r, MetricCoefficients n)} {C : ℝ≥0}
    (hG : LipschitzWith C G) (l t : ModelIndex n) :
    LipschitzOnWith (‖modelBasis n t‖₊ * (‖modelBasis n l‖₊ * C)) (limitEntry G l t)
      (ball 0 r) := by
  have h1 := (ContinuousLinearMap.lipschitzWith_apply (σ₁₂ := RingHom.id ℝ)
    (F := Coordinates n →L[ℝ] ℝ) (modelBasis n l)).comp hG
  have h2 := (ContinuousLinearMap.lipschitzWith_apply (σ₁₂ := RingHom.id ℝ)
    (F := ℝ) (modelBasis n t)).comp h1
  intro x hx y hy
  let z : coordinateBall n r := ⟨x, hx⟩
  let w : coordinateBall n r := ⟨y, hy⟩
  change edist (parameterScalar _ (z : Coordinates n)) (parameterScalar _ (w : Coordinates n)) ≤ _
  have hh := h2 z w
  have hdist : edist z w = edist x y := rfl
  simpa only [parameterScalar_apply, Function.comp_apply, hdist] using hh

variable {M : ℕ → Type*}
    [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Coordinates n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
    {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)} {o : ∀ i, M i}
    {φ : ∀ i, OpenPartialHomeomorph (Coordinates n) (M i)}
    {G : C(coordinateBall n r, MetricCoefficients n)} {σ : ℕ → ℕ}

theorem tendsto_chartEntries_at (h : ∀ i, IsEllipticChart (g i) m L (o i) r (φ i))
    (hc : ∀ K : Set (coordinateBall n r), IsCompact K → TendstoUniformlyOn
      (fun i (z : coordinateBall n r) =>
        pullbackMetricCoefficients (g (σ i)) (φ (σ i)) (z : Coordinates n)) G atTop K)
    {x : Coordinates n} (hx : x ∈ ball 0 r) (l t : ModelIndex n) :
    Tendsto (fun i => parameterScalar ((h (σ i)).chart.metricEntry l t) x) atTop
      (𝓝 (limitEntry G l t x)) ∧
    Tendsto (fun i => parameterScalar ((h (σ i)).chart.inverseEntry l t) x) atTop
      (𝓝 (limitInverseEntry G l t x)) := by
  let z : coordinateBall n r := ⟨x, hx⟩
  let Q (i : ℕ) : Matrix (ModelIndex n) (ModelIndex n) ℝ := fun a b =>
    (h (σ i)).chart.metricEntry a b z
  let A (i : ℕ) : Matrix (ModelIndex n) (ModelIndex n) ℝ := fun a b =>
    (h (σ i)).chart.inverseEntry a b z
  let Q' := limitMatrix G x
  have hq (a b) : Tendsto (fun i => Q i a b) atTop (𝓝 (Q' a b)) := by
    have hh := (hc {z} isCompact_singleton).tendsto_at (mem_singleton z)
    have hlin := ((continuous_id (X := MetricCoefficients n)).clm_apply
      (continuous_const (y := modelBasis n a))
      |>.clm_apply (continuous_const (y := modelBasis n b)))
    have hL := hlin.continuousAt.tendsto.comp hh
    simp only [Q', limitMatrix, Matrix.of_apply, limitEntry, parameterScalar, dite_eq_left hx]
    simpa only [Q, IsChart.metricEntry_eq_evaluation, Function.comp_def, id_eq] using hL
  have ha (a b) : CauchySeq (fun i => A i a b) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := chartEntries_uniformCauchyOn h hc (K := {x}) isCompact_singleton
      (singleton_subset_iff.mpr hx) (half_pos hε)
    refine ⟨N, fun i hi j hj => ?_⟩
    have hh := (hN i hi j hj x (mem_singleton x) a b).2
    change |parameterScalar _ (z : Coordinates n) - parameterScalar _ (z : Coordinates n)| ≤ _ at hh
    simpa only [Real.dist_eq, parameterScalar_apply, A] using hh.trans_lt (half_lt_self hε)
  choose A' ha' using fun a b => cauchySeq_tendsto_of_complete (ha a b)
  let B : Matrix (ModelIndex n) (ModelIndex n) ℝ := Matrix.of A'
  have hinv : Q' * B = 1 := by
    ext a b
    have hh := tendsto_finsetSum Finset.univ fun j _ => (hq a j).mul (ha' j b)
    apply tendsto_nhds_unique hh
    have heq (i) : ∑ j, Q i a j * A i j b = (1 : Matrix (ModelIndex n) (ModelIndex n) ℝ) a b :=
      congrArg (fun W : Matrix (ModelIndex n) (ModelIndex n) ℝ => W a b)
        ((h (σ i)).chart.entries_inverse z).1
    simpa only [heq] using (tendsto_const_nhds (f := atTop (α := ℕ))
      (x := (1 : Matrix (ModelIndex n) (ModelIndex n) ℝ) a b))
  change Tendsto (fun i => parameterScalar _ (z : Coordinates n)) _ _ ∧
    Tendsto (fun i => parameterScalar _ (z : Coordinates n)) _ _
  simp only [parameterScalar_apply]
  refine ⟨hq l t, ?_⟩
  change Tendsto (fun i => A i l t) atTop (𝓝 (Q'⁻¹ l t))
  rw [Matrix.inv_eq_right_inv hinv]
  exact ha' l t

end DifferentialGeometry.HarmonicRadius
