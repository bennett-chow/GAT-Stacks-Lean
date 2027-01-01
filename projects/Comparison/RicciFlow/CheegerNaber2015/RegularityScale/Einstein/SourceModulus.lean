/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularityScale.Einstein.MetricEquation
import RicciFlow.CheegerNaber2015.RegularityScale.Einstein.ChartSchauder

/-! # Uniform Hölder control of the covariant Einstein Poisson forcing -/

noncomputable section
open Set Metric Manifold
open scoped Topology ContDiff Manifold NNReal
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Connection Geometry.Curvature
  Tensor.Coordinates Tensor0SBundle

theorem UniformHolderBound.restrictDomain {X T F : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup F] {α : ℝ≥0} {K S : Set X} {f : T → X → F}
    (h : UniformHolderBound α (fun s (x : K) => f s x)) (hS : S ⊆ K) :
    UniformHolderBound α (fun s (x : S) => f s x) := by
  obtain ⟨M, C, hM, hC⟩ := h
  exact ⟨M, C, fun s x => hM s ⟨x, hS x.property⟩,
    fun s x y => hC s ⟨x, hS x.property⟩ ⟨y, hS y.property⟩⟩

variable {n : ℕ} [NeZero (Module.finrank ℝ (Coordinates n))] {r m L : ℝ} {M : ℕ → Type*}
    [∀ s, TopologicalSpace (M s)] [∀ s, ChartedSpace (Coordinates n) (M s)]
    [∀ s, IsManifold (𝓡 n) ∞ (M s)] [∀ s, T2Space (M s)] [∀ s, SigmaCompactSpace (M s)]
    {g : ∀ s, SmoothRiemannianMetric (𝓡 n) (M s)} {o : ∀ s, M s}
    {φ : ∀ s, OpenPartialHomeomorph (Coordinates n) (M s)} {c : ℕ → ℝ}
local notation "E" => Coordinates n
local notation "Idx" => ModelIndex n
local notation "U" => ball (0 : E) r

omit [NeZero (Module.finrank ℝ (Coordinates n))] [∀ s, SigmaCompactSpace (M s)] in
theorem IsEllipticChart.abs_covariant_le {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Coordinates n) X] [IsManifold (𝓡 n) ∞ X] [T2Space X]
    {g : SmoothRiemannianMetric (𝓡 n) X} {o : X} {φ : OpenPartialHomeomorph (Coordinates n) X}
    (h : IsEllipticChart g m L o r φ) (i j : Idx) {x : E} (hx : x ∈ U) :
    |h.chart.covariant i j x| ≤ coordinateMetricBound n L := by
  let z : coordinateBall n r := ⟨x, hx⟩
  change |parameterScalar _ (z : E)| ≤ _
  rw [parameterScalar_apply]
  simpa only [chartGramMatrix_apply, chartBasisVecFiber_coordinateBall, IsChart.metricEntry] using
    h.chart.chartGram_bound h.ellipticity z i j

theorem uniformHolderBound_covariant_firstJet (hr : r ≤ 1)
    (h : ∀ s, IsEllipticChart (g s) m L (o s) r (φ s)) {N : ℝ}
    (hR : ∀ s (z : coordinateBall n r),
      Real.sqrt (normSq0S (g s) (φ s z) 2 (metricRicciAt (g s) (φ s z))) ≤ N)
    {α : ℝ≥0} (hα : 0 < α) (ha : α < 1) {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U)
    (i j : Idx) : UniformHolderBound α (fun s (x : K) => (h s).chart.covariant i j x) ∧
      UniformHolderBound α (fun s (x : K) => fderiv ℝ ((h s).chart.covariant i j) x) := by
  let Q s i j := (h s).chart.covariant i j
  have hs s := contDiffOn_parameterScalar ((h s).chart.contMDiff_metricEntry i j)
  obtain ⟨D, hD⟩ := exists_norm_fderiv_bound_of_partials (u := fun s => Q s i j) (V := U)
    (fun a => boundedScalarFamilyOn_of_le
      (fun s x hx => (h s).chart.partial_metricEntry_bound ⟨x, hx⟩ i j a))
  have hLip s : LipschitzOnWith D (Q s i j) U :=
    (convex_ball 0 r).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun x hx => ((hs s).contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp))
      (fun x hx => hD s x hx)
  obtain ⟨C, hC⟩ := exists_holderOnWith_chartMetric_fderiv hr h hR hK hKU hα ha i j
  exact ⟨uniformHolderBound_of_lipschitzOn hK.isBounded ha.le (fun s => (hLip s).mono hKU)
    (fun s _ hx => (h s).abs_covariant_le i j (hKU hx)),
    uniformHolderBound_of_holderOn hC (fun s x hx => hD s x (hKU hx))⟩

theorem uniformHolderBound_einsteinMetricSource (hr : r ≤ 1)
    (h : ∀ s, IsEllipticChart (g s) m L (o s) r (φ s))
    (hE : ∀ s, HasEinsteinConstantOn (g s) (φ s '' U) (c s)) {N : ℝ} (hc : ∀ s, |c s| ≤ N)
    {α : ℝ≥0} (hα : 0 < α) (ha : α < 1) {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U)
    (i j : Idx) : UniformHolderBound α (fun s (x : K) => einsteinMetricSource (c s)
      (h s).chart.covariant (h s).chart.principal (h s).chart.parameterConnection i j x) := by
  let Q s := (h s).chart.covariant
  let A s := (h s).chart.principal
  let Γ s := (h s).chart.parameterConnection
  have hR s (z : coordinateBall n r) : Real.sqrt (normSq0S (g s) (φ s z) 2
      (metricRicciAt (g s) (φ s z))) ≤ N * Real.sqrt (Module.finrank ℝ E) := by
    rw [(hE s).sqrt_normSq_ricci ⟨(z : E), z.property, rfl⟩]
    exact mul_le_mul_of_nonneg_right (hc s) (Real.sqrt_nonneg _)
  have hQ := uniformHolderBound_covariant_firstJet hr h hR hα ha hK hKU
  have hA := uniformHolderBound_principal h ha.le hK.isBounded hKU
  have hΓ := uniformHolderBound_connection hr h hR hα ha hK hKU
  have hDQ (i j a : Idx) : UniformHolderBound α (fun s (x : K) => partialDeriv a (Q s i j) x) :=
    (hQ i j).2.clm (ContinuousLinearMap.apply ℝ ℝ (modelBasis n a))
  have hDA (i j a : Idx) : UniformHolderBound α (fun s (x : K) => partialDeriv a (A s i j) x) := by
    have hId s (x : K) := (h s).chart.partial_principal (hKU x.property) a i j
    have hpoly := (uniformHolderBound_const (-1 : ℝ)).mul
      (uniformHolderBound_sum fun l => uniformHolderBound_sum fun b =>
        ((hA i l).mul (hDQ l b a)).mul (hA b j))
    simp only [neg_one_mul] at hpoly
    change UniformHolderBound α (fun s (x : K) => partialDeriv a ((h s).chart.principal i j) x)
    simp_rw [fun s (x : K) => hId s x]
    exact hpoly
  have hconst : UniformHolderBound α (fun s (_ : K) => c s) :=
    ⟨N.toNNReal, 0, fun s _ => (hc s).trans (Real.le_coe_toNNReal _), fun _ => HolderWith.const⟩
  have hG (i a b : Idx) : UniformHolderBound α (fun s (x : K) =>
      parameterGradientPair (A s) (Q s i a) (A s a b) x) :=
    uniformHolderBound_sum fun l => uniformHolderBound_sum fun k =>
      ((hA l k).mul (hDQ i a l)).mul (hDA a b k)
  have hH (i j : Idx) : UniformHolderBound α (fun s (x : K) =>
      inverseHessianPairing (A s) (Γ s) i j x) :=
    uniformHolderBound_sum fun a => uniformHolderBound_sum fun b =>
      uniformHolderBound_sum fun l => uniformHolderBound_sum fun k =>
        (((hA a l).mul (hA b k)).mul (hΓ a b i)).mul (hΓ l k j)
  have h₂ : UniformHolderBound α (fun (_ : ℕ) (_ : K) => (2 : ℝ)) := uniformHolderBound_const 2
  have hsum := uniformHolderBound_sum fun b => (uniformHolderBound_sum fun a =>
    (((hQ i a).1.mul ((h₂.mul (hH a b)).add (h₂.mul (hconst.mul (hA a b))))).add
      (h₂.mul (hG i a b)))).mul (hQ b j).1
  simpa only [einsteinMetricSource, Q, A, Γ, neg_one_mul] using
    (uniformHolderBound_const (-1 : ℝ)).mul hsum

end DifferentialGeometry.HarmonicRadius
