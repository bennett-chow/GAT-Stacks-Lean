/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeHeatProductLimit

/-! # Weak derivatives and heat equation of the same strong limit -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis
variable {n : ℕ}
local notation "P" => ℝ × EuclideanSpace ℝ (Fin n)
local notation "F" => P → ℝ
local notation "e" => (fun i : Fin n => jetDirection (some i))
local notation "ν" => (volume.prod (volume : Measure (EuclideanSpace ℝ (Fin n))))

/-- Interior strong convergence of the spatial derivatives and distributional heat equation. -/
def nativeHeatWeakLimitContract (Ω : Set P) : Prop :=
  IsOpen Ω → ∀ V : Set P, IsOpen V → IsCompact (closure V) → closure V ⊆ Ω →
    ∀ (ρ : F) (A : Fin n → Fin n → F),
    ContDiffOn ℝ ∞ ρ Ω → (∀ i j, ContDiffOn ℝ ∞ (A i j) Ω) →
    (∃ C : ℝ, 0 < C ∧ ∀ u v : F, ContDiffOn ℝ ∞ u Ω → ContDiffOn ℝ ∞ v Ω →
      (∀ p ∈ Ω, nativeChartHeatResidual ρ A u p = 0) →
      (∀ p ∈ Ω, nativeChartHeatResidual ρ A v p = 0) →
      IntegrableOn (fun p => (u p - v p) ^ 2) Ω ν →
      ∀ i, (∫ p in V, (fderiv ℝ u p (e i) - fderiv ℝ v p (e i)) ^ 2 ∂ν) ≤
        C * ∫ p in Ω, (u p - v p) ^ 2 ∂ν) →
    ∀ (μ μ₀ : Measure P), μ = (ν).restrict Ω → μ₀ = (ν).restrict V →
    ∀ (z : Lp ℝ 2 μ) (u : ℕ → Lp ℝ 2 μ) (w : ℕ → F),
      Tendsto u atTop (𝓝 z) →
      (∀ᶠ k in atTop, (u k : F) =ᵐ[μ] w k ∧ ContDiffOn ℝ ∞ (w k) Ω ∧
        ∀ p ∈ Ω, nativeChartHeatResidual ρ A (w k) p = 0) →
      ∃ (v : Lp ℝ 2 μ₀) (D : Fin n → Lp ℝ 2 μ₀),
        (v : F) =ᵐ[μ₀] z ∧
        (∀ i, HasProductWeakDerivative μ₀ V (D i) v (some i)) ∧
        (∀ φ : F, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
          (∫ p, v p * nativeChartHeatDual ρ A φ p ∂μ₀) = 0) ∧
        ∀ i, ∃ d : ℕ → Lp ℝ 2 μ₀, Tendsto d atTop (𝓝 (D i)) ∧
          ∀ᶠ k in atTop, (d k : F) =ᵐ[μ₀] fun p => fderiv ℝ (w k) p (e i)

open private path_distance from RicciFlow.Geometry.Flow.RicciFlow.NativeHeatReferenceLimit
open private real_l2_pair from RicciFlow.Geometry.Flow.RicciFlow.NativePositiveForwardOperator
open private smallerLp smallerLp_coeFn from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap
open private inside_deriv test_deriv from RicciFlow.Geometry.Flow.RicciFlow.NativeChartHeatDual

section Pair
variable {X : Type*} [MeasurableSpace X] {μ σ : Measure X}
variable {u : ℕ → Lp ℝ 2 μ} {z : Lp ℝ 2 μ}

private lemma restrict_tendsto (h : σ ≤ μ) (hu : Tendsto u atTop (𝓝 z)) :
    Tendsto (fun k => smallerLp h (u k)) atTop (𝓝 (smallerLp h z)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hu ε hε] with k hk
  refine lt_of_le_of_lt ?_ hk
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  rw [path_distance (smallerLp_coeFn h _) (smallerLp_coeFn h _),
    path_distance (u := u k) (v := z) EventuallyEq.rfl EventuallyEq.rfl]
  exact integral_mono_measure h (ae_of_all _ fun _ => sq_nonneg _)
    (((Lp.memLp (u k)).sub (Lp.memLp z)).integrable_sq)

private lemma weak_pair (u : Lp ℝ 2 μ) {f φ : X → ℝ} (hu : (u : X → ℝ) =ᵐ[μ] f)
    (hp : MemLp φ 2 μ) : ⟪u, hp.toLp φ⟫_ℝ = ∫ x, f x * φ x ∂μ := by
  rw [real_l2_pair]
  apply integral_congr_ae
  filter_upwards [hu, hp.coeFn_toLp] with x hx hy
  rw [hx, hy]

private lemma weak_pair_limit {w : ℕ → X → ℝ} (hu : Tendsto u atTop (𝓝 z))
    (he : ∀ᶠ k in atTop, (u k : X → ℝ) =ᵐ[μ] w k) {φ : X → ℝ} (hp : MemLp φ 2 μ) :
    Tendsto (fun k => ∫ x, w k x * φ x ∂μ) atTop (𝓝 (∫ x, z x * φ x ∂μ)) := by
  rw [← weak_pair z EventuallyEq.rfl hp]
  apply (hu.inner (𝕜 := ℝ) (tendsto_const_nhds (x := hp.toLp φ))).congr'
  filter_upwards [he] with k hk
  exact weak_pair (u k) hk hp

end Pair

private lemma strong_derivative {X Y : Type*} [MeasurableSpace X] [MetricSpace Y]
    {μ : Measure X} {f : ℕ → X → ℝ} {u : ℕ → Y} {z : Y}
    (hu : Tendsto u atTop (𝓝 z)) (hm : ∀ᶠ k in atTop, MemLp (f k) 2 μ)
    {C : ℝ} (hp : 0 < C)
    (hb : ∃ N : ℕ, ∀ k ≥ N, ∀ l ≥ N,
      (∫ p, (f k p - f l p) ^ 2 ∂μ) ≤ C * dist (u k) (u l) ^ 2) :
    ∃ (D : Lp ℝ 2 μ) (d : ℕ → Lp ℝ 2 μ), Tendsto d atTop (𝓝 D) ∧
      ∀ᶠ k in atTop, (d k : X → ℝ) =ᵐ[μ] f k := by
  have hx : ∀ k, MemLp (f k) 2 μ →
      ∃ d : Lp ℝ 2 μ, (d : X → ℝ) =ᵐ[μ] f k :=
    fun _ hk => ⟨hk.toLp _, hk.coeFn_toLp⟩
  choose! d hd using hx
  have hde := hm.mono hd
  obtain ⟨N, hN⟩ := hb
  obtain ⟨M, hM⟩ := eventually_atTop.1 hde
  have hC : CauchySeq d := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hu.cauchySeq (Real.sqrt (ε ^ 2 / C))
      (by positivity)
    refine ⟨max K (max M N), ?_⟩
    intro k hk l hl
    obtain ⟨hk', hkM, hkN⟩ := (show K ≤ k ∧ M ≤ k ∧ N ≤ k by simpa only [max_le_iff] using hk)
    obtain ⟨hl', hlM, hlN⟩ := (show K ≤ l ∧ M ≤ l ∧ N ≤ l by simpa only [max_le_iff] using hl)
    apply (sq_lt_sq₀ dist_nonneg hε.le).mp
    rw [path_distance (hM k hkM) (hM l hlM)]
    exact lt_of_le_of_lt (hN k hkN l hlN) ((lt_div_iff₀' hp).mp
      ((Real.lt_sqrt dist_nonneg).mp (hK k hk' l hl')))
  obtain ⟨D, hD⟩ := cauchySeq_tendsto_of_complete hC
  exact ⟨D, d, hD, hde⟩

variable {Ω V : Set (ℝ × EuclideanSpace ℝ (Fin n))}
variable {w : ℕ → ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
variable {μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))}

private lemma derivative_mem (ho : IsOpen Ω) (hv : IsOpen V)
    (hc : IsCompact (closure V)) (hs : closure V ⊆ Ω) (hμ : μ = (ν).restrict V)
    {f : F} (hf : ContDiffOn ℝ ∞ f Ω) (i : Fin n) :
    MemLp (fun p => fderiv ℝ f p (e i)) 2 μ := by
  rw [hμ]
  have h := (inside_deriv ho hf (e i)).continuousOn.mono hs
  apply (memLp_two_iff_integrable_sq
    ((h.mono subset_closure).aestronglyMeasurable hv.measurableSet)).mpr
  exact ((h.pow 2).integrableOn_compact hc).mono_set subset_closure

private lemma derivative_pair (hv : IsOpen V) (hμ : μ = (ν).restrict V)
    {u d : ℕ → Lp ℝ 2 μ} {v D : Lp ℝ 2 μ} (i : Fin n)
    (hu : Tendsto u atTop (𝓝 v)) (hd : Tendsto d atTop (𝓝 D))
    (hw : ∀ᶠ k in atTop, (u k : F) =ᵐ[μ] w k ∧ ContDiffOn ℝ ∞ (w k) V)
    (he : ∀ᶠ k in atTop, (d k : F) =ᵐ[μ] fun p => fderiv ℝ (w k) p (e i)) :
    HasProductWeakDerivative μ V D v (some i) := by
  intro φ hp hc hs
  have hm : IsLocallyFiniteMeasure μ := by rw [hμ]; infer_instance
  have h₁ : MemLp φ 2 μ := hp.continuous.memLp_of_hasCompactSupport hc
  have h₂ : MemLp (fun p => fderiv ℝ φ p (e i)) 2 μ :=
    (test_deriv hp (e i)).continuous.memLp_of_hasCompactSupport (hc.fderiv_apply ℝ _)
  refine ⟨(Lp.memLp v).integrable_mul h₂, (Lp.memLp D).integrable_mul h₁, ?_⟩
  refine tendsto_nhds_unique_of_eventuallyEq
    (weak_pair_limit hu (hw.mono fun _ hk => hk.1) h₂)
    (weak_pair_limit hd he h₁).neg ?_
  filter_upwards [hw] with k hk
  rw [hμ]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_contDiffOn hv
    (hk.2.of_le (by simp)) (hp.of_le (by simp)) hc hs (e i)

private lemma adjoint_pair (hv : IsOpen V) (hμ : μ = (ν).restrict V)
    {ρ : F} {A : Fin n → Fin n → F}
    (hρ : ContDiffOn ℝ ∞ ρ V) (hA : ∀ i j, ContDiffOn ℝ ∞ (A i j) V)
    {u : ℕ → Lp ℝ 2 μ} {v : Lp ℝ 2 μ} (hu : Tendsto u atTop (𝓝 v))
    (hw : ∀ᶠ k in atTop, (u k : F) =ᵐ[μ] w k ∧ ContDiffOn ℝ ∞ (w k) V ∧
      ∀ p ∈ V, nativeChartHeatResidual ρ A (w k) p = 0)
    (φ : F) (hp : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ V) :
    (∫ p, v p * nativeChartHeatDual ρ A φ p ∂μ) = 0 := by
  obtain ⟨hq, hqs, hi⟩ := native_chart_heat_dual V hv ρ A hρ hA φ hp hc hs
  have hm : IsLocallyFiniteMeasure μ := by rw [hμ]; infer_instance
  have hq' : MemLp (nativeChartHeatDual ρ A φ) 2 μ :=
    hq.continuous.memLp_of_hasCompactSupport (hc.of_isClosed_subset (isClosed_tsupport _) hqs)
  refine tendsto_nhds_unique_of_eventuallyEq
    (weak_pair_limit hu (hw.mono fun _ hk => hk.1) hq') tendsto_const_nhds ?_
  filter_upwards [hw] with k hk
  rw [hμ, hi _ hk.2.1, neg_eq_zero]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem hv.measurableSet] with p h
  exact mul_eq_zero_of_left (hk.2.2 p h) _

/-- Restrict the original limit, take strong derivative limits and pass the two test identities. -/
theorem native_heat_weak_limit (Ω : Set P) : nativeHeatWeakLimitContract Ω := by
  intro ho V hv hc hs ρ A hρ hA hgrad μ μ₀ hμ hμ₀ z u w hu hw
  have hi : V ⊆ Ω := subset_closure.trans hs
  have hle : μ₀ ≤ μ := by rw [hμ₀, hμ]; exact Measure.restrict_mono hi le_rfl
  let v := smallerLp hle z
  let r := fun k => smallerLp hle (u k)
  have hr : Tendsto r atTop (𝓝 v) := restrict_tendsto hle hu
  have hre : ∀ᶠ k in atTop, (r k : F) =ᵐ[μ₀] w k ∧ ContDiffOn ℝ ∞ (w k) V ∧
      ∀ p ∈ V, nativeChartHeatResidual ρ A (w k) p = 0 := by
    filter_upwards [hw] with k hk
    exact ⟨(smallerLp_coeFn hle (u k)).trans (ae_mono hle hk.1), hk.2.1.mono hi,
      fun p hp => hk.2.2 p (hi hp)⟩
  obtain ⟨C, hC, hg⟩ := hgrad
  have hd (i : Fin n) : ∃ (D : Lp ℝ 2 μ₀) (d : ℕ → Lp ℝ 2 μ₀),
      Tendsto d atTop (𝓝 D) ∧
        ∀ᶠ k in atTop, (d k : F) =ᵐ[μ₀] fun p => fderiv ℝ (w k) p (e i) := by
    have hm : ∀ᶠ k in atTop, MemLp (fun p => fderiv ℝ (w k) p (e i)) 2 μ₀ :=
      hw.mono fun _ hk => derivative_mem ho hv hc hs hμ₀ hk.2.1 i
    apply strong_derivative hu hm hC
    obtain ⟨N, hN⟩ := eventually_atTop.1 hw
    refine ⟨N, ?_⟩
    intro k hk l hl
    obtain ⟨hk₁, hk₂, hk₃⟩ := hN k hk
    obtain ⟨hl₁, hl₂, hl₃⟩ := hN l hl
    have hsq : Integrable (fun p => (w k p - w l p) ^ 2) μ :=
      (((Lp.memLp (u k)).ae_eq hk₁).sub ((Lp.memLp (u l)).ae_eq hl₁)).integrable_sq
    rw [path_distance hk₁ hl₁, hμ₀, hμ]
    rw [hμ] at hsq
    exact hg _ _ hk₂ hl₂ hk₃ hl₃ hsq i
  choose D d hd' using hd
  exact ⟨v, D, smallerLp_coeFn hle z,
    fun i => derivative_pair hv hμ₀ i hr (hd' i).1
      (hre.mono fun _ hk => ⟨hk.1, hk.2.1⟩) (hd' i).2,
    adjoint_pair hv hμ₀ (hρ.mono hi) (fun i j => (hA i j).mono hi) hr hre,
    fun i => ⟨d i, hd' i⟩⟩

end DifferentialGeometry.PDE.RicciFlow
end
