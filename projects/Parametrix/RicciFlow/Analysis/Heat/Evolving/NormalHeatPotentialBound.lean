/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalHeatPotential

/-! # Linear time-gap bounds for genuine finite-smooth heat potentials -/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open ChartedSpace MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g

private local instance {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore I M) (m : ℕ) :
    NormedAddCommGroup (FiniteChartJetSpace K m) := by
  dsimp only [FiniteChartJetSpace]
  infer_instance
private local instance {ι : Type*} [Fintype ι]
    (K : ι → CompactPreferredChartCore I M) (m : ℕ) :
    NormedSpace ℝ (FiniteChartJetSpace K m) := by
  dsimp only [FiniteChartJetSpace]
  infer_instance

/-- A uniform bound on the actual Cm forcing gives a linear-gap bound on
its genuine heat potential, with one constant independent of the initial time,
terminal time and forcing. No forcing time derivative is assumed. -/
theorem NormalParametrixAtlas.heatPotential_uniform_gap_bound
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M)
    {J₀ J : Set ℝ} (hJ₀ : IsOpen J₀) (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (d : NormalParametrixAtlas b g Q J₀ J) (N m : ℕ)
    {a z : ℝ} (hKJ : Icc a z ⊆ J) (hJJ₀ : J ⊆ J₀)
    : ∃ C ≥ 1, ∀ s ∈ Icc a z, ∀ f : ℝ → M → ℝ,
      ∀ hf : ∀ r ∈ Icc s z, ContMDiff I 𝓘(ℝ, ℝ) m (f r),
      Continuous (fun r : Icc s z => finiteChartJetObservation d.cores m
        (f r.val) (hf r.val r.property)) →
      ∀ B ≥ 0, (∀ r, ∀ hr : r ∈ Icc s z, ‖finiteChartJetObservation d.cores m
        (f r) (hf r hr)‖ ≤ B) → ∀ t ∈ Icc s z,
      ∃ hV : ContMDiff I 𝓘(ℝ, ℝ) m (d.heatPotential b g Q N s t f),
        ‖finiteChartJetObservation d.cores m (d.heatPotential b g Q N s t f) hV‖
          ≤ C * (t - s) * B := by
  obtain ⟨A, _, hA, _, hb⟩ := d.global_bounds b g hJ₀ hg Q hQ hJ hJJ₀ N m
    (isCompact_Icc.prod isCompact_Icc) (prod_mono hKJ hKJ)
  refine ⟨A, hA, ?_⟩
  intro s hs f hf hc B hB hbound t ht
  have hsub : Icc s z ⊆ Icc a z := Icc_subset_Icc hs.1 le_rfl
  obtain ⟨_, _, hV, heV⟩ := d.heatPotential_regular_and_jets b g hJ₀ hg Q hJ hJJ₀ N m
    (hsub.trans hKJ) ht f hf hc
  refine ⟨hV, ?_⟩
  rw [heV]
  have hn : ∀ r ∈ uIoc s t, ‖d.heatPotentialChartIntegrand b g Q hJ N m f hf t r‖ ≤ A * B := by
    intro r hr
    rw [uIoc_of_le ht.1] at hr
    have hrK : r ∈ Icc s z := ⟨hr.1.le, hr.2.trans ht.2⟩
    simp only [heatPotentialChartIntegrand, dite_eq_left hrK]
    rcases eq_or_lt_of_le hr.2 with heq | hrt
    · subst r
      rw [d.extendedOperatorChartJet_diag]
      exact (hbound t hrK).trans (le_mul_of_one_le_left hB hA)
    · obtain ⟨_, hU, _, hnU, _⟩ := hb (f r) (hf r hrK) (r, t)
        ⟨hsub hrK, hsub ht⟩ hrt
      rw [d.extendedOperatorChartJet_pos b g Q hJ N m (f r) (hf r hrK)
        (hKJ (hsub ht)) hrt hU]
      exact hnU.trans (mul_le_mul_of_nonneg_left (hbound r hrK) (by linarith))
  calc
    _ ≤ (A * B) * |t - s| := intervalIntegral.norm_integral_le_of_norm_le_const hn
    _ = A * (t - s) * B := by rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]; ring

end HeatParametrix
