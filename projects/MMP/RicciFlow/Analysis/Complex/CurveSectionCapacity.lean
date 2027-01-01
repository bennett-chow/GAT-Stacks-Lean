/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.SectionTerminalScalarDomain

/-! # Original curve energy invariance and metric-independent section capacity -/
noncomputable section
open Bundle Set Filter MeasureTheory DifferentialGeometry ComplexManifold
open DifferentialGeometry.DifferentialForm DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.Integral.Measure
open ComplexManifold.PotentialCurrent ComplexManifold.PotentialCurrent.PositivityStokes
open DifferentialGeometry.Geometry.Operator
open GlobalHermitianSectionCapacity
open scoped Manifold ContDiff Topology
namespace ComplexManifold.CurveSectionCapacity
universe uE uM uV
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [SecondCountableTopology M]
attribute [local instance] ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- On a complex curve both original physical energies agree for every compact smooth scalar. -/
theorem compact_energy_eq (hd : Module.finrank ℂ E = 1)
    (g₀ g₁ : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg₀ : ∀ x v w, g₀.inner x (J x v) (J x w) = g₀.inner x v w)
    (hg₁ : ∀ x v w, g₁.inner x (J x v) (J x w) = g₁.inner x v w)
    (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (hf : HasCompactSupport (f : M → ℝ)) :
    let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
    And (Integrable (fun x => g₀.inner x (gradFun g₀ f x) (gradFun g₀ f x))
      (riemannianVolumeMeasure 𝓘(ℝ, E) M g₀))
    (And (Integrable (fun x => g₁.inner x (gradFun g₁ f x) (gradFun g₁ f x))
      (riemannianVolumeMeasure 𝓘(ℝ, E) M g₁))
    ((∫ x, g₀.inner x (gradFun g₀ f x) (gradFun g₀ f x)
      ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g₀) =
      ∫ x, g₁.inner x (gradFun g₁ f x) (gradFun g₁ f x)
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g₁)) := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  let e : Module.Basis (Fin 1) ℂ E := Module.finBasisOfFinrankEq ℂ E hd
  let b := complexRealBasis e
  have hb : MixedTrace.IsComplexPairedBasis (b.reindex (finCongr (by omega : 1 * 2 = 2 * 1))) := by
    intro i
    change (complexRealBasis e).reindex (finCongr (by omega : 1 * 2 = 2 * 1))
        ⟨2 * i.val + 1, by omega⟩ =
      Complex.I • (complexRealBasis e).reindex (finCongr (by omega : 1 * 2 = 2 * 1))
        ⟨2 * i.val, by omega⟩
    rw [PositiveCone.reindex_complexRealBasis_apply_val e (by omega) _ i 1
      (by change 2 * i.val + 1 = 1 + 2 * i.val; omega),
      PositiveCone.reindex_complexRealBasis_apply_val e (by omega) _ i 0
      (by change 2 * i.val = 0 + 2 * i.val; omega)]
    simp
  have h₀ := TerminalPotentialCutoffEnergy.integral_compact_support_cutoff_energy
    (n := 0) hd (by omega) g₀ hg₀ b hb f hf
  have h₁ := TerminalPotentialCutoffEnergy.integral_compact_support_cutoff_energy
    (n := 0) hd (by omega) g₁ hg₁ b hb f hf
  exact ⟨h₀.1, h₁.1, h₀.2.trans h₁.2.symm⟩

variable [CompactSpace M]
  {V : M → Type uV} [TopologicalSpace (TotalSpace ℂ V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)]

set_option maxHeartbeats 1000000 in
-- Actual bundle cutoffs are compared in the original open physical measures.
/-- One actual section profile has the same vanishing energy bound for every Hermitian metric. -/
theorem exists_profile_with_metric_independent_energy
    (hd : Module.finrank ℂ E = 1)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : ∀ x v w, g.inner x (J x v) (J x w) = g.inner x v w)
    (hB : exteriorDerivative (canonicalFundamentalForm g) = 0)
    (h : LineMetric (E := E) (V := V)) (hh : IsHermitian h)
    (σ : HolSection (E := E) (V := V)) (U : TopologicalSpace.Opens M)
    (hU : regular σ = (U : Set M)) :
    ∃ C K : ℝ, And (0 < K) (And
      (∀ m, And (ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (ConvexHermitianCutoffs.profile h σ C m))
        (And (∀ x : M, ConvexHermitianCutoffs.profile h σ C m x ∈ Icc (0 : ℝ) 1)
          (HasCompactSupport (fun x : U => ConvexHermitianCutoffs.profile h σ C m x))))
      (And (∀ x : U, Tendsto (fun m => ConvexHermitianCutoffs.profile h σ C m x) atTop (𝓝 1))
      (∀ G₀ : SmoothRiemannianMetric 𝓘(ℝ, E) U,
      (∀ x v w, G₀.inner x (J x v) (J x w) = G₀.inner x v w) →
      ∀ m : ℕ,
      let : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
      And (Integrable (fun x : U => G₀.inner x
        (gradFun G₀ (fun y : U => ConvexHermitianCutoffs.profile h σ C m y) x)
        (gradFun G₀ (fun y : U => ConvexHermitianCutoffs.profile h σ C m y) x))
        (riemannianVolumeMeasure 𝓘(ℝ, E) U G₀))
      ((∫ x : U, G₀.inner x (gradFun G₀ (fun y : U => ConvexHermitianCutoffs.profile h σ C m y) x)
        (gradFun G₀ (fun y : U => ConvexHermitianCutoffs.profile h σ C m y) x)
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) U G₀) ≤ K / ((m : ℝ) + 1))))) := by
  classical
  obtain ⟨C, hC, hcut, hlim⟩ := ConvexHermitianCutoffs.exists_regular_cutoffs
    h σ isCompact_univ U hU.subset
  obtain ⟨c, hc, hcurv⟩ :=
    GlobalSectionCutoffCurvature.exists_uniform_profile_curvature h hh g hg
  have hBp : IsSemipositive11 (canonicalFundamentalForm g) := ⟨fun x v w => by
    simp only [canonicalFundamentalForm_apply g hg]
    exact hg x (J x v) w, fun x v => by
    rw [canonicalFundamentalForm_apply g hg]
    exact metric_inner_self_nonneg g x _⟩
  obtain ⟨K, hK, hb⟩ := UniformPhysicalCutoffEnergy.exists_uniform_affine_physical_energy
    (n := 0) hd (canonicalFundamentalForm g) (canonicalFundamentalForm g)
    (canonicalFundamentalForm g) hBp hB hB hB 1 hc.le
  let z : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := ⟨fun _ => 0, contMDiff_const⟩
  have hform : canonicalFundamentalForm g =
      (1 - 0 / (1 : ℝ)) • canonicalFundamentalForm g +
      (0 / (1 : ℝ)) • canonicalFundamentalForm g + (0 : ℝ) • canonicalFundamentalForm g +
      manifoldDdc J z z.contMDiff := by
    have hz : manifoldDdc J z z.contMDiff = 0 := manifoldDdc_const J 0 z.contMDiff
    simp only [zero_div, sub_zero, one_smul, zero_smul, hz, add_zero]
  have hglobal (m : ℕ) (x : M) :
      ConvexHermitianCutoffs.profile h σ C m x ∈ Icc (0 : ℝ) 1 := by
    by_cases hz : normSquare h σ x = 0
    · simp only [ConvexHermitianCutoffs.profile, hz, ite_eq_left]
      exact ⟨le_rfl, zero_le_one⟩
    · rw [ConvexHermitianCutoffs.profile, ite_eq_right hz]
      apply (Analysis.ConvexLogCutoff.cutoff_spec m).2.2.1
      have hp : 0 < normSquare h σ x :=
        lt_of_le_of_ne (normSquare_nonneg h σ x) (Ne.symm hz)
      have hl := (Real.log_le_iff_le_exp hp).mpr (hC x)
      linarith
  refine ⟨C, K, hK, fun m => ⟨ConvexHermitianCutoffs.contMDiff_profile h σ C m,
    hglobal m, (hcut m).2.1⟩, ?_, ?_⟩
  · intro x
    apply hlim x
    change (x : M) ∈ regular σ
    rw [hU]
    exact x.property
  · intro G₀ hG₀ m
    let : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
    let f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ :=
      ⟨ConvexHermitianCutoffs.profile h σ C m, ConvexHermitianCutoffs.contMDiff_profile h σ C m⟩
    let fU : C^∞⟮𝓘(ℝ, E), U; ℝ⟯ := ⟨fun x => f x, f.contMDiff.comp contMDiff_subtype_val⟩
    have hglobalEnergy := hb 0 ⟨le_rfl, zero_le_one⟩ 0 ⟨le_rfl, zero_le_one⟩
      z g hg hform m f (hglobal m) (hcurv σ C m)
    have hopen := DifferentialGeometry.Geometry.Measure.integral_grad_energy_restrictOpen
      g U f.contMDiff hglobalEnergy.1
    have heq := compact_energy_eq hd G₀ (g.restrictOpen U) hG₀
      (HolomorphicPullbackHarmonic.hermitian_restrictOpen g hg U) fU (hcut m).2.1
    exact ⟨heq.1, heq.2.2.le.trans (hopen.2.2.trans hglobalEnergy.2)⟩

end ComplexManifold.CurveSectionCapacity
