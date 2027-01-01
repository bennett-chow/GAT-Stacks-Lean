/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.TerminalPotentialCutoffEnergy
import RicciFlow.Analysis.Complex.GlobalSectionCutoffCurvature

/-!
# Actual section cutoffs and uniform original physical energy

The line bundle, Hermitian norm, section, open locus and physical measures
are retained. Normalization and curvature/energy constants are produced.
-/
noncomputable section
open Bundle Set Filter MeasureTheory DifferentialGeometry ComplexManifold
open DifferentialGeometry.DifferentialForm DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open GlobalHermitianSectionCapacity
open ComplexManifold.PotentialCurrent
open scoped Manifold ContDiff Topology
namespace ComplexManifold.SectionPotentialCapacity
universe uE uM uV
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  {V : M → Type uV} [TopologicalSpace (TotalSpace ℂ V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)]
attribute [local instance] ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

set_option maxHeartbeats 1000000 in
-- Native bundle, open-subtype and original physical-measure instances are elaborated together.
/-- The actual norm profile produces common compact cutoffs with a uniform terminal energy bound. -/
theorem exists_profile_with_uniform_terminal_energy
    {k : ℕ} (hd : Module.finrank ℂ E = k + 2)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : ∀ x v w, g.inner x (J x v) (J x w) = g.inner x v w)
    (hB : exteriorDerivative (canonicalFundamentalForm g) = 0)
    (A₀ A₁ : Form E M 2) (hA₀ : IsClosedReal11 A₀) (hA₁ : IsClosedReal11 A₁)
    (τ : ℝ) (h : LineMetric (E := E) (V := V)) (hh : IsHermitian h)
    (σ : HolSection (E := E) (V := V)) (U : TopologicalSpace.Opens M)
    (hU : regular σ = (U : Set M)) :
    ∃ C K : ℝ, And (0 < K) (And
      (∀ m, And (ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (ConvexHermitianCutoffs.profile h σ C m))
        (And (∀ x : M, ConvexHermitianCutoffs.profile h σ C m x ∈ Icc (0 : ℝ) 1)
          (HasCompactSupport (fun x : U => ConvexHermitianCutoffs.profile h σ C m x))))
      (And (∀ x : U, Tendsto (fun m => ConvexHermitianCutoffs.profile h σ C m x) atTop (𝓝 1))
      (∀ t ∈ Icc 0 τ,
      ∀ Φ : C^∞⟮𝓘(ℝ, E), U; ℝ⟯,
      ∀ G₀ : SmoothRiemannianMetric 𝓘(ℝ, E) U,
      (∀ x v w, G₀.inner x (J x v) (J x w) = G₀.inner x v w) →
      canonicalFundamentalForm G₀ =
        (1 - t / τ) • pullback (Subtype.val : U → M) contMDiff_subtype_val A₀ +
        (t / τ) • pullback (Subtype.val : U → M) contMDiff_subtype_val A₁ +
        manifoldDdc J Φ Φ.contMDiff →
      ∀ ε : ℕ → ℝ, (∀ j, ε j ∈ Icc (0 : ℝ) 1) → Tendsto ε atTop (𝓝 0) →
      ∀ φ : ℕ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯, ∀ S : ℕ → Form E M 2,
      (∀ j, S j = (1 - t / τ) • A₀ + (t / τ) • A₁ +
        ε j • canonicalFundamentalForm g + manifoldDdc J (φ j) (φ j).contMDiff) →
      (∀ j x (v : TangentSpace 𝓘(ℝ, E) x), v ≠ 0 → 0 < S j x ![v, J x v]) →
      (∀ L : Set U, IsCompact L →
        TendstoUniformlyOn (fun j (x : U) => φ j (x : M)) (Φ : U → ℝ) atTop L) →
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
  obtain ⟨K, hK, hb⟩ := TerminalPotentialCutoffEnergy.exists_uniform_terminal_cutoff_energy
    hd g hg hB A₀ A₁ hA₀ hA₁ τ c hc.le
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
  · intro t ht Φ G₀ hG₀ hform ε hε hεlim φ S hSdef hSp hconv m
    let χ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ :=
      ⟨ConvexHermitianCutoffs.profile h σ C m, ConvexHermitianCutoffs.contMDiff_profile h σ C m⟩
    exact hb t ht U Φ G₀ hG₀ hform ε hε hεlim φ S hSdef hSp hconv
      m χ (hglobal m) (hcut m).2.1 (hcurv σ C m)

end ComplexManifold.SectionPotentialCapacity
