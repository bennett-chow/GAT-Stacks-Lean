/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixAtlasOperators

/-!
# Constructed global finite-input parametrix and residual estimates

A smooth compact metric family and scalar potential produce one coherent
coefficient sequence, normal domain, cutoff radius and finite observation atlas.
The same actual parametrix and heat residual then satisfy global estimates for
every finite order. No normal atlas, transport solution or operator estimate is
supplied as a hypothesis.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Bundle Manifold MeasureTheory Filter ChartedSpace
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Operator
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Construct one coherent normalized parametrix family and one finite chart
norm from actual compact geometry. Both genuine global operators preserve every
finite input order; the residual gains the full gap power N. The witnesses are
chosen before N, m, the compact time-parameter set and every input. -/
theorem exists_normal_parametrix_global_bounds
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ : Set ℝ} (hJ₀ : IsOpen J₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    {a c : ℝ} (hac : Icc a c ⊆ J₀) :
    ∃ (ψ : ℕ → ℝ × (M × M) → ℝ) (D : Set (ℝ × (M × M))) (ρ : ℝ),
      IsOpen D ∧ 0 < ρ ∧
      (∀ j, ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞ (ψ j) D) ∧
      (∀ q ∈ D, 0 < ψ 0 q) ∧
      (∀ t ∈ Ioo a c, ∀ x : M, (t, x, x) ∈ D ∧ ψ 0 (t, x, x) = 1) ∧
      (∀ q ∈ D, coefficientTransportOperator g 0 (ψ 0) q = 0) ∧
      (∀ j q, q ∈ D → coefficientTransportOperator g (j + 1) (ψ (j + 1)) q =
        -coefficientHeatOperator g Q (ψ j) q) ∧
      ∃ f : Finset M, ∃ K : {i // i ∈ f} → CompactPreferredChartCore I M,
      (∀ y : M, ∃ i, y ∈ (extChartAt I (K i).center).symm '' (K i).carrier) ∧
      ∀ N m : ℕ, ∀ C : Set (ℝ × ℝ), IsCompact C → C ⊆ Ioo a c ×ˢ Ioo a c →
        ∃ A B : ℝ, 1 ≤ A ∧ 1 ≤ B ∧ ∀ φ : M → ℝ,
          ∀ hφ : ContMDiff I 𝓘(ℝ, ℝ) m φ, ∀ p ∈ C, p.1 < p.2 →
          (∀ x : M, Integrable (fun y => normalParametrix g ψ D ρ N p.1 (p.2, y, x) * φ y)
              (riemannianVolumeMeasure (I := I) (M := M) (g p.1)) ∧
            Integrable (fun y => coefficientHeatOperator g Q
              (normalParametrix g ψ D ρ N p.1) (p.2, y, x) * φ y)
              (riemannianVolumeMeasure (I := I) (M := M) (g p.1))) ∧
          ∃ hU : ContMDiff I 𝓘(ℝ, ℝ) m (normalParametrixOperator g ψ D ρ N p.1 p.2 φ),
          ∃ hE : ContMDiff I 𝓘(ℝ, ℝ) m (normalResidualOperator g Q ψ D ρ N p.1 p.2 φ),
            ‖finiteChartJetObservation K m (normalParametrixOperator g ψ D ρ N p.1 p.2 φ) hU‖ ≤
              A * ‖finiteChartJetObservation K m φ hφ‖ ∧
            ‖finiteChartJetObservation K m (normalResidualOperator g Q ψ D ρ N p.1 p.2 φ) hE‖ ≤
              B * ‖finiteChartJetObservation K m φ hφ‖ * (p.2 - p.1) ^ N := by
  obtain ⟨d⟩ := exists_normalParametrixAtlas b g hJ₀ hg Q hQ hac
  refine ⟨d.coefficients, d.domain, d.radius, d.isOpen_domain, d.radius_pos,
    d.smooth_coefficients, d.positive_leading, d.diagonal, d.transport_zero,
    d.transport_succ, d.indices, d.cores, d.cover, ?_⟩
  intro N m C hC hCJ
  exact d.global_bounds b g hJ₀ hg Q hQ isOpen_Ioo (Ioo_subset_Icc_self.trans hac) N m hC hCJ

end HeatParametrix
