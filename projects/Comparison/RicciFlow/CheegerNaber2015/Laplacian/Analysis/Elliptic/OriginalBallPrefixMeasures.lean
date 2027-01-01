/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.CompactHarmonicExteriorMeasure
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
import DifferentialGeometry.Geometry.Comparison.Distance.Continuity
import DifferentialGeometry.Geometry.Metric.Distance.Ball

/-! Constructed finite Laplacians for every original prefix on a common ball. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian.VolumeComparison Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Every original prefix wedge has a finite native Laplacian representative
on one common inner ball. The measure family and cutoffs are constructed from
the original harmonic coordinates and buffered geometric bounds. -/
theorem exists_signed_measures_laplacian_original_prefixes_on_ball
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M)
    {R ρ : ℝ} (hR : 0 ≤ R) (hRρ : R < ρ) {k : ℕ} (u : Fin k → M → ℝ)
    (hu : ∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) (riemannianBallOf g o ρ))
    (hharm : ∀ a, ∀ x ∈ riemannianBallOf g o ρ,
      laplacian (LeviCivita g) g (u a) x = 0)
    {L κ : ℝ} (hL0 : 0 ≤ L) (hκ : 0 ≤ κ)
    (hL : ∀ x ∈ riemannianBallOf g o ρ, ∀ a,
      Real.sqrt (g.inner x (gradFun g (u a) x) (gradFun g (u a) x)) ≤ L)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o ρ) (-κ)) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let q : Fin (k + 1) → M → ℝ := fun ℓ x =>
      letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
      letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
      ‖exteriorPower.ιMulti ℝ ℓ.val
        (show Fin ℓ.val → TangentSpace I x →L[ℝ] ℝ from fun a =>
          mfderiv I 𝓘(ℝ, ℝ) (u (Fin.castLE (Nat.le_of_lt_succ ℓ.isLt) a)) x)‖;
    ∃ σ : Fin (k + 1) → SignedMeasure M, ∀ ℓ,
      IsFiniteMeasure (σ ℓ).variation ∧
      (σ ℓ).variation (riemannianBallOf g o ρ)ᶜ = 0 ∧
      ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
        tsupport (φ : M → ℝ) ⊆ riemannianBallOf g o R →
        (∫ x, q ℓ x * ΔG g φ x ∂riemannianVolumeMeasure I M g) =
          ∫ᵛ x, φ x ∂<•σ ℓ := by
  have hU : IsOpen (riemannianBallOf g o ρ) :=
    isOpen_lt (Geometry.Riemannian.continuous_riemannianEDist g o) continuous_const
  have hK : IsCompact (riemannianClosedBallOf g o R) := hg.closedEBall_isCompact o R
  have hKU : riemannianClosedBallOf g o R ⊆ riemannianBallOf g o ρ := by
    intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hR hRρ)).mpr hRρ)
  have hex (ℓ : Fin (k + 1)) := exists_signed_measure_laplacian_exterior_on_compact
    g (fun a : Fin ℓ.val => u (Fin.castLE (Nat.le_of_lt_succ ℓ.isLt) a))
    hU hK hKU (fun a => hu _) (fun a => hharm _) hL0 hκ
    (fun x hx a => hL x hx _) hRic
  choose σ hσfin hσsupp hσ using hex
  refine ⟨σ, fun ℓ => ⟨hσfin ℓ, hσsupp ℓ, ?_⟩⟩
  intro φ hc hs
  exact hσ ℓ φ hc (fun x hx =>
    (show riemannianEDistOf g o x < ENNReal.ofReal R from hs hx).le)
end DifferentialGeometry
