/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.CommonCoordinateLocalFactor
import RicciFlow.VolumeDichotomy.ProductCoordinateGerm
import RicciFlow.VolumeDichotomy.DenseFourierHeatNormal

/-! # Actual local Ricci-flow factors respecting the canonical heat coordinate -/
noncomputable section
open Bundle Filter Set TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Parabolic
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- A genuine local three-dimensional Ricci flow times a line, with the
specified scalar coordinate agreeing with the line coordinate as a germ.
The center translation is explicit, so its zero level is unambiguous. -/
def CoordinateLocalRicciFactorAt {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (α β t₀ : ℝ) (ht₀ : t₀ ∈ Ioo α β)
    (x : M) (b : ℝ → M → ℝ) : Prop :=
  ∃ V : Cₛ^∞⟮I; E, TangentSpace I⟯,
    let P := perpSpace (S.family.metric t₀) x (V x)
    let J := perpModel (S.family.metric t₀) x (V x)
    Module.finrank ℝ P = 3 ∧
    ∃ (K : Opens P) (O : Opens ℝ) (p₀ : K) (z₀ : O)
      (φ : K × O → M) (hφ : IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) I ∞ φ)
      (F : SolutionOn (I := J) (M := K) (RealTimeInterval.openInterval α β t₀ ht₀)),
      IsSolutionOn F ∧ φ (p₀, z₀) = x ∧
      (∀ r ∈ Ioo α β, localPullMetric (S.family.metric r) φ hφ =
        (F.family.metric r).prod ((euclideanMetric (E := ℝ)).restrictOpen O)) ∧
      (∀ k z, mfderiv (J.prod 𝓘(ℝ, ℝ)) I φ (k, z) (0, 1) = V (φ (k, z))) ∧
      ∀ r ∈ Ioo α β, ∀ᶠ q in 𝓝 (p₀, z₀),
        b r (φ q) = (q.2 : ℝ) + b r x - (z₀ : ℝ)

/-- Genuine classical Fourier heat equations, spatial harmonic/unit geometry
only on dense times, and nonnegative Ricci curvature produce an actual local
Ricci-flow product respecting that same coordinate. -/
theorem coordinateLocalRicciFactorAt_of_dense_fourier_heat
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ E = 4) {α β : ℝ}
    (hg : RicciFlow.Geometry.IsRicciFlowOn S.family.metric (Ioo α β))
    (t₀ : ℝ) (ht₀ : t₀ ∈ Ioo α β) (hJ : Ioo α β ⊆ D.regular)
    (hRic : ∀ r ∈ Ioo α β, ∀ x : M, ∀ v : TangentSpace I x,
      0 ≤ ricciTensor (S.family.metric r) x v v)
    (b : ℝ → M → ℝ) {G : Set ℝ} (hG : G ⊆ Ioo α β) (hdense : Ioo α β ⊆ closure G)
    (s₀ : ℝ) (hs₀ : s₀ ∈ G)
    (hsmooth : ∀ r ∈ G, ContMDiff I 𝓘(ℝ, ℝ) ∞ (b r))
    (hlap : ∀ r ∈ G, ∀ x,
      laplacian (LeviCivita (S.family.metric r)) (S.family.metric r) (b r) x = 0)
    (hunit : ∀ r ∈ G, ∀ x,
      (S.family.metric r).inner x (gradientFun (S.family.metric r) (b r) x)
        (gradientFun (S.family.metric r) (b r) x) = 1)
    (hheat : ∀ k a c, c ∈ Ioo α β → ∀ d, d ∈ Ioo α β → ∀ hcd : c ≤ d,
      IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily S.family.metric)
        (fun r x => Real.exp (-k ^ 2 * r) * Real.cos (k * (b r x-a))))
    (x : M) : CoordinateLocalRicciFactorAt S α β t₀ ht₀ x b := by
  obtain ⟨B, V, hstat, hVunit, hVpar, hVdual, hVgrad⟩ :=
    exists_common_parallel_normal_of_dense_fourier_heat hg t₀ ht₀ hRic b hG hdense
      s₀ hs₀ hsmooth hlap hunit hheat
  obtain ⟨hd, K, O, p₀, z₀, φ, hφ, F, hF, hcenter, _, hmetric, hvertical⟩ :=
    exists_threeFactor_patch_of_common_parallel_normal_at S hS hdim t₀ ht₀ hJ x
      isOpen_univ (mem_univ x) V (fun y _ => hVunit y)
      (fun r hr y _ v => by rw [hVpar r hr y]; rfl)
      (fun r hr y _ v => hVdual r hr y v)
  refine ⟨V, hd, K, O, p₀, z₀, φ, hφ, F, hF, hcenter, hmetric, hvertical, ?_⟩
  intro r hr
  have hgrad (k : K) (z : O) :=
    (hvertical k z).trans (hVgrad t₀ ht₀ (φ (k, z)))
  have he := coordinate_eq_line_eventually (S.family.metric t₀) (F.family.metric t₀)
    O φ hφ B (hmetric t₀ ht₀) hgrad (p₀, z₀)
  filter_upwards [he] with q hq
  rw [hstat r hr, hstat r hr]
  simpa only [hcenter] using hq
end RicciFlow.VolumeDichotomy
