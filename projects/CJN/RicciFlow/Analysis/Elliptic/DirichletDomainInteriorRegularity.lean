/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Analysis.Elliptic.WithBoundary.DirichletDomainPowers
import DifferentialGeometry.Analysis.Elliptic.WithBoundary.DirichletInteriorRegularity
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.Iterated

/-!
# Interior smoothness from all Dirichlet Laplacian domain powers

On a compact smooth Riemannian manifold with boundary, membership in every
variational Dirichlet Laplacian domain power gives arbitrary local Sobolev
regularity and a smooth representative in every precompact interior chart
region. The proof iterates the pinned interior elliptic regularity theorem;
no heat-kernel existence or pointwise estimate is assumed.
-/

noncomputable section
open Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
variable {n : ℕ} [NeZero n]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN))
variable (g : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)

private theorem laplacian_lift_all_domainPowers
    (u : dirichletLaplacianDomain (n := n) (M := M) g)
    (hu : ∀ k, (u : H1ComplDirichlet (n := n) (M := M) g) ∈ dirichletLaplacianDomainPow g k) :
    ∃ v : H1ComplDirichlet (n := n) (M := M) g, H1ComplDirichletToLp g v = dirichletLaplacian g u ∧
      ∀ k, v ∈ dirichletLaplacianDomainPow g k := by
  obtain ⟨f, hf⟩ := (dirichletLaplacianDomainPow_succ_mem_iff g 1).mp (hu 2)
  have huf : (u : H1ComplDirichlet (n := n) (M := M) g) =
      resolventDirichlet g (resolventDirichletL2 g f) := by simpa only [pow_one] using hf
  refine ⟨(u : H1ComplDirichlet (n := n) (M := M) g) - resolventDirichlet g f, ?_, ?_⟩
  · have hpre : (dirichletResolventEquiv g).symm u = resolventDirichletL2 g f := by
      apply resolventDirichlet_injective g
      rw [resolventDirichlet_dirichletResolventEquiv_symm, ← huf]
    rw [map_sub, ← resolventDirichletL2_apply, dirichletLaplacian_apply, hpre]
  · intro k
    apply (dirichletLaplacianDomainPow g k).sub_mem (hu k)
    obtain ⟨f', hf'⟩ := (dirichletLaplacianDomainPow_succ_mem_iff g (k + 1)).mp (hu (k + 2))
    have hpre : f = (resolventDirichletL2 g ^ k) f' := by
      apply resolventDirichletL2_injective g
      apply resolventDirichlet_injective g
      rw [← huf, hf', pow_succ', mul_apply_eq_comp]
    apply dirichletLaplacianDomainPow_succ_le g k
    exact (dirichletLaplacianDomainPow_succ_mem_iff g k).mpr ⟨f', by rw [hpre]⟩

private theorem memWkp_odd_of_all_domainPowers (k : ℕ) (α : M) {Ω V : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hV : IsOpen V) (hVΩ : closure V ⊆ Ω)
    (u : H1ComplDirichlet (n := n) (M := M) g) (hu : ∀ j, u ∈ dirichletLaplacianDomainPow g j) :
    MemWkp (2 * k + 1) 2 (fun z => H1ComplDirichletToLp g u
      ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) V := by
  induction k generalizing Ω V u with
  | zero =>
    have hVc := hΩc.of_isClosed_subset isClosed_closure (hVΩ.trans subset_closure)
    exact memWkp_chartInverse_H1ComplDirichletToLp g α hV hVc
      (hVΩ.trans subset_closure |>.trans hΩs) u
  | succ k ih =>
    have hVc := hΩc.of_isClosed_subset isClosed_closure (hVΩ.trans subset_closure)
    obtain ⟨W, hW, hVW, hWΩ⟩ := hVc.exists_isOpen_closure_subset (hΩ.mem_nhdsSet.mpr hVΩ)
    have hWc := hΩc.of_isClosed_subset isClosed_closure (hWΩ.trans subset_closure)
    have hWs := hWΩ.trans subset_closure |>.trans hΩs
    have hud : u ∈ dirichletLaplacianDomain (n := n) (M := M) g := by
      simpa only [dirichletLaplacianDomainPow_one] using hu 1
    let uD : dirichletLaplacianDomain (n := n) (M := M) g := ⟨u, hud⟩
    obtain ⟨w, hw, hwpow⟩ := laplacian_lift_all_domainPowers g uD hu
    have hwreg : MemWkp (2 * k + 1) 2 (fun z => dirichletLaplacian g uD
        ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) W := by
      rw [← hw]
      exact ih hΩ hΩc hΩs hW hWΩ w hwpow
    have hreg := memWkp_chartInverse_dirichletLaplacianDomain (n := n) (M := M) g α
      hW hWc hWs hV hVW uD (2 * k + 1) hwreg
    convert hreg using 1

/-- Membership in every Dirichlet domain power gives arbitrary Sobolev regularity on
a smaller interior chart region. -/
theorem memWkp_chartInverse_of_mem_all_dirichletLaplacianDomainPow (k : ℕ) (α : M)
    {Ω V : Set EuStd} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hV : IsOpen V) (hVΩ : closure V ⊆ Ω)
    (u : H1ComplDirichlet (n := n) (M := M) g)
    (hu : ∀ j, u ∈ dirichletLaplacianDomainPow g j) :
    MemWkp k 2 (fun z => H1ComplDirichletToLp g u
      ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) V :=
  MemWkp.le_of_le (by omega : k ≤ 2 * k + 1)
    (memWkp_odd_of_all_domainPowers g k α hΩ hΩc hΩs hV hVΩ u hu)

/-- An element of all Dirichlet domain powers has a smooth representative on
each precompact interior chart region. -/
theorem exists_smooth_chartInverse_of_mem_all_dirichletLaplacianDomainPow (α : M) {Ω V : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hV : IsOpen V) (hVΩ : closure V ⊆ Ω)
    (u : H1ComplDirichlet (n := n) (M := M) g) (hu : ∀ j, u ∈ dirichletLaplacianDomainPow g j) :
    ∃ v : EuStd → ℝ, ContDiffOn ℝ ∞ v V ∧
      (fun z => H1ComplDirichletToLp g u
        ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) =ᵐ[volume.restrict V] v := by
  apply Sobolev.EuclideanIteratedEmbedding.exists_contDiffOn_ae_eq_of_forall_memWkp_two hV
  intro k
  exact memWkp_chartInverse_of_mem_all_dirichletLaplacianDomainPow g k α hΩ hΩc hΩs hV hVΩ u hu

end DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
