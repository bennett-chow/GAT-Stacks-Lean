/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ChartLp
import DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Multiplication.H1Completion
import DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Powers.Regularity
import DifferentialGeometry.Analysis.Heat.Smoothing.Regularity.SmoothRepresentative

/-!
# Smooth regularity of a scalar elliptic equation with smooth potential

The equation is expressed using the canonical resolvent `(1 - Δ)⁻¹`. Smooth
multiplication preserves its domain. This supplies the initial regularity for
the existing elliptic bootstrap, after which all Sobolev orders follow.
-/

noncomputable section
open Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Laplacian DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainSmoothMul
open DifferentialGeometry.Analysis.Laplacian.IteratedChartHmJump
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff

namespace RicciFlow.Analysis

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] in
/-- The resolvent equation with smooth coefficients puts its solution in the
second iterated Laplacian domain. No regularity of the solution is assumed. -/
theorem resolvent_smoothPotential_mem_domainPow_two (g : SmoothRiemannianMetric I M)
    (V : C^∞⟮I, M; ℝ⟯) (h : SmoothScalar g) (u : H1Compl g)
    (hu : u = resolvent g (H1ComplToLp g
      (smoothMulH1Compl g V u + smoothToH1Compl g h))) :
    u ∈ laplacianDomainPow g 2 := by
  have hud : u ∈ laplacianDomain g :=
    (laplacianDomain_mem_iff g).mpr ⟨_, hu⟩
  have hq : smoothMulH1Compl g V u + smoothToH1Compl g h ∈ laplacianDomain g :=
    (laplacianDomain g).add_mem (smoothMulH1Compl_mem_laplacianDomain g V hud)
      (smoothToH1Compl_mem_laplacianDomain h)
  obtain ⟨F, hF⟩ := (laplacianDomain_mem_iff g).mp hq
  rw [show (2 : ℕ) = 1+1 by rfl, laplacianDomainPow_succ_mem_iff]
  refine ⟨F, ?_⟩
  rw [iteratedResolventL2_one]
  change u = resolvent g (H1ComplToLp g (resolvent g F))
  rw [← hF]
  exact hu

/-- All finite Sobolev orders follow for a solution of the smooth-potential
resolvent equation. The potential multiplies the actual solution. -/
theorem resolvent_smoothPotential_memWkpChart (g : SmoothRiemannianMetric I M)
    (V : C^∞⟮I, M; ℝ⟯) (h : SmoothScalar g) (u : H1Compl g)
    (hu : u = resolvent g (H1ComplToLp g
      (smoothMulH1Compl g V u + smoothToH1Compl g h))) (k : ℕ) :
    MemWkpChart (I := I) k 2 (H1ComplToLp g u : M → ℝ) := by
  have hu₂ := resolvent_smoothPotential_mem_domainPow_two g V h u hu
  have hbase : MemWkpChart (I := I) 4 2 (H1ComplToLp g u : M → ℝ) :=
    memWkpChart_two_k_of_laplacianDomainPow g 2 hu₂
  have hpre : laplacianDomain.preimage g
      ⟨u, laplacianDomainPow_succ_subset_laplacianDomain g 1 hu₂⟩ =
        H1ComplToLp g (smoothMulH1Compl g V u + smoothToH1Compl g h) := by
    apply resolvent_injective g
    rw [resolvent_laplacianDomain_preimage_eq]
    exact hu
  have hall : ∀ n : ℕ, MemWkpChart (I := I) (n+1) 2 (H1ComplToLp g u : M → ℝ) := by
    intro n
    induction n with
    | zero => exact hbase.le_of_le (by omega)
    | succ n ih =>
      have hrhs : MemWkpChart (I := I) n 2
          (laplacianDomain.preimage g
            ⟨u, laplacianDomainPow_succ_subset_laplacianDomain g 1 hu₂⟩ : M → ℝ) := by
        rw [hpre, map_add, H1ComplToLp_smoothMulH1Compl, H1ComplToLp_smoothToH1Compl]
        exact memWkpChart_lp_add g _ _
          (memWkpChart_smoothMulLp g V _ ih.le_succ) (memWkpChart_smoothToLp g h n)
      intro α
      exact chartPushed_memWkp_succ_jump g α n hu₂ ih hrhs
  exact (hall k).le_succ

/-- A weak solution of the smooth-potential resolvent equation is represented
by a smooth function, with equality in the canonical Sobolev completion. -/
theorem resolvent_smoothPotential_eq_smooth (g : SmoothRiemannianMetric I M)
    (V : C^∞⟮I, M; ℝ⟯) (h : SmoothScalar g) (u : H1Compl g)
    (hu : u = resolvent g (H1ComplToLp g
      (smoothMulH1Compl g V u + smoothToH1Compl g h))) :
    ∃ w : SmoothScalar g, u = smoothToH1Compl g w := by
  obtain ⟨w, hw, he⟩ :=
    DifferentialGeometry.Analysis.HeatEquation.smooth_representative_of_memWkpChart_forall
      g (H1ComplToLp g u) (fun k => resolvent_smoothPotential_memWkpChart g V h u hu (2*k))
  let wₛ : SmoothScalar g := ⟨w, hw⟩
  have heLp : H1ComplToLp g u = smoothToLp g wₛ := by
    apply Lp.ext
    exact he.trans (MemLp.coeFn_toLp wₛ.memLp_two).symm
  refine ⟨wₛ, ?_⟩
  apply H1ComplToLp_injective_on_laplacianDomain g
    (u := ⟨u, (laplacianDomain_mem_iff g).mpr ⟨_, hu⟩⟩)
    (v := ⟨smoothToH1Compl g wₛ, smoothToH1Compl_mem_laplacianDomain wₛ⟩)
  rw [H1ComplToLp_smoothToH1Compl]
  exact heLp

end RicciFlow.Analysis
