/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialResolventRange

/-! # Smoothness of the same weak resolvent -/

noncomputable section

open Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Analysis.Laplacian.Spectral
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "Met" => SmoothRiemannianMetric I M
local notation "Sc" => C^∞⟮I, M; ℝ⟯

/-- Smoothness follows from the iterated domains of this solution.
Recover the pointwise equation through injectivity twice. -/
theorem spatial_resolvent_regular (g : Met) : SpatialResolventRegular g := by
  intro u
  let U := resolvent g (smoothToLp g u)
  have hm (k : ℕ) : U ∈ laplacianDomainPow g k := by
    cases k with
    | zero => rw [laplacianDomainPow_zero]; exact Submodule.mem_top
    | succ k =>
      obtain ⟨v, hv⟩ := spatial_resolvent_range g k u
      exact (laplacianDomainPow_succ_mem_iff g k).mpr
        ⟨smoothToLp g v, by rw [hv]⟩
  have hreg : ∀ k : ℕ, DifferentialGeometry.Analysis.Sobolev.Chart.MemWkpChart
      (I := I) (M := M) (2 * k) 2
      ((H1ComplToLp g U : Lp ℝ 2 (riemannianVolumeMeasure I M g)) : M → ℝ) :=
    fun k => memWkpChart_two_k_of_laplacianDomainPow g k (hm k)
  obtain ⟨w, hw, hwe⟩ :=
    DifferentialGeometry.Analysis.HeatEquation.smooth_representative_of_memWkpChart_forall
      (I := I) (M := M) g _ hreg
  let v : SmoothScalar g := ⟨w, hw⟩
  have hv : H1ComplToLp g (smoothToH1Compl g v) = H1ComplToLp g U := by
    rw [H1ComplToLp_smoothToH1Compl]
    apply Lp.ext
    exact (MemLp.coeFn_toLp v.memLp_two).trans hwe.symm
  have hU : U ∈ laplacianDomain g := by rw [← laplacianDomainPow_one]; exact hm 1
  have he : smoothToH1Compl g v = U :=
    H1ComplToLp_injective_on_laplacianDomain g
      (u := ⟨_, smoothToH1Compl_mem_laplacianDomain v⟩) (v := ⟨U, hU⟩) hv
  refine ⟨v, he, smoothToLp_injective g (resolvent_injective g ?_)⟩
  rw [resolvent_smoothToLp_oneSubLapClassical]
  exact he


end MMPCheck.Projective
end
