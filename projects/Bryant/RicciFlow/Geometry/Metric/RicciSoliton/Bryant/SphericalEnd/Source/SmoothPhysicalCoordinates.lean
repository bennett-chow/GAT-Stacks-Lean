/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalCoordinateExtension
import RicciFlow.Bamler.MetricFlow.ConvergenceChartLocalIdentificationGeneric

/-! # Extending Euclidean coordinate systems from lifted compact physical patches -/
noncomputable section
open Set Filter Topology DifferentialGeometry DifferentialGeometry.Geometry Manifold
open RicciFlow.Geometry
open scoped ContDiff Manifold ENNReal NNReal Topology
namespace BryantBlueprint.SphericalEnd

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]

/-- A Euclidean coordinate system extends near its compact core with simultaneous
exact agreement. Its global Lipschitz constant depends only on dimension and
the initial bound in ambient distance. -/
theorem exists_smooth_euclidean_coordinate_extension (g : SmoothRiemannianMetric I M)
    {d : ℕ} {L : ℝ≥0} (hL : 0 < L) {f : M → EuclideanSpace ℝ (Fin d)} {C U : Set M}
    (hC : IsClosed C) (hU : IsOpen U) (hCU : C ⊆ U)
    (hf : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ f U)
    (hLip : ∀ x ∈ U, ∀ y ∈ U, edist (f x) (f y) ≤ L * riemannianEDistOf g x y) :
    ∃ Q : M → EuclideanSpace ℝ (Fin d), ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ Q ∧
      (∀ᶠ p in 𝓝ˢ C, Q p = f p) ∧
      ∀ p q, edist (Q p) (Q q) ≤ (((d : ℝ≥0) ^ (1 / (2 : ℝ≥0∞)).toReal : ℝ≥0) : ℝ≥0∞) *
        (4 * (L : ℝ≥0∞)) * riemannianEDistOf g p q := by
  classical
  have hex (i : Fin d) := exists_smooth_coordinate_extension g hL hC hU hCU
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contMDiff.comp_contMDiffOn hf)
    (fun x hx y hy => (PiLp.edist_apply_le (f x) (f y) i).trans (hLip x hx y hy))
    (ε := 1) zero_lt_one
  choose G hG _ hGL using hex
  let F (p : M) := fun i => G i p
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  let Q (p : M) := WithLp.toLp 2 (F p)
  refine ⟨Q,e.symm.toContinuousLinearMap.contMDiff.comp
    (contMDiff_pi_space.mpr (fun i => (G i).contMDiff)),?_,?_⟩
  · filter_upwards [eventually_all.mpr hG] with z hz
    ext i
    exact hz i
  · intro x y
    have hF : edist (F x) (F y) ≤ (4 * (L : ℝ≥0∞)) * riemannianEDistOf g x y := by
      simpa only [edist_pi_def,Finset.sup_le_iff,Finset.mem_univ,forall_true_left] using
        show ∀ i, edist (F x i) (F y i) ≤ (4 * (L : ℝ≥0∞)) * riemannianEDistOf g x y from
          fun i => hGL i x y
    have hh := (PiLp.lipschitzWith_toLp 2 (fun _ : Fin d => ℝ)) (F x) (F y)
    apply hh.trans
    simpa only [Fintype.card_fin,mul_assoc] using
      (mul_le_mul_right hF (((d : ℝ≥0) ^ (1 / (2 : ℝ≥0∞)).toReal : ℝ≥0) : ℝ≥0∞))

open Bamler in
/-- The extended map is an actual inverse Euclidean coordinate map on the
physical image of each closed core. The source partial diffeomorphism may
have a disconnected domain, covering multiple disjoint chart pieces. -/
theorem exists_smooth_inverse_physical_coordinates {n : ℕ} {N : Type*}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] [PreconnectedSpace N]
    (g : SmoothRiemannianMetric (𝓡 n) N) {σ : EuclideanSpace ℝ (Fin n) → N}
    {C U : Set (EuclideanSpace ℝ (Fin n))} (hC : IsCompact C)
    (hU : IsOpen U) (hCU : C ⊆ U) (hσ : IsLocalDiffeomorphOn (𝓡 n) (𝓡 n) ∞ σ U)
    (hinj : InjOn σ U) {L : ℝ≥0} (hL : 0 < L)
    (hLip : ∀ x ∈ U, ∀ y ∈ U, edist x y ≤ L * riemannianEDistOf g (σ x) (σ y)) :
    ∃ Q : N → EuclideanSpace ℝ (Fin n), ContMDiff (𝓡 n) (𝓡 n) ∞ Q ∧
      (∀ x ∈ C, ∀ᶠ y in 𝓝 x, Q (σ y) = y) ∧
      ∀ p q, edist (Q p) (Q q) ≤ (((n : ℝ≥0) ^ (1 / (2 : ℝ≥0∞)).toReal : ℝ≥0) : ℝ≥0∞) *
        (4 * (L : ℝ≥0∞)) * riemannianEDistOf g p q := by
  let D := partialDiffeomorphOfInjOnOpen σ hU hσ hinj
  have hsrc : D.source = U := rfl
  have htgt : D.target = σ '' U := rfl
  have hc : IsCompact (σ '' C) := hC.image_of_continuousOn (hσ.contMDiffOn.continuousOn.mono hCU)
  have hf (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ U) : D.symm (σ x) = x := D.left_inv hx
  obtain ⟨Q,hQ,heq,hQL⟩ := exists_smooth_euclidean_coordinate_extension g hL hc.isClosed
    D.open_target (htgt ▸ image_mono hCU) D.symm.contMDiffOn_toFun (by
      intro a ha b hb
      obtain ⟨x,hx,rfl⟩ := (htgt ▸ ha)
      obtain ⟨y,hy,rfl⟩ := (htgt ▸ hb)
      rw [hf x hx,hf y hy]
      exact hLip x hx y hy)
  refine ⟨Q,hQ,?_,hQL⟩
  intro x hx
  have hcont := (hσ.contMDiffOn.continuousOn x (hCU hx)).continuousAt (hU.mem_nhds (hCU hx))
  filter_upwards [hU.mem_nhds (hCU hx),
    hcont.tendsto.eventually (nhds_le_nhdsSet (mem_image_of_mem σ hx) heq)] with y hy hyQ
  exact hyQ.trans (hf y hy)

end BryantBlueprint.SphericalEnd
