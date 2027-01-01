/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Elliptic.RegularSublevelSmoothResolvent
import RicciFlow.Analysis.Parabolic.RegularExhaustionGeneratorResolvent

/-!
# The exhaustion generator is the distributional Riemannian Laplacian

Compactly supported smooth functions belong to the actual generator graph,
with their actual Riemannian Laplacian as value. The proof passes the exact
compact-domain resolvent identity through exhaustion. Self-adjointness and
resolvent inversion then give the distributional generator and resolvent
equations against every compactly supported smooth test.

These are L² and distributional identities. They do not yet supply smooth
representatives of arbitrary generator-domain elements.
-/
noncomputable section
open Manifold Set Function TopologicalSpace Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Topology.Morse
open _root_.MeasureTheory
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric I M)

/-- The canonical unit resolvent sends the actual class of `F - Δ F` to that of `F`. -/
theorem regularExhaustionResolvent_smooth
    (F : M → ℝ) (hF : ContMDiff I 𝓘(ℝ, ℝ) ∞ F) (hFc : HasCompactSupport F)
    (U Z : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hU : (U : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g] F)
    (hZ : (Z : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => F x - ΔG g ⟨F, hF⟩ x)) :
    regularExhaustionResolvent I g 1 zero_lt_one Z = U := by
  obtain ⟨D⟩ := nonempty_regularSublevelExhaustion (M := M) I
  have hmono : Monotone (fun n => {x : M | D.function n x < D.level n}) := by
    apply monotone_nat_of_le_succ
    intro n x hx
    exact D.nested n (show D.function n x ≤ D.level n from hx.le)
  obtain ⟨N, hN⟩ := hFc.elim_directed_cover (fun n => {x : M | D.function n x < D.level n})
    (fun n => isOpen_lt (D.smooth n).continuous continuous_const)
    (fun x _ => by obtain ⟨n, hn⟩ := D.exhaustive x; exact mem_iUnion.mpr ⟨n, hn⟩)
    hmono.directed_le
  have heq : ∀ᶠ n in atTop, sublevelAmbientResolvent I (D.function n) (D.level n)
      (D.smooth n) (D.regular n) g (D.compact n) 1 zero_lt_one Z = U := by
    apply eventually_atTop.mpr
    refine ⟨N, fun n hn => ?_⟩
    exact sublevelAmbientResolvent_smooth I (D.function n) (D.level n)
      (D.smooth n) (D.regular n) g (D.compact n) F hF (hN.trans (hmono hn)) U Z hU hZ
  exact tendsto_nhds_unique ((tendsto_regularExhaustionResolvent I g D 1 zero_lt_one Z).congr' heq)
    tendsto_const_nhds

/-- Every compactly supported smooth scalar function has its actual Laplacian
in the canonical generator graph. -/
theorem regularExhaustionGenerator_smooth_graph
    (F : M → ℝ) (hF : ContMDiff I 𝓘(ℝ, ℝ) ∞ F) (hFc : HasCompactSupport F)
    (U V : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hU : (U : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g] F)
    (hV : (V : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g] ΔG g ⟨F, hF⟩) :
    (U, V) ∈ (regularExhaustionGenerator I g).graph := by
  apply (ContinuousLinearMap.mem_oneSubInverse_graph _ _ _).mpr
  change regularExhaustionResolvent I g 1 zero_lt_one (U - V) = U
  apply regularExhaustionResolvent_smooth I g F hF hFc U (U - V) hU
  filter_upwards [Lp.coeFn_sub U V, hU, hV] with x hsub hu hv
  exact hsub.trans (congrArg₂ (fun a b : ℝ => a - b) hu hv)

/-- The canonical positive-parameter resolvent solves the distributional equation
`(1 - τ Δ) u = Z` against every compactly supported smooth test. -/
theorem regularExhaustionResolvent_weak_laplacian
    (τ : ℝ) (hτ : 0 < τ) (Z : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (φ : C^∞⟮I, M; ℝ⟯) (hc : HasCompactSupport (φ : M → ℝ)) :
    (∫ x, regularExhaustionResolvent I g τ hτ Z x * (φ x - τ * ΔG g φ x)
      ∂riemannianVolumeMeasure I M g) =
      ∫ x, Z x * φ x ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hφ : MemLp (φ : M → ℝ) 2 μ := φ.contMDiff.continuous.memLp_of_hasCompactSupport hc
  have hΔc : HasCompactSupport (ΔG g φ) :=
    DifferentialGeometry.Integral.DivergenceTheorem.hasCompactSupport_divergence_g g
      (hasCompactSupport_grad_g g φ hc)
  have hΔ : MemLp (ΔG g φ) 2 μ := (Δ_g_contMDiff g φ).continuous.memLp_of_hasCompactSupport hΔc
  let U := hφ.toLp (φ : M → ℝ)
  let V := hΔ.toLp (ΔG g φ)
  have hgraph := regularExhaustionGenerator_smooth_graph I g
    (φ : M → ℝ) φ.contMDiff hc U V (MemLp.coeFn_toLp hφ) (MemLp.coeFn_toLp hΔ)
  obtain ⟨u, hu, hv⟩ := (regularExhaustionGenerator I g).mem_graph_iff.mp hgraph
  have hR := regularExhaustionResolvent_oneSub_generator I g τ hτ u
  rw [hu, hv] at hR
  have h := regularExhaustionResolvent_inner I g τ hτ Z (U - τ • V)
  rw [hR] at h
  have htest : ((U - τ • V : Lp ℝ 2 μ) : M → ℝ) =ᵐ[μ]
      (fun x => φ x - τ * ΔG g φ x) := by
    filter_upwards [Lp.coeFn_sub U (τ • V), Lp.coeFn_smul τ V,
      MemLp.coeFn_toLp hφ, MemLp.coeFn_toLp hΔ] with x hsub hsmul hu hv
    change U x = φ x at hu
    change V x = ΔG g φ x at hv
    change (τ • V) x = τ * V x at hsmul
    calc
      (U - τ • V) x = U x - (τ • V) x := hsub
      _ = φ x - τ * ΔG g φ x := congrArg₂ (fun a b : ℝ => a - b) hu
        (hsmul.trans (congrArg (fun z => τ * z) hv))
  have hleft : inner ℝ (regularExhaustionResolvent I g τ hτ Z) (U - τ • V) =
      ∫ x, regularExhaustionResolvent I g τ hτ Z x * (φ x - τ * ΔG g φ x) ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [htest] with x hx
    simp only [RCLike.inner_apply, conj_trivial, hx]
    ring
  have hright : inner ℝ Z U = ∫ x, Z x * φ x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp hφ] with x hx
    change U x = φ x at hx
    simp only [RCLike.inner_apply, conj_trivial, hx]
    ring
  exact hleft.symm.trans (h.trans hright)

/-- Every actual generator-domain element has generator equal to its
distributional Riemannian Laplacian. -/
theorem regularExhaustionGenerator_weak_laplacian
    (u : (regularExhaustionGenerator I g).domain)
    (φ : C^∞⟮I, M; ℝ⟯) (hc : HasCompactSupport (φ : M → ℝ)) :
    (∫ x, regularExhaustionGenerator I g u x * φ x ∂riemannianVolumeMeasure I M g) =
      ∫ x, (u : Lp ℝ 2 (riemannianVolumeMeasure I M g)) x * ΔG g φ x
        ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let A := regularExhaustionGenerator I g
  have hφ : MemLp (φ : M → ℝ) 2 μ := φ.contMDiff.continuous.memLp_of_hasCompactSupport hc
  have hΔc : HasCompactSupport (ΔG g φ) :=
    DifferentialGeometry.Integral.DivergenceTheorem.hasCompactSupport_divergence_g g
      (hasCompactSupport_grad_g g φ hc)
  have hΔ : MemLp (ΔG g φ) 2 μ := (Δ_g_contMDiff g φ).continuous.memLp_of_hasCompactSupport hΔc
  let U := hφ.toLp (φ : M → ℝ)
  let V := hΔ.toLp (ΔG g φ)
  have hgraph := regularExhaustionGenerator_smooth_graph I g
    (φ : M → ℝ) φ.contMDiff hc U V (MemLp.coeFn_toLp hφ) (MemLp.coeFn_toLp hΔ)
  obtain ⟨v, hv, hAv⟩ := A.mem_graph_iff.mp hgraph
  have hself : A.adjoint = A := regularExhaustionGenerator_isSelfAdjoint I g
  have hformal := A.adjoint_isFormalAdjoint
    (regularExhaustionGenerator_isSelfAdjoint I g).dense_domain
  rw [hself] at hformal
  have h := hformal u v
  rw [hv, hAv] at h
  have hpair (X Y : Lp ℝ 2 μ) (ψ : M → ℝ) (hY : (Y : M → ℝ) =ᵐ[μ] ψ) :
      inner ℝ X Y = ∫ x, X x * ψ x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hY] with x hx
    simp only [RCLike.inner_apply, conj_trivial, hx]
    ring
  exact (hpair (A u) U φ (MemLp.coeFn_toLp hφ)).symm.trans
    (h.trans (hpair u V (ΔG g φ) (MemLp.coeFn_toLp hΔ)))

end DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
