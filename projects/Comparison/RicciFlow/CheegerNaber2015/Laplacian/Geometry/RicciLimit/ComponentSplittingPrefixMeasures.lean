/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Splitting.Component
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.CompactHarmonicExteriorMeasure
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
import DifferentialGeometry.Geometry.Comparison.Distance.Continuity

/-! Native prefix Laplacians constructed directly from actual component splitting. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Actual splitting on the original ball constructs finite native Laplacians
of every prefix on any strictly interior recentered ball. No measure family,
cutoff, derivative bounds or exclusion of rank loss is supplied by the caller. -/
theorem IsComponentSplittingOnBall.exists_prefix_laplacians_on_ball
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ}
    {o : M} {r ε : ℝ} (h : IsComponentSplittingOnBall g u o r ε)
    (hg : RiemannianMetricComplete g) {κ : ℝ} (hκ : 0 ≤ κ)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o r) (-κ))
    {x : M} {s R : ℝ} (hx : x ∈ riemannianBallOf g o s)
    (hR : 0 ≤ R) (hinside : s + R < r) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let q : Fin (k + 1) → M → ℝ := fun ℓ y =>
      letI : NormedSpace ℝ (TangentSpace I y) := inferInstance
      letI : InnerProductSpace ℝ (TangentSpace I y →L[ℝ] ℝ) := inferInstance
      ‖exteriorPower.ιMulti ℝ ℓ.val
        (show Fin ℓ.val → TangentSpace I y →L[ℝ] ℝ from fun a =>
          mfderiv I 𝓘(ℝ, ℝ) (u (Fin.castLE (Nat.le_of_lt_succ ℓ.isLt) a)) y)‖;
    ∃ σ : Fin (k + 1) → SignedMeasure M, ∀ ℓ,
      IsFiniteMeasure (σ ℓ).variation ∧
      (σ ℓ).variation (riemannianBallOf g o r)ᶜ = 0 ∧
      ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
        tsupport (φ : M → ℝ) ⊆ riemannianBallOf g x R →
        (∫ y, q ℓ y * ΔG g φ y ∂riemannianVolumeMeasure I M g) =
          ∫ᵛ y, φ y ∂<•σ ℓ := by
  have hs : 0 < s := ENNReal.ofReal_pos.mp
    (lt_of_le_of_lt bot_le (show riemannianEDistOf g o x < ENNReal.ofReal s from hx))
  have hU : IsOpen (riemannianBallOf g o r) :=
    isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hK : IsCompact (riemannianClosedBallOf g x R) := hg.closedEBall_isCompact x R
  have hKU : riemannianClosedBallOf g x R ⊆ riemannianBallOf g o r := by
    intro y hy
    change riemannianEDistOf g o y < ENNReal.ofReal r
    calc
      riemannianEDistOf g o y ≤ riemannianEDistOf g o x + riemannianEDistOf g x y :=
        riemannianEDistOf_triangle g o x y
      _ ≤ ENNReal.ofReal s + ENNReal.ofReal R := add_le_add
        (show riemannianEDistOf g o x < ENNReal.ofReal s from hx).le hy
      _ = ENNReal.ofReal (s + R) := (ENNReal.ofReal_add hs.le hR).symm
      _ < ENNReal.ofReal r := (ENNReal.ofReal_lt_ofReal_iff h.radius_pos).2 hinside
  have hex (ℓ : Fin (k + 1)) := exists_signed_measure_laplacian_exterior_on_compact
    g (fun a : Fin ℓ.val => u (Fin.castLE (Nat.le_of_lt_succ ℓ.isLt) a))
    hU hK hKU (fun a => h.smooth _) (fun a => h.harmonic _)
    (show 0 ≤ 1 + ε by linarith [h.tolerance_pos]) hκ
    (fun y hy a => h.gradient _ y hy) hRic
  choose σ hfinite hsupp htest using hex
  refine ⟨σ, fun ℓ => ⟨hfinite ℓ, hsupp ℓ, ?_⟩⟩
  intro φ hc hb
  exact htest ℓ φ hc (fun y hy =>
    (show riemannianEDistOf g x y < ENNReal.ofReal R from hb hy).le)
end DifferentialGeometry
