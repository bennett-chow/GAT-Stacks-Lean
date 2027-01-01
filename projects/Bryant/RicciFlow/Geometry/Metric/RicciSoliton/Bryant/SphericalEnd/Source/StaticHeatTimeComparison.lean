/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticHeatComparison

/-! # Linear-in-time comparison for bounded heat evolutions

The time barrier `Ct` gives the sharp linear response to a bounded forcing.
Only separate classical differentiation and joint continuity are used.
Consequently this comparison can establish temporal Lipschitz bounds before
upgrading a source heat presentation to joint space-time smoothness.
-/
open Bundle Filter Set Real
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.PDE.RicciFlow
open scoped ENNReal Manifold ContDiff Topology
namespace BryantBlueprint.SphericalEnd
noncomputable section
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
  [ConnectedSpace M] [VectorBundle ℝ E (TangentSpace I : M → Type _)]
  (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
  (hric : ∀ x (v w : TangentSpace I x), ricciTensor g x v w = 0)
  {T : ℝ} (hT : 0 < T)

private def heatTestInterval (T : ℝ) := RealTimeInterval.ancient (T + 1)
private abbrev heatTestFamily (g : SmoothRiemannianMetric I M) (T : ℝ) :=
  flowG (SolutionOn.const g (heatTestInterval T))

include hg hric hT in
private theorem bounded_forcing_upper (q : ℝ → M → ℝ) {B C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ t ∈ Icc 0 T, ∀ x, q t x ≤ B)
    (hinit : ∀ x, q 0 x ≤ 0)
    (hu : ContinuousOn (fun z : ℝ × M => q z.1 z.2) (Icc 0 T ×ˢ univ))
    (hqt : ∀ t ∈ Ioc 0 T, ∀ x, DifferentiableWithinAt ℝ (fun s => q s x) (Icc 0 T) t)
    (hqs : ∀ t ∈ Ioc 0 T, ContMDiff I 𝓘(ℝ, ℝ) ∞ (q t))
    (hP : ∀ t ∈ Ioc 0 T, ∀ x, parabolicOperatorWithDrift (heatTestFamily g T) T
      (fun _ _ => 0) q t x ≤ C) : ∀ t ∈ Icc 0 T, ∀ x, q t x ≤ C * t := by
  let G := heatTestFamily g T
  let k := fun (τ : ℝ) (_ : M) => C * τ
  have hk (t : ℝ) : HasDerivAt (fun z => C * z) C t := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul C
  have H := Analysis.nonpositive_of_heat_subsolution_and_cutoffs G T hT
    (fun s y => q s y - k s y) B (hu.sub (continuous_const.mul continuous_fst).continuousOn)
    (fun t ht ht' x => (hqt t ⟨ht', ht.2⟩ x).sub (hk t).differentiableAt.differentiableWithinAt)
    (fun t ht ht' => (hqs t ⟨ht', ht.2⟩).sub contMDiff_const)
    (fun x => by simpa only [k, mul_zero, sub_zero] using hinit x)
    (fun t ht x => (sub_le_self _ (mul_nonneg hC ht.1)).trans (hb t ht x)) (by
      intro t ht ht' x
      have hs := hqs t ⟨ht', ht.2⟩
      rw [parabolic_sub G T (fun _ _ => 0) q k t x (hqt t ⟨ht', ht.2⟩ x)
        (hk t).differentiableAt.differentiableWithinAt
        (fun y => hs.mdifferentiableAt (x := y) (by simp)) (fun _ => mdifferentiableAt_const)
        (gradientFun_mdiffAt g hs x) (gradientFun_mdiffAt g contMDiff_const x)]
      have hp : parabolicOperatorWithDrift G T (fun _ _ => 0) k t x = C := by
        unfold parabolicOperatorWithDrift heatOperatorWithDrift laplacianAt driftTerm
        rw [(hk t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT t ht),
          laplacian_const]
        simp
      rw [hp]
      exact sub_nonpos.mpr (hP t ⟨ht', ht.2⟩ x)) (fun o =>
        nonempty_heatBarrierCutoffSequence_of_ricciFlat g hg hric hT
          (fun _ hz => by simp [heatTestInterval]; linarith [hz.2])
          (fun _ hz => by simp [heatTestInterval]; linarith [hz.2]) o)
  exact fun t ht x => sub_nonpos.mp (H t ht x)

include hg hric hT in
/-- The deviation from a smooth initial test is bounded by elapsed time times the
supremum bound on its Laplacian. No joint higher regularity of `u` is assumed. -/
theorem abs_heat_sub_initial_le_elapsed_of_bounded_laplacian
    (u : ℝ → M → ℝ) (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    {B C : ℝ} (hC : 0 ≤ C) (hb : ∀ t ∈ Icc 0 T, ∀ x, |u t x - φ x| ≤ B)
    (hinit : ∀ x, u 0 x = φ x)
    (hu : ContinuousOn (fun z : ℝ × M => u z.1 z.2) (Icc 0 T ×ˢ univ))
    (hs : ∀ t ∈ Ioc 0 T, ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t))
    (hpde : ∀ t ∈ Ioc 0 T, ∀ x, HasDerivWithinAt (fun s => u s x)
      (laplacian (Connection.LeviCivita g) g (u t) x) (Icc 0 T) t)
    (hLap : ∀ x, |laplacian (Connection.LeviCivita g) g φ x| ≤ C) :
    ∀ t ∈ Icc 0 T, ∀ x, |u t x - φ x| ≤ C * t := by
  let q := fun t x => u t x - φ x
  let G := heatTestFamily g T
  have hc := hu.sub (hφ.continuous.comp continuous_snd).continuousOn
  have ht' (t : ℝ) (ht : t ∈ Ioc 0 T) (x : M) :
      DifferentiableWithinAt ℝ (fun s => q s x) (Icc 0 T) t :=
    (hpde t ht x).differentiableWithinAt.sub_const _
  have hs' (t : ℝ) (ht : t ∈ Ioc 0 T) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (q t) := (hs t ht).sub hφ
  have hqP (t : ℝ) (ht : t ∈ Ioc 0 T) (x : M) :
      parabolicOperatorWithDrift G T (fun _ _ => 0) q t x =
      laplacian (Connection.LeviCivita g) g φ x := by
    rw [show q = (fun s y => u s y - (fun _ : ℝ => φ) s y) from rfl,
      parabolic_sub G T (fun _ _ => 0) u (fun _ => φ) t x (hpde t ht x).differentiableWithinAt
        (differentiableWithinAt_const (φ x))
        (fun y => (hs t ht).mdifferentiableAt (x := y) (by simp))
        (fun y => hφ.mdifferentiableAt (x := y) (by simp))
        (gradientFun_mdiffAt g (hs t ht) x) (gradientFun_mdiffAt g hφ x)]
    have hud := (hpde t ht x).derivWithin (uniqueDiffOn_Icc hT t ⟨ht.1.le, ht.2⟩)
    unfold parabolicOperatorWithDrift heatOperatorWithDrift laplacianAt driftTerm
    simp only [hud, map_zero, zero_apply, add_zero]
    rw [(hasDerivWithinAt_const t (Icc 0 T) (φ x)).derivWithin
      (uniqueDiffOn_Icc hT t ⟨ht.1.le, ht.2⟩)]
    change laplacian (Connection.LeviCivita g) g (u t) x -
      laplacian (Connection.LeviCivita g) g (u t) x -
      (0 - laplacian (Connection.LeviCivita g) g φ x) = _
    ring
  have hplus := bounded_forcing_upper g hg hric hT q hC
    (fun t ht x => (le_abs_self _).trans (hb t ht x)) (fun x => by simp [q, hinit]) hc ht' hs'
    (fun t ht x => (hqP t ht x).trans_le (abs_le.mp (hLap x)).2)
  have hminus := bounded_forcing_upper g hg hric hT (fun t x => -q t x) hC
    (fun t ht x => (neg_le_abs _).trans (hb t ht x)) (fun x => by simp [q, hinit]) hc.neg
    (fun t ht x => (ht' t ht x).neg) (fun t ht => (hs' t ht).neg) (by
      intro t ht x
      rw [parabolic_neg G T (fun _ _ => 0) q t x (ht' t ht x)
        (fun y => (hs' t ht).mdifferentiableAt (x := y) (by simp))
        (gradientFun_mdiffAt g (hs' t ht) x), hqP t ht x]
      linarith only [(abs_le.mp (hLap x)).1])
  exact fun t ht x => abs_le.mpr ⟨neg_le.mp (hminus t ht x), hplus t ht x⟩

end
end BryantBlueprint.SphericalEnd
