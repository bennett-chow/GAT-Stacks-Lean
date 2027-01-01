/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.HarmonicDatum
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.PoissonDatum

/-! Construction of a bounded Poisson solution with prescribed compact Lipschitz boundary data. -/

noncomputable section
open Bundle Manifold Filter Set MeasureTheory
open scoped Topology ContDiff ENNReal NNReal Manifold RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Geometry.Operator Geometry.Connection
  Integral.Measure Integral.L2 Analysis.Parabolic.TensorSpectral Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Correct the negative of a compact Lipschitz datum χ to a smooth Poisson solution b.
Its difference w=b+χ belongs to H¹₀, and its variational equation holds for every H¹₀ test. -/
theorem exists_compact_datum_poisson_correction (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (hn : 2 ≤ Module.finrank ℝ E) (o y : M)
    {R q : ℝ} (hR : 0 < R) (hq : 0 ≤ q) (hy : 2 * R ≤ (riemannianEDistOf g o y).toReal)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (9 * R))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {χ : M → ℝ} {L : ℝ≥0} {B A c : ℝ} (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hL : ∀ x y, edist (χ x) (χ y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (hc : HasCompactSupport χ) (hχ : ∀ x, |χ x| ≤ B)
    (z : TensorH1Compl g 0 0) (hz : (tensorH1ScalarLpNoncompact g z : M → ℝ)
      =ᵐ[riemannianVolumeMeasure I M g] χ)
    (P : compactlySupportedSmoothFunctions I M) (hP : ∀ x, |P.val x| ≤ A)
    (hΔ : ∀ x ∈ riemannianBallOf g o R, laplacian (LeviCivita g) g P.val x = c) :
    let U := riemannianBallOf g o R
    let μ := riemannianVolumeMeasure I M g
    let D := tensorCovGradL2Compl g 0 0
    let J := tensorH1ScalarLpNoncompact g
    ∃ (w : TensorH1Compl g 0 0) (b : M → ℝ), w ∈ scalarH10 g U ∧
      (J (w - z) : M → ℝ) =ᵐ[μ] b ∧ ContMDiffOn I 𝓘(ℝ, ℝ) ∞ b U ∧
      (∀ x ∈ U, laplacian (LeviCivita g) g b x = c ∧ |b x| ≤ B + 2 * A) ∧
      ∀ v ∈ scalarH10 g U, ⟪D (w - z), D v⟫_ℝ = -c * ∫ x in U, J v x ∂μ := by
  intro U μ D J
  let a : TensorH1Compl g 0 0 := smoothToTensorH1Compl g 0 0 ⟨SmoothCcTensor.ofScalar g P⟩
  have ha : (J a : M → ℝ) =ᵐ[μ] (P.val : M → ℝ) := by
    dsimp only [J, a]
    rw [tensorH1ScalarLpNoncompact_smooth]
    simpa only [SmoothCcTensor.scalar0_ofScalar] using
      MemLp.coeFn_toLp (SmoothCcTensor.memLp_scalar0 g (SmoothCcTensor.ofScalar g P) 2)
  let f := fun x => -(χ x + P.val x)
  let v₀ := -(z + a)
  have hrep : (J v₀ : M → ℝ) =ᵐ[μ] f := by
    dsimp only [v₀]
    rw [map_neg, map_add]
    filter_upwards [Lp.coeFn_neg (J z + J a), Lp.coeFn_add (J z) (J a), hz, ha]
      with x hx hsum hxz hxa
    rw [hx]
    change -(J z + J a) x = _
    rw [hsum]
    change -(J z x + J a x) = _
    rw [hxz, hxa]
  obtain ⟨L', _, hLip⟩ := Geometry.exists_riemannian_lipschitz_of_contMDiff_of_hasCompactSupport
    g (P.val.contMDiff.of_le (by simp)) P.property
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  have hsum : LipschitzWith (L + L') f :=
    ((show LipschitzWith L χ from hL).add (show LipschitzWith L' (P.val : M → ℝ) from hLip)).neg
  have hm : HasCompactSupport f := (hc.add P.property).neg
  have hbnd (x : M) : |f x| ≤ B + A := by
    rw [show f x = -(χ x + P.val x) from rfl, abs_neg]
    exact (abs_add_le _ _).trans (add_le_add (hχ x) (hP x))
  obtain ⟨u, h, hu, hh, hhu, hΔh, hbh, horth⟩ :=
    exists_bounded_harmonic_lift_of_compact_lipschitz g hg hn o y hR hq hy hRic
      (add_nonneg hB hA) hsum hm hbnd v₀ hrep
  let w := u - v₀
  let b := fun x => h x + P.val x
  have hdiff : w - z = u + a := by dsimp [w, v₀]; abel
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  refine ⟨w, b, hu, ?_, hh.add P.val.contMDiff.contMDiffOn, ?_, ?_⟩
  · rw [hdiff, map_add]
    filter_upwards [Lp.coeFn_add (J u) (J a), hhu, ha] with x hx hhx hax
    rw [hx]
    change J u x + J a x = _
    rw [← hhx, hax]
  · intro x hx
    have hhx := hh.contMDiffAt (hU.mem_nhds hx)
    have hpx := P.val.contMDiff.contMDiffAt (x := x)
    constructor
    · have hnear : ∀ᶠ z in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) h z :=
        ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by decide)).mp
          (hhx.of_le (by simp))).mono fun _ hs => hs.mdifferentiableAt (by simp)
      change laplacian (LeviCivita g) g (fun z => h z + P.val z) x = c
      rw [laplacian_add_at _ _ hnear
        (Eventually.of_forall (P.val.contMDiff.mdifferentiable (by simp)))
        ((gradientFun_contMDiffAt g hhx).mdifferentiableAt (by simp))
        ((gradientFun_contMDiffAt g hpx).mdifferentiableAt (by simp)), hΔh x hx, hΔ x hx, zero_add]
    · exact (abs_add_le _ _).trans ((add_le_add (hbh x hx) (hP x)).trans_eq (by ring))
  · intro v hv
    rw [hdiff, map_add, inner_add_left, horth v hv, zero_add]
    exact compact_datum_dirichlet_pairing g P hΔ v hv hU.measurableSet

end DifferentialGeometry
