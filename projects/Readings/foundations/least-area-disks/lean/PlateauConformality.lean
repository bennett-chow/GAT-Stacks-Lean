/-
Copyright 2026 The DifferentialGeometry contributors. Licensed under Apache-2.0.
Source: DifferentialGeometry/Geometry/MinimalSurface/Plateau/Conformality.lean,
revision 10ddf1ae376ca4679fbeca5631e37de9f1a32342.
The book has added reader markers, named checks and the license text,
and placed one existing proof term after by exact for the statement display.
-/
import DifferentialGeometry.Geometry.HarmonicMap.HopfDifferential
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Regularity.SmoothHarmonicMap
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Energy.StressCoordinates
import DifferentialGeometry.Analysis.Integration.Lp.QuadraticResidual
import DifferentialGeometry.Analysis.Complex.HolomorphicMoments
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Energy.Attainment
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Energy.BoundaryRecovery
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Energy.RecoveryStationarity

section

noncomputable section

open Manifold Set Filter MeasureTheory
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]

local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "F" => EuclideanSpace ℝ (Fin n)

theorem differentiableOn_hopfDifferentialCoefficient_representative_of_minimizing_sequence
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ Φ)
    {r : F → M} {U : Set F} (hU : IsOpen U)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ r U)
    (hΦU : range Φ ⊆ U) (hleft : Function.LeftInverse r Φ)
    {γ : freeLoop M} (u : ℕ → C(closedDisk, M))
    (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun v : C(closedDisk, M) => riemannianDiskEnergy g v) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (hs : ∀ n i, DeGiorgi.MemW1pWitness 2
      (fun x => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) i)
      (Metric.ball 0 1))
    (w : V → F) (hw : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => w x i) (Metric.ball 0 1))
    (hrep : ∀ n i j, (fun x => (hs n i).weakGrad x j) =ᵐ[
      volume.restrict (Metric.ball (0 : V) 1)]
      (fun x => fderiv ℝ
        (fun y => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm y)) i)
        x (EuclideanSpace.single j 1)))
    (hL2 : Tendsto (fun n => eLpNorm (fun x =>
      Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) - w x)
      2 (volume.restrict (Metric.ball 0 1))) atTop (𝓝 0))
    (hae : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : V) 1),
      Tendsto (fun n => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)))
        atTop (𝓝 (w x)))
    (hweak : ∀ i (z : Lp V 2 (volume.restrict (Metric.ball 0 1))),
      Tendsto (fun n => inner ℝ (DeGiorgi.gradLpOfWitness (hs n i)) z) atTop
        (𝓝 (inner ℝ (DeGiorgi.gradLpOfWitness (hw i)) z)))
    (v : V → F)
    (hvc : ContinuousOn v (Metric.ball (0 : V) 1))
    (hvw : v =ᵐ[volume.restrict (Metric.ball (0 : V) 1)] w)
    (hvK : MapsTo v (Metric.ball (0 : V) 1) (range Φ))
    : DifferentiableOn ℂ (hopfDifferentialCoefficient g
        (fun z => r (v (Complex.orthonormalBasisOneI.repr z)))) (Metric.ball (0 : ℂ) 1) := by
  let hv (i : Fin n) := (hw i).congr
    (hvw.symm.mono fun x hx => congrArg (fun y : F => y i) hx)
  let e := Complex.orthonormalBasisOneI.repr
  have hrv := (contMDiffOn_representative_of_minimizing_sequence
    g hΦ hU hr hΦU hleft u hu hmin hs w hw hrep hL2 hae hweak v hv hvc hvw hvK).1
  have hW : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞
      (fun z => r (v (e z))) (Metric.ball (0 : ℂ) 1) :=
    hrv.comp e.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffOn (fun z hz => by
      change e z ∈ Metric.ball (0 : V) 1
      simpa only [Metric.mem_ball, dist_zero_right, e.norm_map] using hz)
  exact differentiableOn_hopfDifferentialCoefficient g Metric.isOpen_ball hW
    (diskMapTension_representative_eq_zero_of_minimizing_sequence
      g hΦ hU hr hΦU hleft u hu hmin hs w hw hrep hL2 hae hweak v hv hvc hvw hvK)

end DifferentialGeometry.Geometry

end

noncomputable section

open Manifold Set Filter MeasureTheory
open DifferentialGeometry.Topology DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem norm_hopfDifferentialCoefficient_le_diskMapEnergyDensity
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (U : ℂ → M) (z : ℂ) :
    ‖hopfDifferentialCoefficient g U z‖ ≤ diskMapEnergyDensity g U z := by
  let Q : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := (g.inner (U z)).bilinearComp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z)
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z)
  have hp : LinearMap.IsPosSemidef Q.toBilinForm :=
    pullbackMetricCoefficients_isPosSemidef g U z
  have hc := hp.abs_apply_le_mul_self_add_inv_mul_self (1 : ℂ) Complex.I
    (show (0 : ℝ) < 1 by norm_num)
  simp only [one_mul, inv_one] at hc
  have ha := metric_inner_self_nonneg g (U z) (diskMapPartial U z 1)
  have hb := metric_inner_self_nonneg g (U z) (diskMapPartial U z Complex.I)
  change 0 ≤ Q 1 1 at ha
  change 0 ≤ Q Complex.I Complex.I at hb
  change |Q 1 Complex.I| ≤ (Q 1 1 + Q Complex.I Complex.I) / 2 at hc
  have hab : |Q 1 1 - Q Complex.I Complex.I| ≤ Q 1 1 + Q Complex.I Complex.I :=
    abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hn := Complex.norm_le_abs_re_add_abs_im (hopfDifferentialCoefficient g U z)
  change ‖hopfDifferentialCoefficient g U z‖ ≤ (Q 1 1 + Q Complex.I Complex.I) / 2
  apply hn.trans
  change |(Q 1 1 - Q Complex.I Complex.I) / 4| + |-Q 1 Complex.I / 2| ≤ _
  rw [abs_div, abs_div, abs_neg]
  norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 4),
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

theorem integrableOn_hopfDifferentialCoefficient
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {Ω : Set ℂ}
    (hm : AEStronglyMeasurable (hopfDifferentialCoefficient g U) (volume.restrict Ω))
    (henergy : IntegrableOn (diskMapEnergyDensity g U) Ω) :
    IntegrableOn (hopfDifferentialCoefficient g U) Ω := by
  exact henergy.mono' hm (Eventually.of_forall fun z =>
    norm_hopfDifferentialCoefficient_le_diskMapEnergyDensity g U z)

-- BEGIN READER integrableOn_hopfDifferentialCoefficient_of_differentiableOn
theorem integrableOn_hopfDifferentialCoefficient_of_differentiableOn
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {Ω : Set ℂ}
    (hΩ : MeasurableSet Ω)
    (hhol : DifferentiableOn ℂ (hopfDifferentialCoefficient g U) Ω)
    (henergy : IntegrableOn (diskMapEnergyDensity g U) Ω) :
    IntegrableOn (hopfDifferentialCoefficient g U) Ω := by
  exact integrableOn_hopfDifferentialCoefficient g (hhol.continuousOn.aestronglyMeasurable hΩ) henergy
-- END READER integrableOn_hopfDifferentialCoefficient_of_differentiableOn

theorem radial_energy_difference_eq_re_hopf
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (U : ℂ → M) (z : ℂ) :
    (diskMapDirectionalEnergyDensity g U (fun z => radialDirection z) z -
      diskMapDirectionalEnergyDensity g U (fun z => Complex.I * (radialDirection z : ℂ)) z) / 2 =
      2 * (hopfDifferentialCoefficient g U z * (radialDirection z : ℂ) ^ 2).re := by
  let Q : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := (g.inner (U z)).bilinearComp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z)
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z)
  have hs : Q Complex.I 1 = Q 1 Complex.I := g.symm _ _ _
  change (Q (radialDirection z) (radialDirection z) -
    Q (Complex.I * (radialDirection z : ℂ)) (Complex.I * (radialDirection z : ℂ))) / 2 = _
  rw [bilinear_quadratic_sub_quarter_turn, hs]
  simp only [hopfDifferentialCoefficient, pow_two, Complex.mul_re, Complex.mul_im]
  change _ = 2 * (((Q 1 1 - Q Complex.I Complex.I) / 4) * _ -
    (-Q 1 Complex.I / 2) * _)
  ring

theorem radialDiskEnergyFirstVariation_eq_re_hopf_integral
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : closedDisk → M) (ψ : ℝ → ℝ) :
    radialDiskEnergyFirstVariation g u ψ =
      2 * ∫ z in Metric.ball (0 : ℂ) 1,
        deriv ψ (Complex.arg z / (2 * Real.pi)) *
          (hopfDifferentialCoefficient g (diskExtension u) z *
            (Complex.exp ((Complex.arg z : ℂ) * Complex.I)) ^ 2).re := by
  unfold radialDiskEnergyFirstVariation
  rw [← restrict_ball_eq_restrict_closedBall_complex (1 : ℝ), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume (0 : ℂ))] with z hz
  have he : (radialDirection z : ℂ) = Complex.exp ((Complex.arg z : ℂ) * Complex.I) := by
    have h := radialDirection_reconstruct z
    rw [Complex.real_smul] at h
    have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
    exact mul_left_cancel₀ hn (h.trans (Complex.norm_mul_exp_arg_mul_I z).symm)
  have h := radial_energy_difference_eq_re_hopf g (diskExtension u) z
  rw [he] at h
  calc
    _ = deriv ψ (Complex.arg z / (2 * Real.pi)) *
        ((diskMapDirectionalEnergyDensity g (diskExtension u) (fun z => radialDirection z) z -
          diskMapDirectionalEnergyDensity g (diskExtension u)
            (fun z => Complex.I * (radialDirection z : ℂ)) z) / 2) := by ring
    _ = _ := by rw [h]; ring

end DifferentialGeometry.Geometry

end

noncomputable section

open Manifold Set Filter MeasureTheory
open DifferentialGeometry.Topology DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

-- BEGIN READER diskMapConformalAt_of_holomorphic_hopf_of_radial_variations
theorem diskMapConformalAt_of_holomorphic_hopf_of_radial_variations
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (q : closedDisk → M)
    (hhol : DifferentiableOn ℂ (hopfDifferentialCoefficient g (diskExtension q))
      (Metric.ball (0 : ℂ) 1))
    (henergy : IntegrableOn (diskMapEnergyDensity g (diskExtension q))
      (Metric.ball (0 : ℂ) 1))
    (hstationary : ∀ ψ : ℝ → ℝ, Differentiable ℝ ψ →
      (∃ C : ℝ≥0, LipschitzWith C ψ) → Function.Periodic ψ 1 →
      radialDiskEnergyFirstVariation g q ψ = 0) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, DiskMapConformalAt g (diskExtension q) z := by
  have hi := integrableOn_hopfDifferentialCoefficient_of_differentiableOn g
    Metric.isOpen_ball.measurableSet hhol henergy
  have hzero := eq_zero_on_unit_disk_of_holomorphic_radial_variations hhol hi (fun ψ hψ hLip hper => by
    have h := hstationary ψ hψ hLip hper
    rw [radialDiskEnergyFirstVariation_eq_re_hopf_integral] at h
    linarith)
  intro z hz
  exact (hopfDifferentialCoefficient_eq_zero_iff g (diskExtension q) z).mp (hzero hz)
-- END READER diskMapConformalAt_of_holomorphic_hopf_of_radial_variations

end DifferentialGeometry.Geometry

end

noncomputable section

open Manifold Set Filter MeasureTheory
open DifferentialGeometry.Topology
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]

local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "F" => EuclideanSpace ℝ (Fin n)
local notation "μ" => volume.restrict (Metric.ball (0 : V) 1)

theorem diskMapConformalAt_of_minimizing_sequence
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ Φ)
    {r : F → M} {N : Set F} (hN : IsOpen N)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ r N)
    (hΦN : range Φ ⊆ N) (hleft : Function.LeftInverse r Φ)
    {γ : freeLoop M} (u : ℕ → C(closedDisk, M))
    (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun p : C(closedDisk, M) => riemannianDiskEnergy g p) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (w : V → F)
    (hs : ∀ n i, DeGiorgi.MemW1pWitness 2
      (fun x => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) i)
      (Metric.ball 0 1))
    (hw : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => w x i) (Metric.ball 0 1))
    (hrep : ∀ n i j, (fun x => (hs n i).weakGrad x j) =ᵐ[μ]
      (fun x => fderiv ℝ (fun y => Φ (diskExtension (u n)
        (Complex.orthonormalBasisOneI.repr.symm y)) i) x (EuclideanSpace.single j 1)))
    (hL2 : Tendsto (fun n => eLpNorm (fun x =>
      Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) - w x)
      2 μ) atTop (𝓝 0))
    (hweak : ∀ i (z : Lp V 2 μ),
      Tendsto (fun n => inner ℝ (DeGiorgi.gradLpOfWitness (hs n i)) z) atTop
        (𝓝 (inner ℝ (DeGiorgi.gradLpOfWitness (hw i)) z)))
    (hae : ∀ᵐ x ∂μ,
      Tendsto (fun n => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)))
        atTop (𝓝 (w x)))
    (v : V → F) (hvc : ContinuousOn v (Metric.ball (0 : V) 1))
    (hvw : v =ᵐ[μ] w) (hvK : MapsTo v (Metric.ball (0 : V) 1) (range Φ))
    (q : C(closedDisk, M))
    (hq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      diskExtension q z = r (v (Complex.orthonormalBasisOneI.repr z)))
    {KΓ : ℝ≥0} (hΓ : LipschitzWith KΓ (fun t : ℝ => Φ (γ (t : loopCircle))))
    (τ : C(loopCircle, loopCircle)) (hτ : IsWeaklyMonotoneOnce τ)
    (hτ0 : τ 0 = 0) (hτ1 : τ ((1 / 3 : ℝ) : loopCircle) = ((1 / 3 : ℝ) : loopCircle))
    (hτ2 : τ ((2 / 3 : ℝ) : loopCircle) = ((2 / 3 : ℝ) : loopCircle))
    (htrace : diskTrace q = γ.comp τ)
    : ∀ z ∈ Metric.ball (0 : ℂ) 1, DiskMapConformalAt g (diskExtension q) z := by
  let hv (i : Fin n) := (hw i).congr
    (hvw.symm.mono fun x hx => congrArg (fun y : F => y i) hx)
  have hvs := (contMDiffOn_representative_of_minimizing_sequence
    g hΦ hN hr hΦN hleft u hu hmin hs w hw hrep hL2 hae hweak v hv hvc hvw hvK).2
  have hhopf := differentiableOn_hopfDifferentialCoefficient_representative_of_minimizing_sequence
    g hΦ hN hr hΦN hleft u hu hmin hs w hw hrep hL2 hae hweak v hvc hvw hvK
  have hsame : EqOn (hopfDifferentialCoefficient g (diskExtension q))
      (hopfDifferentialCoefficient g (fun z => r (v (Complex.orthonormalBasisOneI.repr z))))
      (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    have heq : diskExtension q =ᶠ[𝓝 z]
        (fun z => r (v (Complex.orthonormalBasisOneI.repr z))) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with y hy
      exact hq y hy
    unfold hopfDifferentialCoefficient diskMapPartial
    rw [heq.mfderiv_eq, heq.self_of_nhds]
    have hmap :
        ((tangentSpaceCast 𝓘(ℝ, E)
          (r (v (Complex.orthonormalBasisOneI.repr z)))
          (r (v (Complex.orthonormalBasisOneI.repr z))) :
          TangentSpace 𝓘(ℝ, E) (r (v (Complex.orthonormalBasisOneI.repr z))) →L[ℝ]
            TangentSpace 𝓘(ℝ, E) (r (v (Complex.orthonormalBasisOneI.repr z)))) ∘L
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E)
            (fun z => r (v (Complex.orthonormalBasisOneI.repr z))) z)) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E)
          (fun z => r (v (Complex.orthonormalBasisOneI.repr z))) z := by
      ext ξ
      rfl
    rw [hmap]
  have hhol := hhopf.congr hsame
  have henergy := (integrable_diskMapEnergyDensity_and_energy_eq_of_contDiffOn_representative
    g hN (hr.of_le (by simp)) (isCompact_range hΦ.continuous) hΦN
    q w hw v (hvs.of_le (by simp)) hvw hvK hq).1
  apply diskMapConformalAt_of_holomorphic_hopf_of_radial_variations g q hhol
    (henergy.mono_set Metric.ball_subset_closedBall)
  intro ψ hψ hLip hper
  obtain ⟨C, hC⟩ := hLip
  exact radialDiskEnergyFirstVariation_eq_zero_of_minimizing_sequence
    g hΦ hN hr hΦN hleft u hu hmin w hs hw hrep hweak hae
    v (hvs.of_le (by simp)) hvw hvK q hq hΓ τ hτ hτ0 hτ1 hτ2 htrace hψ hC hper

end DifferentialGeometry.Geometry

end

end

section

noncomputable section

open Manifold Set Filter MeasureTheory
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T3Space M] [PreconnectedSpace M]

-- BEGIN READER diskMapConformalAt_of_harmonic_energy_minimizer
theorem diskMapConformalAt_of_harmonic_energy_minimizer
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (γ : freeLoop M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (fun t : ℝ => γ (t : loopCircle)))
    (q : C(closedDisk, M)) (hq : DiskSmoothInterior (E := E) q)
    (hharm : ∀ z ∈ Metric.ball (0 : ℂ) 1, diskMapTension g (diskExtension q) z = 0)
    (hE : IntegrableOn (diskMapEnergyDensity g (diskExtension q))
      (Metric.closedBall (0 : ℂ) 1))
    (τ : C(loopCircle, loopCircle)) (hτ : IsWeaklyMonotoneOnce τ)
    (hτ0 : τ 0 = 0) (hτ1 : τ ((1 / 3 : ℝ) : loopCircle) = ((1 / 3 : ℝ) : loopCircle))
    (hτ2 : τ ((2 / 3 : ℝ) : loopCircle) = ((2 / 3 : ℝ) : loopCircle))
    (htrace : diskTrace q = γ.comp τ)
    (hmin : riemannianDiskEnergy g q = sInf
      ((fun u : C(closedDisk, M) => riemannianDiskEnergy g u) ''
        weaklyMonotoneDiskCompetitors g γ)) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, DiskMapConformalAt g (diskExtension q) z := by
  have hhol := differentiableOn_hopfDifferentialCoefficient g Metric.isOpen_ball hq hharm
  obtain ⟨qn, τn, a, hqn, _, _, ha, halim, hcore, _, henergy, _⟩ :=
    exists_weakly_monotone_disks_tendsto_energy_of_contMDiffOn
      g γ hγ q (hq.of_le (by simp)) hE τ hτ hτ0 hτ1 hτ2 htrace
  apply diskMapConformalAt_of_holomorphic_hopf_of_radial_variations g q hhol
    (hE.mono_set Metric.ball_subset_closedBall)
  intro ψ hψ hLip hper
  obtain ⟨C, hC⟩ := hLip
  exact radialDiskEnergyFirstVariation_eq_zero_of_exhausting_recovery
    g q qn hqn (fun n => (ha n).2.le) halim hcore hE henergy hmin hψ hC hper
-- END READER diskMapConformalAt_of_harmonic_energy_minimizer

end DifferentialGeometry.Geometry

end

end

set_option linter.hashCommand false
#check @DifferentialGeometry.Geometry.integrableOn_hopfDifferentialCoefficient_of_differentiableOn
#print axioms DifferentialGeometry.Geometry.integrableOn_hopfDifferentialCoefficient_of_differentiableOn
#check @DifferentialGeometry.Geometry.diskMapConformalAt_of_holomorphic_hopf_of_radial_variations
#print axioms DifferentialGeometry.Geometry.diskMapConformalAt_of_holomorphic_hopf_of_radial_variations
#check @DifferentialGeometry.Geometry.diskMapConformalAt_of_harmonic_energy_minimizer
#print axioms DifferentialGeometry.Geometry.diskMapConformalAt_of_harmonic_energy_minimizer

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
