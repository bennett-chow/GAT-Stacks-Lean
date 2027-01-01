/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.AnnularSmoothPoisson
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.AnnularTensorZeroRegions
import DifferentialGeometry.Analysis.Integration.Lp.Compact
import DifferentialGeometry.Geometry.Operator.LaplacianRegularity

/-! Annular Poisson solutions with an actual smooth prescribed datum. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.L2 Integral.Measure
open Geometry.Operator Geometry.Riemannian Geometry.Riemannian.VolumeComparison
open Analysis.Sobolev.IntrinsicLp
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [BoundarylessManifold I M] [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M] [BoundarylessManifold I M]
  [T2Space (TangentBundle I M)] in
private theorem laplacian_add_at_smooth
    (g : SmoothRiemannianMetric I M) {f h : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) ∞ f x) (hh : ContMDiffAt I 𝓘(ℝ) ∞ h x) :
    laplacian (Geometry.Connection.LeviCivita g) g (fun y => f y + h y) x =
      laplacian (Geometry.Connection.LeviCivita g) g f x +
        laplacian (Geometry.Connection.LeviCivita g) g h x := by
  have hnear {q : M → ℝ} (hq : ContMDiffAt I 𝓘(ℝ) ∞ q x) :
      ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ) q y := by
    have h1 : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ) 1 q y :=
      (contMDiffAt_iff_contMDiffAt_nhds (by decide)).mp (hq.of_le (by simp))
    exact h1.mono fun _ hy => hy.mdifferentiableAt (by simp)
  exact laplacian_add_at _ g (hnear hf) (hnear hh)
    ((gradientFun_contMDiffAt g hf).mdifferentiableAt (by simp))
    ((gradientFun_contMDiffAt g hh).mdifferentiableAt (by simp))

/-- A genuine smooth datum is combined with the constructed annular solution.
The forcing is internally zero-extended from the finite-volume annulus, so the
constant Poisson term does not require finite total volume. -/
theorem exists_annular_smooth_poisson_datum
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 6)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    {d : M → ℝ} (hd : ContMDiff I 𝓘(ℝ) ∞ d) (δ : ℝ) :
    ∃ (u : annularTensorH1Space g o) (k : M → ℝ),
      ContMDiffOn I 𝓘(ℝ) ∞ k {x | (riemannianEDistOf g o x).toReal ∈ Ioo 1 2} ∧
      (fun x => k x - d x) =ᵐ[riemannianVolumeMeasure I M g] tensorH1ScalarLpNoncompact g u ∧
      ∀ x, (riemannianEDistOf g o x).toReal ∈ Ioo 1 2 →
        laplacian (Geometry.Connection.LeviCivita g) g k x = δ := by
  classical
  let D := {x | (riemannianEDistOf g o x).toReal ∈ Ioo 1 2}
  have hdist : Continuous (fun x => (riemannianEDistOf g o x).toReal) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (ENNReal.continuousAt_toReal (riemannianEDistOf_ne_top g o x)).comp
      (continuous_riemannianEDist g o).continuousAt
  have hD : IsOpen D := isOpen_Ioo.preimage hdist
  let K := riemannianClosedBallOf g o 2
  have hK : IsCompact K := hg.closedEBall_isCompact o 2
  have hDK : D ⊆ K := by
    intro x hx
    exact (ENNReal.le_ofReal_iff_toReal_le (riemannianEDistOf_ne_top g o x)
      (by norm_num)).mpr hx.2.le
  let L := laplacian (Geometry.Connection.LeviCivita g) g d
  have hL : ContMDiff I 𝓘(ℝ) ∞ L := contMDiff_laplacian_leviCivita g hd
  let F := D.indicator (fun x => L x - δ)
  let : IsLocallyFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hF : MemLp F 2 (riemannianVolumeMeasure I M g) := by
    apply (memLp_indicator_iff_restrict hD.measurableSet).mpr
    have hm : MemLp (fun x => L x - δ) 2
        ((riemannianVolumeMeasure I M g).restrict K) :=
      (hL.continuous.sub continuous_const).continuousOn.memLp_restrict_compact hK 2
    exact hm.mono_measure (Measure.restrict_mono hDK le_rfl)
  have hFs : ContMDiffOn I 𝓘(ℝ) ∞ F D :=
    (hL.sub contMDiff_const).contMDiffOn.congr (fun x hx => indicator_of_mem hx _)
  obtain ⟨u, v, hv, hvae, hvlap⟩ := exists_annular_smooth_poisson g hg hn o hRic hF hFs
  refine ⟨u, fun x => v x + d x, hv.add hd.contMDiffOn, ?_, ?_⟩
  · simpa only [add_sub_cancel_right] using hvae
  · intro x hx
    rw [laplacian_add_at_smooth g (hv.contMDiffAt (hD.mem_nhds hx)) hd.contMDiffAt,
      hvlap x hx]
    change -(D.indicator (fun x => L x - δ) x) + L x = δ
    rw [indicator_of_mem (show x ∈ D from hx)]
    ring
end DifferentialGeometry
