/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.ChartTests
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.VectorProduct

/-! # Lifting a tuple of smooth Euclidean representatives in a local frame -/

noncomputable section
open Bundle Set Manifold MeasureTheory Filter
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Laplacian.MetricExtension

namespace BryantBlueprint

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] [SigmaCompactSpace M]
local notation "ι" => Fin (Module.finrank ℝ (Euc 4))
local notation "V₄" => EuclideanSpace ℝ ι
local notation "Vec" => Cₛ^∞⟮I₄; Euc 4, (TangentSpace I₄ : M → Type _)⟯
local notation "iso" => toEuclidean (E := Euc 4)
local notation "μ" => riemannianVolumeMeasure I₄ M
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Smooth representatives of all scalar components on a chart neighborhood
give one smooth section agreeing with the original field almost everywhere
on a manifold neighborhood of its center. -/
theorem local_smooth_field_of_components (g : SmoothRiemannianMetric I₄ M) (p : M)
    (V : (x : M) → TangentSpace I₄ x) (Y : ι → Vec) {Ω : Set V₄} (hΩ : IsOpen Ω)
    (hp : iso ((extChartAt I₄ p) p) ∈ Ω) (hs : Ω ⊆ componentChartTarget p)
    (hY : ∀ z ∈ Ω, ∃ B : Module.Basis ι ℝ (TangentSpace I₄ (componentChartInverse p z)),
      (∀ i, B i = Y i (componentChartInverse p z)) ∧
      ∀ i j, g.inner (componentChartInverse p z) (B i) (B j) = if i = j then 1 else 0)
    (w : ι → V₄ → ℝ) (hw : ∀ i, ContDiffOn ℝ ∞ (w i) Ω ∧
      (fun z => let x := componentChartInverse p z
        g.inner x (V x) (Y i x)) =ᵐ[volume.restrict Ω] w i) :
    ∃ (O : Set M) (S : Vec), IsOpen O ∧ p ∈ O ∧ ∀ᵐ x ∂(μ g).restrict O, S x = V x := by
  classical
  let coord := fun x => iso ((extChartAt I₄ p) x)
  let c := coord p
  obtain ⟨r, hr, hrΩ⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds hp)
  let Bz := Metric.closedBall c r
  have hBz : IsCompact Bz := isCompact_closedBall _ _
  obtain ⟨ξ, hξ, hξc, hξone, hξs, -⟩ := exists_bump_compact hBz hΩ hrΩ
  let ψ := fun i z => ξ z * w i z
  have hψ (i) : ContDiff ℝ ∞ (ψ i) := contDiff_cutoff_smul hΩ hξ hξs (hw i).1
  have hψc (i) : HasCompactSupport (ψ i) := hξc.mul_right
  have hψs (i) : tsupport (ψ i) ⊆ componentChartTarget p :=
    tsupport_mul_subset_left.trans (hξs.trans hs)
  let s := fun i => componentChartTest p (hψ i) (hψc i) (hψs i)
  let S : Vec := ∑ i, smoothSmul (s i) (s i).contMDiff (Y i)
  let K := componentChartInverse p '' Bz
  have hK : IsCompact K := hBz.image_of_continuousOn
    ((contMDiffOn_chart_symm (I := I₄) p).continuousOn.mono (hrΩ.trans hs))
  have hKs : K ⊆ (chartAt (Euc 4) p).source := by
    rintro x ⟨z, hz, rfl⟩
    simpa only [componentChartInverse, extChartAt_source_eq_chartAt_source] using
      (extChartAt I₄ p).map_target (toEuclidean_symm_mem_target (I := I₄) (hs (hrΩ hz)))
  have hcoordK (x) (hx : x ∈ K) : coord x ∈ Ω := by
    obtain ⟨z, hz, rfl⟩ := hx
    have he : coord (componentChartInverse p z) = z := componentChart_coord_inverse p (hs (hrΩ hz))
    rw [he]
    exact hrΩ hz
  have hi : ∀ᵐ z ∂volume.restrict Ω, ∀ i,
      g.inner (componentChartInverse p z) (V _) (Y i _) = w i z := ae_all_iff.mpr fun i => (hw i).2
  have hman := ae_componentChart_on_compact g p hΩ.measurableSet hK hKs hcoordK hi
  let O := (extChartAt I₄ p).source ∩ coord ⁻¹' Metric.ball c r
  have hop : IsOpen O := ((iso).continuous.comp_continuousOn (continuousOn_extChartAt p))
    |>.isOpen_inter_preimage (isOpen_extChartAt_source (I := I₄) p) Metric.isOpen_ball
  have hrec (x : M) (hx : x ∈ O) : componentChartInverse p (coord x) = x := by
    simp only [componentChartInverse, coord, ContinuousLinearEquiv.symm_apply_apply]
    exact (extChartAt I₄ p).left_inv hx.1
  have hOK : O ⊆ K := fun x hx => ⟨coord x, Metric.ball_subset_closedBall hx.2, hrec x hx⟩
  refine ⟨O, S, hop, ⟨mem_extChartAt_source p, Metric.mem_ball_self hr⟩, ?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hOK hman, ae_restrict_mem hop.measurableSet]
    with x hx hxO
  let z := coord x
  have hz : z ∈ Bz := Metric.ball_subset_closedBall hxO.2
  have hxz := hrec x hxO
  obtain ⟨B, hB, ho⟩ := hY z (hrΩ hz)
  have hsum := tangent_eq_sum_orthonormal g _ B ho (V (componentChartInverse p z))
  simp_rw [hB] at hsum
  rw [hxz] at hsum
  rw [show S = ∑ i, smoothSmul (s i) (s i).contMDiff (Y i) from rfl,
    ContMDiffSection.finset_sum_apply, hsum]
  apply Finset.sum_congr rfl
  intro i _
  change s i x • Y i x = _ • Y i x
  apply congrArg (fun a : ℝ => a • Y i x)
  have htest := componentChartTest_apply p (hψ i) (hψc i) (hψs i) (hs (hrΩ hz))
  rw [hxz] at htest
  have hvalue := hx i
  change g.inner (componentChartInverse p z) (V _) (Y i _) = w i z at hvalue
  rw [hxz] at hvalue
  have hone : ξ z = 1 := hξone.self_of_nhdsSet hz
  exact htest.trans (by change ξ z * w i z = _; rw [hone, one_mul, hvalue])

end BryantBlueprint
