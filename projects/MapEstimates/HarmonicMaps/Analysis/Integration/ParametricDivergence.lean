/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Integration.ParametricPullbackVolumeDensity
import HarmonicMaps.Analysis.Integration.EuclideanDivergenceTrace
import DifferentialGeometry.Geometry.Operator.DivergenceMetricChange
import DifferentialGeometry.Geometry.Operator.DivergenceNaturality
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Basic
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary


/-! # Divergence of an actual Jacobian-weighted parametric vector field

Metric-change divergence and naturality identify the ambient divergence using
only the local parametrization; the map whose weak derivative will be tested
never appears in these smooth auxiliary constructions.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Integral.DivergenceTheorem
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance (U : Opens E) : LocallyCompactSpace U := U.isOpen.locallyCompactSpace

private def constantEuclideanSection (w : E) :
    Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : E → Type _)⟯ :=
  ⟨fun _ => w, by
    intro z
    rw [contMDiffAt_totalSpace]
    refine ⟨contMDiffAt_id, ?_⟩
    simpa only [trivializationAt_model_space_apply] using
      (contMDiffAt_const (c := w) (x := z) (I := 𝓘(ℝ, E)) (n := ∞))⟩

private theorem divergenceG_scalar_constant
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (w x : E) :
    divergenceG (euclideanMetric (E := E))
      (smoothSmul φ (contMDiff_iff_contDiff.mpr hφ) (constantEuclideanSection w)) x =
      fderiv ℝ φ x w := by
  rw [divergenceG_euclidean_eq_trace_fderiv]
  change LinearMap.trace ℝ E (fderiv ℝ (fun z => φ z • w) x).toLinearMap = _
  rw [fderiv_smul_const (hφ.differentiable (by simp) x)]
  exact LinearMap.trace_smulRight _ _

/-- The divergence of an actual Jacobian-weighted pushforward is the coordinate
scalar directional derivative divided by that same actual Jacobian. -/
theorem divergenceG_parametric_density_weight
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M)
    (Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) (b : OrthonormalBasis ι ℝ E)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (w : E)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hX : ∀ z ∈ Ψ.source,
      X (Ψ z) = (φ z / orthonormalParamDensity g Ψ b z) •
        mfderiv 𝓘(ℝ, E) I Ψ z w)
    {z : E} (hz : z ∈ Ψ.source) :
    divergenceG g X (Ψ z) = fderiv ℝ φ z w / orthonormalParamDensity g Ψ b z := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let U : Opens E := ⟨Ψ.source, Ψ.open_source⟩
  let V : Opens M := ⟨Ψ '' (U : Set E), image_opens_isOpen Ψ Subset.rfl⟩
  let D := PartialDiffeomorph.toOpensDiffeo Ψ (show (U : Set E) ⊆ Ψ.source from Subset.rfl)
  let q := (euclideanMetric (E := E)).restrictOpen U
  let h := Diffeomorph.pullbackMetricCross (g.restrictOpen V) D
  let ρ := riemannianVolumeDensity q h
  have hρ := riemannianVolumeDensity_contMDiff q h
  have hn (y : U) : ρ y ≠ 0 := (riemannianVolumeDensity_pos q h y).ne'
  have hρJ (y : U) : ρ y = orthonormalParamDensity g Ψ b y :=
    riemannianVolumeDensity_parametric_pullback g Ψ b U Subset.rfl y
  let Y := smoothSmul φ (contMDiff_iff_contDiff.mpr hφ) (constantEuclideanSection w)
  let YU := restrictOpenTangentSection U Y
  let Z := smoothSmul (fun y : U => 1 / ρ y) (contMDiff_const.div₀ hρ hn) YU
  have hcancel : (fun y : U => ρ y • Z y) = YU := by
    funext y
    change ρ y • ((1 / ρ y) • YU y) = YU y
    rw [smul_smul, mul_one_div_cancel (hn y), one_smul]
  have hpush : pushFwdSectionCross D Z = restrictOpenTangentSection V X := by
    ext y
    obtain ⟨u, rfl⟩ := D.surjective y
    change (pushFwdSectionCross D Z) (D u) = _
    rw [pushFwdSectionCross_apply_at_image D Z u]
    simp only [Z, smoothSmul_apply, YU, restrictOpenTangentSection_apply, Y]
    change mfderiv 𝓘(ℝ, E) I D u
      ((1 / ρ u) • (φ u • (show TangentSpace 𝓘(ℝ, E) u from w))) = X (Ψ u)
    rw [hX u u.property, map_smul, map_smul,
      PartialDiffeomorph.mfderiv_toOpensDiffeo]
    let v : E := mfderiv 𝓘(ℝ, E) I Ψ (u : E) w
    change (1 / ρ u) • (φ u • v) =
      (φ u / orthonormalParamDensity g Ψ b u) • v
    rw [smul_smul, hρJ]
    congr 1
    ring
  let zu : U := ⟨z, hz⟩
  have hd := divergence_riemannianVolumeDensity_smul q h Z zu
  change divergence (leviCivitaConnectionOfMetric q) (fun y : U => ρ y • Z y) zu =
    ρ zu * divergence (leviCivitaConnectionOfMetric h) Z zu at hd
  rw [hcancel] at hd
  have hleft : divergence (leviCivitaConnectionOfMetric q) YU zu =
      fderiv ℝ φ z w := by
    calc
      _ = divergence (metricCov (euclideanMetric (E := E))) Y z :=
        divergence_metricCov_restrictOpen (euclideanMetric (E := E)) U Y zu
      _ = divergenceG (euclideanMetric (E := E)) Y z :=
        (divergence_g_eq_leviCivita_divergence_of_isInteriorPoint
          (euclideanMetric (E := E)) Y (x := z) BoundarylessManifold.isInteriorPoint).symm
      _ = _ := divergenceG_scalar_constant hφ w z
  have hright : divergence (leviCivitaConnectionOfMetric h) Z zu =
      divergence (leviCivitaConnectionOfMetric g) X (Ψ z) := by
    rw [← metricCov, divergence_metricCov_pullbackCross, hpush,
      divergence_metricCov_restrictOpen]
    rfl
  rw [hleft, hright, hρJ] at hd
  have hint : I.IsInteriorPoint (Ψ z) :=
    ((Ψ.isLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ hz).isInteriorPoint_iff (by simp)).mp
      BoundarylessManifold.isInteriorPoint
  rw [divergence_g_eq_leviCivita_divergence_of_isInteriorPoint g X hint]
  have hJne : orthonormalParamDensity g Ψ b z ≠ 0 :=
    (orthonormalParamDensity_pos g (Ψ.ofLE (by norm_num)) b hz).ne'
  apply (eq_div_iff hJne).mpr
  rw [mul_comm]
  exact hd.symm

end DifferentialGeometry.Integral.DivergenceTheorem
end
