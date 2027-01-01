import IndexTheory.Geometry.AngularRadialMetricConvergence4
import IndexTheory.Integration.TopFormUniformConvergence
import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.OpenSubtype
import DifferentialGeometry.Geometry.Metric.Euclidean

/-! # Actual radial angular integral convergence on the unit sphere -/
noncomputable section
open Manifold Module Set Filter Metric DifferentialGeometry
open DifferentialGeometry.MetricUnitTangent
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace IndexTheory.AngularForm
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : E4) 1
private instance : Fact (finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

private local instance : NormedAddCommGroup (E4 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E4) (F := ℝ)

private local instance : NormedSpace ℝ (E4 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E4) (F := ℝ)

private local instance : NormedAddCommGroup (E4 →L[ℝ] E4 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E4) (F := E4 →L[ℝ] ℝ)

private local instance : NormedSpace ℝ (E4 →L[ℝ] E4 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E4) (F := E4 →L[ℝ] ℝ)

private local instance : NormedAddCommGroup (E4 →L[ℝ] E4 →L[ℝ] E4 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E4) (F := E4 →L[ℝ] E4 →L[ℝ] ℝ)

private local instance : NormedSpace ℝ (E4 →L[ℝ] E4 →L[ℝ] E4 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E4) (F := E4 →L[ℝ] E4 →L[ℝ] ℝ)

private local instance : NormedAddCommGroup (E4 →L[ℝ] E4 →L[ℝ] E4 →L[ℝ] E4 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E4) (F := E4 →L[ℝ] E4 →L[ℝ] E4 →L[ℝ] ℝ)

private local instance : NormedSpace ℝ (E4 →L[ℝ] E4 →L[ℝ] E4 →L[ℝ] E4 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E4) (F := E4 →L[ℝ] E4 →L[ℝ] E4 →L[ℝ] ℝ)



/-- Actual C² metric convergence gives convergence of the actual normalized
radial angular integrals. The sphere map is pinned to its literal inclusion;
no angular-form or boundary-integral convergence is assumed. -/
theorem tendsto_integral_normalizedRadial_sphere_of_metricCoefficient_twoJet
    {ι : Type*} {l : Filter ι} (U : TopologicalSpace.Opens E4)
    (g : ι → SmoothRiemannianMetric (𝓡 4) U)
    (o : ManifoldOrientation (𝓡 4) U 4)
    (q : C^∞⟮𝓡 3,S3;𝓡 4,U⟯) (hq : ∀ p : S3, (q p : E4) = (p : E4))
    (σ : SmoothRiemannianMetric (𝓡 3) S3)
    (hlim : TendstoUniformlyOn
      (fun n x => (metricCoefficientsOnOpen U (g n) x,
        fderiv ℝ (metricCoefficientsOnOpen U (g n)) x,
        fderiv ℝ (fderiv ℝ (metricCoefficientsOnOpen U (g n))) x))
      (fun _ => ((innerSL ℝ : E4 →L[ℝ] E4 →L[ℝ] ℝ),0,0)) l (sphere (0 : E4) 1)) :
    let hne : ∀ p : S3, (q p : E4) ≠ 0 := by
      intro p
      rw [hq]
      exact ne_zero_of_mem_unit_sphere p
    let u := fun n => normalizeAlong (g n) q (fun y => (q y : E4))
      (contMDiff_radialFieldAlong_onOpen U q) hne
    let g₀ := (euclideanMetric (E := E4)).restrictOpen U
    let u₀ := normalizeAlong g₀ q (fun y => (q y : E4))
      (contMDiff_radialFieldAlong_onOpen U q) hne
    Tendsto (fun n => integralTopForm σ (sphereOrientation 3 (by decide))
      (DifferentialForm.pullback (u n) (u n).contMDiff (four (g n) o))) l
      (𝓝 (integralTopForm σ (sphereOrientation 3 (by decide))
        (DifferentialForm.pullback u₀ u₀.contMDiff (four g₀ o)))) := by
  intro hne u g₀ u₀
  apply tendsto_integralTopForm_sphere_of_uniform_ambient_eval σ
  have hconstant : ∀ x : U, g₀.inner x = (innerSL ℝ : E4 →L[ℝ] E4 →L[ℝ] ℝ) := by intro x; rfl
  have hlim' := hlim.mono (show range (fun p => (q p : E4)) ⊆ sphere (0 : E4) 1 by
    rintro x ⟨p,rfl⟩
    change (q p : E4) ∈ sphere (0 : E4) 1
    rw [hq]
    exact p.property)
  have h := uniform_normalizedRadial_pullback_of_metricCoefficient_twoJet_tendsto
    U g g₀ ((innerSL ℝ : E4 →L[ℝ] E4 →L[ℝ] ℝ)) hconstant o q hne (by exact hlim')
  intro ε hε
  filter_upwards [h ε hε] with n hn
  intro p X hX
  apply hn p X
  have hfun : (fun p : S3 => (q p : E4)) = (Subtype.val : S3 → E4) := funext hq
  have hd := mfderiv_comp p (hasMFDerivAt_subtype_val U (q p)).mdifferentiableAt
    (q.contMDiff.mdifferentiable (by simp) p)
  erw [mfderiv_subtype_val,ContinuousLinearMap.id_comp] at hd
  change mfderiv (𝓡 3) (𝓡 4) (fun p : S3 => (q p : E4)) p =
    mfderiv (𝓡 3) (𝓡 4) q p at hd
  rw [hfun] at hd
  intro i
  rw [← hd]
  exact hX i

end IndexTheory.AngularForm
