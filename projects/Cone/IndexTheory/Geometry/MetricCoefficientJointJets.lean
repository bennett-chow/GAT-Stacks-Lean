import IndexTheory.Analysis.LinearTwoJetConvergence
import IndexTheory.Analysis.BilinearComponents
import IndexTheory.Geometry.MetricChartCoefficients

/-! # Uniform convergence of the two presentations of the actual metric jet -/
noncomputable section
open Bundle Manifold Module Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Tensor.Coordinates
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private local instance : NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := ℝ)

private local instance : NormedSpace ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := ℝ)

private local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E →L[ℝ] ℝ)

private local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E →L[ℝ] ℝ)

private local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E →L[ℝ] E →L[ℝ] ℝ)

private local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E →L[ℝ] E →L[ℝ] ℝ)

private local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)

private local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)

private local instance : NormedAddCommGroup (E →L[ℝ] (Fin (finrank ℝ E) → Fin (finrank ℝ E) → ℝ)) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := (Fin (finrank ℝ E) → Fin (finrank ℝ E) → ℝ))

private local instance : NormedSpace ℝ (E →L[ℝ] (Fin (finrank ℝ E) → Fin (finrank ℝ E) → ℝ)) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := (Fin (finrank ℝ E) → Fin (finrank ℝ E) → ℝ))

private local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] (Fin (finrank ℝ E) → Fin (finrank ℝ E) → ℝ)) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E →L[ℝ] (Fin (finrank ℝ E) → Fin (finrank ℝ E) → ℝ))

private local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] (Fin (finrank ℝ E) → Fin (finrank ℝ E) → ℝ)) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E →L[ℝ] (Fin (finrank ℝ E) → Fin (finrank ℝ E) → ℝ))

private local instance : NormedAddCommGroup (((Fin (finrank ℝ E) → Fin (finrank ℝ E) → ℝ) × (E →L[ℝ] (Fin (finrank ℝ E) → Fin (finrank ℝ E) → ℝ)) × (E →L[ℝ] E →L[ℝ] (Fin (finrank ℝ E) → Fin (finrank ℝ E) → ℝ)))) := Prod.normedAddCommGroup

private local instance : NormedSpace ℝ (((Fin (finrank ℝ E) → Fin (finrank ℝ E) → ℝ) × (E →L[ℝ] (Fin (finrank ℝ E) → Fin (finrank ℝ E) → ℝ)) × (E →L[ℝ] E →L[ℝ] (Fin (finrank ℝ E) → Fin (finrank ℝ E) → ℝ)))) := Prod.normedSpace

/-- C² convergence of the actual bilinear metric coefficients implies joint
convergence of their first jet and their finite matrix two-jet. All matrix
derivatives are derived from the same coefficients. -/
theorem tendstoUniformlyOn_metricCoefficient_jointJets
    {ι : Type*} {l : Filter ι} (U : TopologicalSpace.Opens E)
    (g : ι → SmoothRiemannianMetric 𝓘(ℝ,E) U) (B₀ : E →L[ℝ] E →L[ℝ] ℝ)
    {s : Set E} (hs : s ⊆ U)
    (hlim : TendstoUniformlyOn
      (fun n x => (metricCoefficientsOnOpen U (g n) x,
        fderiv ℝ (metricCoefficientsOnOpen U (g n)) x,
        fderiv ℝ (fderiv ℝ (metricCoefficientsOnOpen U (g n))) x))
      (fun _ => (B₀,0,0)) l s) :
    let B := fun n => metricCoefficientsOnOpen U (g n)
    let G : ι → E → Fin (finrank ℝ E) → Fin (finrank ℝ E) → ℝ := fun n x => bilinearComponentMap (chartModelBasis E) (B n x)
    TendstoUniformlyOn (fun n x => (B n x,fderiv ℝ (B n) x,
      (G n x,fderiv ℝ (G n) x,fderiv ℝ (fderiv ℝ (G n)) x)))
      (fun _ => (B₀,0,(bilinearComponentMap (chartModelBasis E) B₀,0,0))) l s := by
  intro B G
  let L : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (Fin (finrank ℝ E) → Fin (finrank ℝ E) → ℝ) :=
    bilinearComponentMap (chartModelBasis E)
  have hG := tendstoUniformlyOn_twoJet_clm_comp L B B₀
    (fun n x hx => (contDiffAt_metricCoefficientsOnOpen U (g n) ⟨x,hs hx⟩).of_le (by simp)) hlim
  change TendstoUniformlyOn
    (fun n x => (G n x,fderiv ℝ (G n) x,fderiv ℝ (fderiv ℝ (G n)) x))
    (fun _ => (L B₀,0,0)) l s at hG
  rw [Metric.tendstoUniformlyOn_iff] at hlim hG ⊢
  intro ε hε
  filter_upwards [hlim ε hε,hG ε hε] with n hn hGn
  intro x hx
  have hBx := hn x hx
  change max (dist B₀ (B n x))
    (max (dist 0 (fderiv ℝ (B n) x)) (dist 0 (fderiv ℝ (fderiv ℝ (B n)) x))) < ε at hBx
  change max (dist B₀ (B n x))
    (max (dist 0 (fderiv ℝ (B n) x))
      (dist (L B₀,0,0) (G n x,fderiv ℝ (G n) x,fderiv ℝ (fderiv ℝ (G n)) x))) < ε
  exact max_lt (max_lt_iff.mp hBx).1
    (max_lt (max_lt_iff.mp (max_lt_iff.mp hBx).2).1 (hGn x hx))

end IndexTheory
