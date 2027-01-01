import IndexTheory.Geometry.AngularRadialTwoJet4
import IndexTheory.Analysis.UniformComposition

/-! # Uniform radial angular convergence from coefficient two-jets -/
noncomputable section
open Bundle Manifold Module Set Filter
open scoped Manifold ContDiff Topology BigOperators
open DifferentialGeometry DifferentialGeometry.Analysis
namespace IndexTheory.AngularForm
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

private local instance : NormedAddCommGroup (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E)

private local instance : NormedSpace ℝ (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E)

private local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E →L[ℝ] E →L[ℝ] ℝ)

private local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E →L[ℝ] E →L[ℝ] ℝ)

local notation "Jet" => (E →L[ℝ] E →L[ℝ] ℝ) ×
  (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) × MatJet E (finrank ℝ E)
local notation "Parameters" => Jet × (E × (Fin 3 → E))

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

private local instance : NormedAddCommGroup (MatJet E (finrank ℝ E)) := Prod.normedAddCommGroup

private local instance : NormedSpace ℝ (MatJet E (finrank ℝ E)) := Prod.normedSpace

private local instance : NormedAddCommGroup ((E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) × MatJet E (finrank ℝ E)) := Prod.normedAddCommGroup

private local instance : NormedSpace ℝ ((E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) × MatJet E (finrank ℝ E)) := Prod.normedSpace

private local instance : NormedAddCommGroup (Jet) := Prod.normedAddCommGroup

private local instance : NormedSpace ℝ (Jet) := Prod.normedSpace

private local instance : NormedAddCommGroup (Parameters) := Prod.normedAddCommGroup

private local instance : NormedSpace ℝ (Parameters) := Prod.normedSpace

private theorem continuousAt_radialJetExpression (b : Basis (Fin 4) ℝ E) (z : Parameters)
    (hpos : 0 < z.1.1 z.2.1 z.2.1)
    (hdet : (Matrix.of (fun i j => z.1.1 (b i) (b j))).det ≠ 0)
    (hJdet : (Matrix.of z.1.2.2.1).det ≠ 0) :
    ContinuousAt (fun y : Parameters => radialBoundaryTwoJetExpression b
      y.1.1 y.1.2.1 y.1.2.2 y.2.1 y.2.2) z := by
  let D : Set Parameters := {y | 0 < y.1.1 y.2.1 y.2.1 ∧
    (Matrix.of (fun i j => y.1.1 (b i) (b j))).det ≠ 0 ∧
    (Matrix.of y.1.2.2.1).det ≠ 0}
  have hn : Continuous (fun y : Parameters => y.1.1 y.2.1 y.2.1) := by fun_prop
  have hd : Continuous (fun y : Parameters => (Matrix.of (fun i j => y.1.1 (b i) (b j))).det) := by
    apply Continuous.matrix_det
    apply continuous_pi; intro i
    apply continuous_pi; intro j
    fun_prop
  have hj : Continuous (fun y : Parameters => (Matrix.of y.1.2.2.1).det) := by
    apply Continuous.matrix_det
    fun_prop
  have hD : D ∈ 𝓝 z :=
    ((isOpen_lt continuous_const hn).inter
      ((isOpen_ne_fun hd continuous_const).inter (isOpen_ne_fun hj continuous_const))).mem_nhds
        ⟨hpos,hdet,hJdet⟩
  have hc : ContinuousOn (fun y : Parameters => radialBoundaryTwoJetExpression b
      y.1.1 y.1.2.1 y.1.2.2 y.2.1 y.2.2) D := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_radialBoundaryTwoJetExpression b
      (fun y : D => y.val.1.1) (fun y : D => y.val.1.2.1)
      (fun y : D => y.val.1.2.2) (fun y : D => y.val.2.1) (fun y : D => y.val.2.2)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (fun y => y.property.1) (fun y => y.property.2.1) (fun y => y.property.2.2)
  exact hc.continuousAt hD

/-- Uniform convergence of the metric first jet and matrix two-jet yields
uniform convergence of the actual finite radial angular coefficient on any
compact collection of base points and tangent triples. Positivity is needed
only at the limiting radial vectors. -/
theorem tendstoUniformlyOn_radialBoundaryTwoJetExpression
    {ι S : Type*} {l : Filter ι} {s : Set S}
    (b : Basis (Fin 4) ℝ E)
    (B : ι → S → E →L[ℝ] E →L[ℝ] ℝ)
    (dB : ι → S → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (J : ι → S → MatJet E (finrank ℝ E))
    (B₀ : E →L[ℝ] E →L[ℝ] ℝ) (dB₀ : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (J₀ : MatJet E (finrank ℝ E)) (x : S → E) (P : S → Fin 3 → E)
    {K : Set (E × (Fin 3 → E))} (hK : IsCompact K)
    (hKP : MapsTo (fun y => (x y,P y)) s K)
    (hpos : ∀ v ∈ K, 0 < B₀ v.1 v.1)
    (hdet : (Matrix.of (fun i j => B₀ (b i) (b j))).det ≠ 0)
    (hJdet : (Matrix.of J₀.1).det ≠ 0)
    (hlim : TendstoUniformlyOn (fun n y => (B n y,dB n y,J n y))
      (fun _ => (B₀,dB₀,J₀)) l s) :
    TendstoUniformlyOn
      (fun n y => radialBoundaryTwoJetExpression b (B n y) (dB n y) (J n y) (x y) (P y))
      (fun y => radialBoundaryTwoJetExpression b B₀ dB₀ J₀ (x y) (P y)) l s := by
  let C : Set Parameters := {(B₀,dB₀,J₀)} ×ˢ K
  have hC : IsCompact C := isCompact_singleton.prod hK
  have hcont : ∀ z ∈ C, ContinuousAt (fun y : Parameters => radialBoundaryTwoJetExpression b
      y.1.1 y.1.2.1 y.1.2.2 y.2.1 y.2.2) z := by
    intro z hz
    have hz1 : z.1 = (B₀,dB₀,J₀) := hz.1
    apply continuousAt_radialJetExpression b z
    · simpa only [hz1] using hpos z.2 hz.2
    · simpa only [hz1] using hdet
    · simpa only [hz1] using hJdet
  have hsame : TendstoUniformlyOn (fun _ : ι => fun y : S => (x y,P y))
      (fun y => (x y,P y)) l s := by
    intro u hu
    exact Filter.Eventually.of_forall fun _ y _ => refl_mem_uniformity hu
  have hfull : TendstoUniformlyOn
      (fun n y => ((B n y,dB n y,J n y),(x y,P y)))
      (fun y => ((B₀,dB₀,J₀),(x y,P y))) l s :=
    fun u hu => ((hlim.prodMk hsame) u hu).diag_of_prod
  apply IsCompact.comp_tendstoUniformlyOn_of_continuousAt
    (t := C) hC hcont hfull
  intro y hy
  exact ⟨rfl,hKP hy⟩

end IndexTheory.AngularForm
