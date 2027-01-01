/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.PositiveSourceIshiiAdjoint

/-! # The remaining Euclidean Ishii input and its actual metric-chart application

Ishii, Funkcialaj Ekvacioj 38 (1995), pp.101--103, Theorem 1.
The coefficient hypotheses below are the smooth-coefficient special case
of that theorem. The solution and forcing are merely continuous.
-/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Geometry
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

def positiveSourceIshiiEuclideanOperator
    (A : ℝ × E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ)
    (β : ℝ × E → Fin (Module.finrank ℝ E) → ℝ) (φ : ℝ × E → ℝ) (p : ℝ × E) : ℝ :=
  fderiv ℝ φ p (1,0) -
    (∑ i, ∑ j, A p i j * fderiv ℝ (fderiv ℝ φ) p (0,chartModelBasis E i) (0,chartModelBasis E j)) +
    ∑ k, β p k * fderiv ℝ φ p (0,chartModelBasis E k)

def positiveSourceIshiiEuclideanAdjoint
    (A : ℝ × E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ)
    (β : ℝ × E → Fin (Module.finrank ℝ E) → ℝ) (φ : ℝ × E → ℝ) (p : ℝ × E) : ℝ :=
  -(∑ i, ∑ j, fderiv ℝ (fderiv ℝ (fun q => A q i j*φ q))
    p (0,chartModelBasis E j) (0,chartModelBasis E i)) -
    (∑ k, fderiv ℝ (fun q => β q k*φ q) p (0,chartModelBasis E k)) - fderiv ℝ φ p (1,0)

/-- The Euclidean literature input, with zero time principal block and
time drift `+1`. No derivative, Lipschitz, or Sobolev premise on `v` appears.
The source is independent of `v`, and no kernel or flow is included. -/
def EuclideanIshiiSupersolutionStatement : Prop :=
  ∀ (Ω : Set (ℝ × E)), IsOpen Ω →
    ∀ (A : ℝ × E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ)
      (β : ℝ × E → Fin (Module.finrank ℝ E) → ℝ),
      (∀ i j, ContDiffOn ℝ 2 (fun p => A p i j) Ω) →
      (∀ p ∈ Ω, Matrix.PosSemidef (A p)) → (∀ k, ContDiffOn ℝ 1 (fun p => β p k) Ω) →
      ∀ v f : ℝ × E → ℝ, ContinuousOn v Ω → ContinuousOn f Ω →
      (∀ p ∈ Ω, ∀ φ : ℝ × E → ℝ, ContDiffAt ℝ 2 φ p →
        IsLocalMin (fun q => v q-φ q) p → f p ≤ positiveSourceIshiiEuclideanOperator A β φ p) →
      ∀ φ : ℝ × E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        (∀ p, 0 ≤ φ p) →
        0 ≤ ∫ p, v p*positiveSourceIshiiEuclideanAdjoint A β φ p - f p*φ p
          ∂((volume : Measure ℝ).prod (modelHaar (E := E)))

section Manifold
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

/-- All Euclidean coefficient regularity needed by Ishii is derived from
the original smooth flow, independently of the weak scalar and its source. -/
theorem positiveSourceIshii_coefficients_smooth
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {a b : ℝ} (hab : a < b)
    (hflow : IsRicciFlowOn G (Icc a b)) (α : M) :
    (∀ i j, ContDiffOn ℝ ∞ (fun p => positiveSourceIshiiPrincipal G α p i j)
      (Ioo a b ×ˢ (extChartAt 𝓘(ℝ, E) α).target)) ∧
    (∀ k, ContDiffOn ℝ ∞ (fun p => positiveSourceIshiiDrift G α p k)
      (Ioo a b ×ˢ (extChartAt 𝓘(ℝ, E) α).target)) := by
  have hG := (hflow.locallySmooth a ⟨le_rfl,hab.le⟩ b ⟨hab.le,le_rfl⟩ hab.le).metricFamilySmoothOn
    hab.le
  have hA (i j : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞
      (fun p => positiveSourceIshiiPrincipal G α p i j)
      (Ioo a b ×ˢ (extChartAt 𝓘(ℝ, E) α).target) := by
    simpa only [RealTimeInterval.closed, positiveSourceIshiiPrincipal,(isOpen_extChartAt_target (I
      := 𝓘(ℝ, E))
      α).interior_eq] using
      hG.chartInvGramOnE_contDiffOn (fun _ ht => ht) α i j
  refine ⟨hA,?_⟩
  intro k
  apply ContDiffOn.sum
  intro i _
  apply ContDiffOn.sum
  intro j _
  apply (hA i j).mul
  simpa only [RealTimeInterval.closed, (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) α).interior_eq]
    using
    hG.chartChristoffelOnE_contDiffOn (fun _ ht => ht) isOpen_Ioo.uniqueDiffOn α i j k

/-- The Euclidean Ishii implication applies to the actual chart inverse
metric and drift of the original flow, with the original forcing pulled back
on the same chart. All solution regularity remains mere continuity. -/
theorem positiveSourceIshii_chart_distribution
    (hIshii : EuclideanIshiiSupersolutionStatement (E := E))
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {a b : ℝ} (hab : a < b)
    (hflow : IsRicciFlowOn G (Icc a b)) {V B : ℝ → M → ℝ}
    (hV : ContinuousOn (uncurry V) (Ioo a b ×ˢ univ))
    (hB : ContinuousOn (uncurry B) (Ioo a b ×ˢ univ))
    (hvis : ViscosityHeatSupersolutionOn G V B (Ioo a b)) (α : M)
    {φ : ℝ × E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ioo a b ×ˢ (extChartAt 𝓘(ℝ, E) α).target) (hφ0 : ∀ p, 0 ≤ φ p) :
    0 ≤ ∫ p, V p.1 ((extChartAt 𝓘(ℝ, E) α).symm p.2)*positiveSourceIshiiCoordinateAdjoint G α φ p -
      B p.1 ((extChartAt 𝓘(ℝ, E) α).symm p.2)*φ p
      ∂((volume : Measure ℝ).prod (modelHaar (E := E))) := by
  let Ω := Ioo a b ×ˢ (extChartAt 𝓘(ℝ, E) α).target
  let A := fun p => positiveSourceIshiiPrincipal G α p
  let β := fun p => positiveSourceIshiiDrift G α p
  have hΩ : IsOpen Ω := isOpen_Ioo.prod (isOpen_extChartAt_target α)
  obtain ⟨hA,hβ⟩ := positiveSourceIshii_coefficients_smooth hab hflow α
  have hpos (p : ℝ × E) (hp : p ∈ Ω) : Matrix.PosSemidef (A p) :=
    (chartInvGramOnE_posDef (G p.1) α hp.2).posSemidef
  have hc : ContinuousOn (fun p : ℝ × E => (p.1,(extChartAt 𝓘(ℝ, E) α).symm p.2)) Ω :=
    continuousOn_fst.prodMk ((continuousOn_extChartAt_symm α).comp continuousOn_snd (fun _ hp =>
      hp.2))
  have hv := hV.comp hc (fun _ hp => ⟨hp.1,mem_univ _⟩)
  have hb := hB.comp hc (fun _ hp => ⟨hp.1,mem_univ _⟩)
  exact hIshii Ω hΩ A β (fun i j => (hA i j).of_le (by simp)) hpos
    (fun k => (hβ k).of_le (by norm_num)) _ _ hv hb
    (fun p hp φ hφ hm => hvis.coordinate_lower_contact α hp hφ hm) φ hφ hφc hφs hφ0

end Manifold
end RicciFlow.VolumeDichotomy
