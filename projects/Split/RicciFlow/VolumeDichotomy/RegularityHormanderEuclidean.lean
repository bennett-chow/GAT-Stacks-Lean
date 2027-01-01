/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityHormanderFixedAdjoint
import RicciFlow.VolumeDichotomy.PositiveSourceIshiiEuclidean
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # The standard Euclidean smooth parabolic Weyl input

The PDE input is the uniformly parabolic special case of Hörmander,
*Hypoelliptic second order differential equations*, Acta Math.119 (1967),
Theorem 1.1, p.149, with the form (1.6). A smooth positive definite spatial
matrix supplies the spatial square fields, and the drift has nonzero time
component. The Euclidean PDE theorem remains explicit below.

Read source: the original Acta Mathematica scan,
https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/6044-11511_2006_Article_BF02392081.pdf
(SHA-256 cb35a5754324271396d90fc706f29b27cc0384878b85acbd94801d8d0d9a47e7).
For the negative of the heat operator the time component of `X₀` is `-1`.
The spatial square fields and `X₀` already span spacetime, so the bracket
criterion in that theorem does not require any further geometric input.
-/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- A genuine distributional solution for the Euclidean nondivergence
heat operator. No derivative, energy, absolute continuity or smooth
representative of the weak field is assumed. -/
def RegularityHormanderEuclideanEquation
    (A : ℝ × E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ)
    (β : ℝ × E → Fin (Module.finrank ℝ E) → ℝ) (u : ℝ × E → ℝ) (Ω : Set (ℝ × E)) : Prop :=
  let μ := (volume : Measure ℝ).prod (modelHaar (E := E))
  LocallyIntegrableOn u Ω μ ∧
    ∀ φ : ℝ × E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ p in Ω, u p*positiveSourceIshiiEuclideanAdjoint A β φ p ∂μ) = 0

/-- The explicit standard PDE input: smooth, locally uniformly parabolic
coefficients give smooth local representatives of genuine distributional
solutions. Smoothness and pointwise positive definiteness of the spatial
matrix imply local uniform parabolicity; no global ellipticity constant is
assumed. The time principal block is zero and the time drift is `+1`. -/
def EuclideanSmoothParabolicWeylStatement : Prop :=
  ∀ (Ω : Set (ℝ × E)), IsOpen Ω →
    ∀ (A : ℝ × E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ)
      (β : ℝ × E → Fin (Module.finrank ℝ E) → ℝ),
      (∀ i j, ContDiffOn ℝ ∞ (fun p => A p i j) Ω) →
      (∀ k, ContDiffOn ℝ ∞ (fun p => β p k) Ω) → (∀ p ∈ Ω, (A p).PosDef) →
      ∀ u : ℝ × E → ℝ, RegularityHormanderEuclideanEquation A β u Ω →
      ∀ p ∈ Ω, ∃ (W : Set (ℝ × E)) (w : ℝ × E → ℝ),
        IsOpen W ∧ p ∈ W ∧ W ⊆ Ω ∧ ContDiffOn ℝ ∞ w W ∧
          u =ᵐ[((volume : Measure ℝ).prod (modelHaar (E := E))).restrict W] w

/-- The representative is independent of the normalization of spatial Haar
measure. This retains the arbitrary Haar measure in the existing consumer. -/
theorem regularityHormander_haar_ae_transfer
    (ν : Measure E) [ν.IsAddHaarMeasure] {T : Set ℝ} {Ω : Set E} {u w : ℝ × E → ℝ}
    (hrep : u =ᵐ[(volume.restrict T).prod ((modelHaar (E := E)).restrict Ω)] w) :
    u =ᵐ[(volume.restrict T).prod (ν.restrict Ω)] w := by
  have : SigmaFinite ν := inferInstance
  have hν : ν ≪ modelHaar (E := E) := Measure.absolutelyContinuous_isAddHaarMeasure ν _
  have ht : (volume.restrict T : Measure ℝ) ≪ volume.restrict T := Measure.AbsolutelyContinuous.rfl
  exact hrep.filter_mono (ht.prod (hν.restrict Ω)).ae_le

section Manifold
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [T2Space M] [SigmaCompactSpace M] in
/-- The actual metric supplies all smooth coefficient data for the standard
Weyl theorem on an arbitrary open time domain. Only a point in that domain
is used to form the existing metric-family interface. -/
theorem regularityHormander_chart_coefficients_smooth
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) {J : Set ℝ}
    (hJ : IsOpen J) (hG : LocallySmoothOn G J) {t : ℝ} (ht : t ∈ J) (α : M) :
    (∀ i j, ContDiffOn ℝ ∞ (fun p => positiveSourceIshiiPrincipal G α p i j)
      (J ×ˢ (extChartAt 𝓘(ℝ, E) α).target)) ∧
    (∀ k, ContDiffOn ℝ ∞ (fun p => positiveSourceIshiiDrift G α p k)
      (J ×ˢ (extChartAt 𝓘(ℝ, E) α).target)) := by
  let D : RealTimeInterval :=
    { carrier := J, regular := J, initial := t, initial_mem := ht,
      regular_subset := Subset.rfl, regular_isOpen := hJ,
      regular_mem_nhds := fun hs => hJ.mem_nhds hs }
  have hg : MetricFamilySmoothOn D G := metricFamilySmoothOn_of_contMDiffOn D G hG.contMDiffOn
  have hA (i j : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞
      (fun p => positiveSourceIshiiPrincipal G α p i j) (J ×ˢ (extChartAt 𝓘(ℝ, E) α).target) := by
    simpa only [positiveSourceIshiiPrincipal,
      (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) α).interior_eq] using
      hg.chartInvGramOnE_contDiffOn (fun _ hs => hs) α i j
  refine ⟨hA,?_⟩
  intro k
  apply ContDiffOn.sum
  intro i _
  apply ContDiffOn.sum
  intro j _
  apply (hA i j).mul
  simpa only [(isOpen_extChartAt_target (I := 𝓘(ℝ, E)) α).interior_eq] using
    hg.chartChristoffelOnE_contDiffOn (fun _ hs => hs) hJ.uniqueDiffOn α i j k

omit [T2Space M] [SigmaCompactSpace M] in
/-- Once the genuine fixed-reference weak equation has been transported
to one actual chart, the Euclidean Weyl theorem yields the precise local
representative needed by the existing shrinker regularity consumer. -/
theorem regularityHormander_representative_of_coordinate_equation
    (hWeyl : EuclideanSmoothParabolicWeylStatement (E := E))
    (ν : Measure E) [ν.IsAddHaarMeasure]
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : ℝ → M → ℝ)
    {J : Set ℝ} (hJ : IsOpen J) (hG : LocallySmoothOn G J) {t : ℝ} (ht : t ∈ J)
    (x : M) {O : Set M} {Ω : Set E} (hΩ : IsOpen Ω)
    (hx : extChartAt 𝓘(ℝ, E) x x ∈ Ω) (hΩe : Ω ⊆ (extChartAt 𝓘(ℝ, E) x).target)
    (hΩO : MapsTo (extChartAt 𝓘(ℝ, E) x).symm Ω O)
    (hcoord : RegularityHormanderEuclideanEquation
      (fun p => positiveSourceIshiiPrincipal G x p) (fun p => positiveSourceIshiiDrift G x p)
      (fun p => u p.1 ((extChartAt 𝓘(ℝ, E) x).symm p.2)) (J ×ˢ Ω)) :
    ∃ (T : Set ℝ) (Ω' : Set E) (w : ℝ × E → ℝ),
      IsOpen T ∧ t ∈ T ∧ T ⊆ J ∧ IsOpen Ω' ∧ extChartAt 𝓘(ℝ, E) x x ∈ Ω' ∧
      Ω' ⊆ (extChartAt 𝓘(ℝ, E) x).target ∧ MapsTo (extChartAt 𝓘(ℝ, E) x).symm Ω' O ∧
      ContDiffOn ℝ ∞ w (T ×ˢ Ω') ∧
      (fun p : ℝ × E => u p.1 ((extChartAt 𝓘(ℝ, E) x).symm p.2)) =ᵐ[
        (volume.restrict T).prod (ν.restrict Ω')] w := by
  obtain ⟨hA,hβ⟩ := regularityHormander_chart_coefficients_smooth G hJ hG ht x
  obtain ⟨W,w,hW,hpW,hWsub,hw,hrep⟩ := hWeyl (J ×ˢ Ω) (hJ.prod hΩ)
    (fun p => positiveSourceIshiiPrincipal G x p) (fun p => positiveSourceIshiiDrift G x p)
    (fun i j => (hA i j).mono (prod_mono Subset.rfl hΩe))
    (fun k => (hβ k).mono (prod_mono Subset.rfl hΩe))
    (fun p hp => chartInvGramOnE_posDef (G p.1) x (hΩe hp.2)) _ hcoord
    (t,extChartAt 𝓘(ℝ, E) x x) ⟨ht,hx⟩
  obtain ⟨T,Ω',hT,hΩ',htT,hxΩ',hprod⟩ := isOpen_prod_iff.mp hW t _ hpW
  have hTJ : T ⊆ J := fun s hs =>
    (hWsub (hprod (show (s,extChartAt 𝓘(ℝ, E) x x) ∈ T ×ˢ Ω' from ⟨hs,hxΩ'⟩))).1
  have hΩsub : Ω' ⊆ Ω := fun y hy =>
    (hWsub (hprod (show (t,y) ∈ T ×ˢ Ω' from ⟨htT,hy⟩))).2
  refine ⟨T,Ω',w,hT,htT,hTJ,hΩ',hxΩ',hΩsub.trans hΩe,hΩO.mono_left hΩsub,hw.mono hprod,?_⟩
  apply regularityHormander_haar_ae_transfer ν
  rw [Measure.prod_restrict]
  exact ae_restrict_of_ae_restrict_of_subset hprod hrep

end Manifold
end RicciFlow.VolumeDichotomy
