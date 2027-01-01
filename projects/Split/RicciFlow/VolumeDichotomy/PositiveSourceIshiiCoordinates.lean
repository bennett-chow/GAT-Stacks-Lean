/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.PositiveSourceViscosity
import DifferentialGeometry.Geometry.Operator.Laplacian.Coordinates
import RicciFlow.Geometry.Operator.LaplacianChart

/-! # The actual nondivergence coordinate heat operator at lower contacts -/
noncomputable section
open Set Filter Function DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

/-- The spatial principal coefficients are the actual inverse Gram entries.
The time row and column of the full spacetime principal matrix are zero. -/
def positiveSourceIshiiPrincipal
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (a : M)
    (p : ℝ × E) (i j : Fin (Module.finrank ℝ E)) : ℝ :=
  chartInvGramOnE (G p.1) a i j p.2

/-- The spatial drift in `∂t-Δ` has the positive contracted-Christoffel
sign. The time drift is the constant `+1`. -/
def positiveSourceIshiiDrift
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (a : M)
    (p : ℝ × E) (k : Fin (Module.finrank ℝ E)) : ℝ :=
  ∑ i, ∑ j, positiveSourceIshiiPrincipal G a p i j * chartChristoffel (G p.1) a i j k p.2

/-- The literal Euclidean nondivergence operator in the fixed spatial chart. -/
def positiveSourceIshiiCoordinateOperator
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (a : M)
    (φ : ℝ × E → ℝ) (p : ℝ × E) : ℝ :=
  fderiv ℝ φ p (1,0) -
    (∑ i, ∑ j, positiveSourceIshiiPrincipal G a p i j *
      fderiv ℝ (fderiv ℝ φ) p (0,chartModelBasis E i) (0,chartModelBasis E j)) +
    ∑ k, positiveSourceIshiiDrift G a p k * fderiv ℝ φ p (0,chartModelBasis E k)

private theorem positiveSourceIshii_drift_reorder
    {ι : Type*} [Fintype ι] (A : ι → ι → ℝ) (Γ : ι → ι → ι → ℝ) (d : ι → ℝ) :
    (∑ i, ∑ j, A i j * (∑ k, Γ i j k * d k)) =
      ∑ k, (∑ i, ∑ j, A i j * Γ i j k) * d k := by
  classical
  calc
    _ = ∑ i, ∑ j, ∑ k, (A i j * Γ i j k) * d k := by
      simp only [Finset.mul_sum, mul_assoc]
    _ = ∑ i, ∑ k, ∑ j, (A i j * Γ i j k) * d k := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, (A i j * Γ i j k) * d k := Finset.sum_comm
    _ = _ := by simp only [Finset.sum_mul]

/-- The actual intrinsic heat operator of a coordinate test has exactly
the inverse-metric principal part and contracted-Christoffel drift above. -/
theorem positiveSourceIshiiCoordinateOperator_eq_heat
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (a : M)
    {p : ℝ × E} (hp : p.2 ∈ (extChartAt 𝓘(ℝ, E) a).target)
    {φ : ℝ × E → ℝ} (hφ : ContDiffAt ℝ 2 φ p) :
    positiveSourceIshiiCoordinateOperator G a φ p =
      deriv (fun s => φ (s,p.2)) p.1 -
        laplacian (LeviCivita (G p.1)) (G p.1)
          (fun x => φ (p.1,extChartAt 𝓘(ℝ, E) a x))
          ((extChartAt 𝓘(ℝ, E) a).symm p.2) := by
  let x := (extChartAt 𝓘(ℝ, E) a).symm p.2
  have hx : x ∈ (chartAt E a).source := by
    simpa only [x,extChartAt_source] using (extChartAt 𝓘(ℝ, E) a).map_target hp
  have he : extChartAt 𝓘(ℝ, E) a x = p.2 := (extChartAt 𝓘(ℝ, E) a).right_inv hp
  have ht := ((hφ.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
  change deriv (fun s => φ (s,p.2)) p.1 = _ at ht
  have hlap := laplacian_time_slice_comp_extChartAt (G p.1) a hx φ
    (show ContDiffAt ℝ 2 φ (p.1,extChartAt 𝓘(ℝ, E) a x) by simpa only [he] using hφ)
  rw [he] at hlap
  rw [ht,hlap]
  simp only [mul_sub,Finset.sum_sub_distrib]
  rw [positiveSourceIshii_drift_reorder]
  dsimp only [positiveSourceIshiiCoordinateOperator,positiveSourceIshiiPrincipal,
    positiveSourceIshiiDrift]
  ring

/-- Every intrinsic lower contact inequality pulls back to the genuine
Euclidean nondivergence inequality. No regularity of `V` is added here. -/
theorem ViscosityHeatSupersolutionOn.coordinate_lower_contact
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {V B : ℝ → M → ℝ} {J : Set ℝ}
    (hvis : ViscosityHeatSupersolutionOn G V B J) (a : M) {p : ℝ × E}
    (hp : p ∈ J ×ˢ (extChartAt 𝓘(ℝ, E) a).target) {φ : ℝ × E → ℝ}
    (hφ : ContDiffAt ℝ 2 φ p)
    (hmin : IsLocalMin (fun z : ℝ × E => V z.1 ((extChartAt 𝓘(ℝ, E) a).symm z.2) - φ z) p) :
    B p.1 ((extChartAt 𝓘(ℝ, E) a).symm p.2) ≤ positiveSourceIshiiCoordinateOperator G a φ p := by
  let x := (extChartAt 𝓘(ℝ, E) a).symm p.2
  let C := fun z : ℝ × M => (z.1,extChartAt 𝓘(ℝ, E) a z.2)
  let u := fun s y => φ (C (s,y))
  have hx : x ∈ (chartAt E a).source := by
    simpa only [x,extChartAt_source] using (extChartAt 𝓘(ℝ, E) a).map_target hp.2
  have hCx : C (p.1,x) = p := by simp only [C,x,(extChartAt 𝓘(ℝ, E) a).right_inv hp.2,Prod.eta]
  have hC : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ,E)) (𝓘(ℝ).prod 𝓘(ℝ,E)) 2 C (p.1,x) :=
    contMDiffAt_fst.prodMk ((contMDiffAt_extChartAt' hx).comp (p.1,x) contMDiffAt_snd)
  have hu : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ,E)) 𝓘(ℝ) 2 (uncurry u) (p.1,x) := by
    have hφ' : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ,E)) 𝓘(ℝ) 2 φ p := by
      rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod]
      exact hφ.contMDiffAt
    have hφC : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ,E)) 𝓘(ℝ) 2 φ (C (p.1,x)) := by
      rw [hCx]
      exact hφ'
    exact hφC.comp (p.1,x) hC
  have hmC : IsLocalMin ((fun z : ℝ × E =>
      V z.1 ((extChartAt 𝓘(ℝ,E) a).symm z.2)-φ z) ∘ C) (p.1,x) := by
    apply IsLocalMin.comp_continuous
    · simpa only [hCx] using hmin
    · exact hC.continuousAt
  have hm : IsLocalMin (fun z : ℝ × M => V z.1 z.2-u z.1 z.2) (p.1,x) := by
    apply hmC.congr
    filter_upwards [(isOpen_univ.prod (chartAt E a).open_source).mem_nhds
      (show (p.1,x) ∈ univ ×ˢ (chartAt E a).source from ⟨mem_univ _,hx⟩)] with z hz
    dsimp only [C,u,Function.comp_apply]
    rw [(extChartAt 𝓘(ℝ,E) a).left_inv (by simpa only [extChartAt_source] using hz.2)]
  have hh := hvis p.1 hp.1 x u hu hm
  rw [positiveSourceIshiiCoordinateOperator_eq_heat G a hp.2 hφ]
  have ht : (fun s => u s x) = fun s => φ (s,p.2) := by
    funext s
    simp only [u,C,x,(extChartAt 𝓘(ℝ,E) a).right_inv hp.2]
  simpa only [ht,u,C] using hh

end RicciFlow.VolumeDichotomy
