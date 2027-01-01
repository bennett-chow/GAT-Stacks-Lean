import IndexTheory.Integration.MetricVolumeCoordinates
import IndexTheory.Tensor.TopFormTrace
import DifferentialGeometry.Geometry.Connection.LeviCivita.Chart.LogDensity
import DifferentialGeometry.Geometry.Curvature.Coordinates.ChristoffelContraction
import DifferentialGeometry.Tensor.Exterior.Basic
import Batteries.Tactic.OpenPrivate

/-! # Parallelism of the canonical metric volume in Levi-Civita coordinates -/

noncomputable section

open Bundle Manifold Module Set Filter
open scoped Manifold ContDiff Topology BigOperators

namespace IndexTheory

open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open private chartConnectionBilin chartConnectionBilin_apply
  from DifferentialGeometry.Geometry.Connection.LeviCivita.Chart.Koszul

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless]

omit [Nontrivial E] in
private theorem density_directional_logDerivative
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) (x : M) (X : E) :
    fderiv ℝ (chartDensityOnE g x) (extChartAt I x x) X =
      (∑ a : Fin (finrank ℝ E), chartCoord a
        (chartChristoffelContraction g x X (chartModelBasis E a) (extChartAt I x x))) *
      chartDensity g x x := by
  classical
  have hρ : chartDensity g x x ≠ 0 := ne_of_gt
    (chartDensity_pos g x (mem_baseSet_trivializationAt E (TangentSpace I) x))
  have hd (p : Fin (finrank ℝ E)) :=
    (div_eq_iff hρ).mp (lcTrace_logDensity g x p)
  have hX : fderiv ℝ (chartDensityOnE g x) (extChartAt I x x) X =
      ∑ p, chartCoord p X * partialDeriv p (chartDensityOnE g x) (extChartAt I x x) := by
    conv_lhs => arg 2; rw [← (chartModelBasis E).sum_repr X]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, partialDeriv, chartCoord]
  rw [hX]
  simp_rw [hd, DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions.chartCoord_chartChristoffelContraction, chartCoord,
    Basis.repr_self_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro a _
  ring

omit [I.Boundaryless] in
private theorem volume_localRep_basis_eventually {n : ℕ}
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (o : DifferentialGeometry.ManifoldOrientation I M n) (x : M)
    (e : Fin (finrank ℝ E) ≃ Fin n) :
    let A := fun y : E =>
      (trivializationAt (E [⋀^Fin n]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin n) E (TangentSpace I)
          ℝ (Bundle.Trivial M ℝ)) x
          ⟨(extChartAt I x).symm y, metricVolumeForm g o ((extChartAt I x).symm y)⟩).2
    let b := (chartModelBasis E).reindex e
    ∃ c : ℝ, (fun y => A y b) =ᶠ[𝓝 (extChartAt I x x)]
      fun y => c * chartDensityOnE g x y := by
  classical
  dsimp only
  have hx := mem_baseSet_trivializationAt E (TangentSpace I) x
  let b := (chartModelBasis E).reindex e
  refine ⟨if b.orientation = o.inChart x x hx then 1 else -1, ?_⟩
  obtain ⟨U, hU, hxU, hUt, ho⟩ := o.locally_constant x x hx
  have hleft : (extChartAt I x).symm (extChartAt I x x) = x :=
    (extChartAt I x).left_inv (mem_extChartAt_source x)
  have hcont : ContinuousAt (extChartAt I x).symm (extChartAt I x x) :=
    continuousAt_extChartAt_symm' (I := I) (M := M) (x := x) (x' := x)
      (mem_extChartAt_source x)
  have hpre : (extChartAt I x).symm ⁻¹' U ∈ 𝓝 (extChartAt I x x) :=
    hcont.preimage_mem_nhds (by simpa only [hleft] using hU.mem_nhds hxU)
  filter_upwards [hpre] with y hy
  rw [DifferentialGeometry.continuousAlternatingMap_trivializationAt_apply,
    metricVolumeForm_apply]
  have hvec : (fun j => (trivializationAt E (TangentSpace I) x).symmL ℝ
      ((extChartAt I x).symm y) (b j)) =
      ((chartBasisFamily (I := I) x (hUt hy)).reindex e : Fin n → _) := by
    funext j
    rw [Basis.reindex_apply, Basis.reindex_apply, chartBasisFamily_apply]
    rfl
  change metricVolumeFormAt g o ((extChartAt I x).symm y)
    (fun j => (trivializationAt E (TangentSpace I) x).symmL ℝ
      ((extChartAt I x).symm y) (b j)) = _
  have horient : o.inChart x ((extChartAt I x).symm y) (hUt hy) = o.inChart x x hx :=
    ho _ hy
  rw [hvec, metricVolumeFormAt_chartBasis, horient]
  rfl

/-- The derivative of the actual oriented metric volume in centered chart
coordinates equals the sum of its Levi-Civita slot actions. -/
theorem metricVolumeForm_localRep_fderiv {n : ℕ}
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (o : DifferentialGeometry.ManifoldOrientation I M n) (x : M) (X : E)
    (v : Fin n → E) :
    let A := fun y : E =>
      (trivializationAt (E [⋀^Fin n]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin n) E (TangentSpace I)
          ℝ (Bundle.Trivial M ℝ)) x
          ⟨(extChartAt I x).symm y, metricVolumeForm g o ((extChartAt I x).symm y)⟩).2
    fderiv ℝ A (extChartAt I x x) X v =
      ∑ i, A (extChartAt I x x)
        (Function.update v i
          (chartChristoffelContraction g x X (v i) (extChartAt I x x))) := by
  classical
  intro A
  let y₀ := extChartAt I x x
  let e : Fin (finrank ℝ E) ≃ Fin n := finCongr o.dimension_eq
  let b := (chartModelBasis E).reindex e
  have htarget := (isOpen_extChartAt_target (I := I) x).mem_nhds (mem_extChartAt_target (I := I) x)
  have hA : DifferentiableAt ℝ A y₀ :=
    ((DifferentialGeometry.DifferentialForm.localRep_contDiffOn
      (metricVolumeForm g o) x).contDiffAt htarget).differentiableAt (by simp)
  have hρ : DifferentiableAt ℝ (chartDensityOnE g x) y₀ :=
    ((chartDensityOnE_contDiffOn g x).contDiffAt htarget).differentiableAt (by simp)
  obtain ⟨c, hc⟩ := volume_localRep_basis_eventually g o x e
  have hbder : (fderiv ℝ A y₀ X) b =
      c * fderiv ℝ (chartDensityOnE g x) y₀ X := by
    rw [← fderiv_continuousAlternatingMap_apply_const_apply hA,
      hc.fderiv_eq, fderiv_const_mul hρ]
    rfl
  have hleft : (extChartAt I x).symm y₀ = x :=
    (extChartAt I x).left_inv (mem_extChartAt_source x)
  have hbval : A y₀ b = c * chartDensity g x x := by
    have hh : A y₀ b = c * chartDensityOnE g x y₀ := hc.self_of_nhds
    change A y₀ b = c * chartDensity g x ((extChartAt I x).symm y₀) at hh
    rwa [hleft] at hh
  let L := chartConnectionBilin g x y₀ X
  have hL (w : E) : L w = chartChristoffelContraction g x X w y₀ :=
    chartConnectionBilin_apply g x y₀ X w
  have htrace : (∑ i, b.coord i (L (b i))) =
      ∑ a : Fin (finrank ℝ E), chartCoord a
        (chartChristoffelContraction g x X (chartModelBasis E a) y₀) := by
    rw [← e.sum_comp]
    apply Finset.sum_congr rfl
    intro a _
    simp only [b, Basis.coord_apply, Basis.repr_reindex_apply, Basis.reindex_apply,
      Equiv.symm_apply_apply, hL, chartCoord]
  have hdb : (fderiv ℝ A y₀ X) b = (∑ i, b.coord i (L (b i))) * A y₀ b := by
    rw [hbder, hbval, htrace, density_directional_logDerivative]
    ring
  have hdv := congrArg (fun f => f v)
    ((fderiv ℝ A y₀ X).toAlternatingMap.eq_smul_basis_det b)
  have hav := congrArg (fun f => f v) ((A y₀).toAlternatingMap.eq_smul_basis_det b)
  change (fderiv ℝ A y₀ X) v = (fderiv ℝ A y₀ X) b * b.det v at hdv
  change A y₀ v = A y₀ b * b.det v at hav
  have hsum := (A y₀).sum_apply_update_eq_sum_basis_mul b L v
  simp_rw [hL] at hsum
  rw [hsum, hdv, hdb, hav, mul_assoc]
  simp only [hL]

end IndexTheory
