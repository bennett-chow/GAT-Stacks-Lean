import IndexTheory.Integration.MetricVolumeCoordinates
import IndexTheory.Tensor.InteriorProduct
import IndexTheory.Integration.MetricVolumeForm
import DifferentialGeometry.Tensor.Exterior.Basic
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.Formula

/-!
# Exterior derivative of metric-volume contraction

The chart calculation uses the actual metric density and the existing
Voss–Weyl divergence. The sign from inserting a vector in the first slot
cancels the sign in the exterior derivative.
-/

open Bundle Manifold Module Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace IndexTheory

private theorem topForm_curryLeft_apply_removeNth
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}
    (omegaForm : V [⋀^Fin (n + 1)]→L[ℝ] ℝ)
    (b : Basis (Fin (n + 1)) ℝ V) (v : V) (i : Fin (n + 1)) :
    omegaForm.curryLeft v (i.removeNth b) =
      (-1 : ℝ) ^ (i : ℕ) * (omegaForm b * b.coord i v) := by
  classical
  have hb : Basis.mk b.linearIndependent b.span_eq.ge = b := by
    apply Basis.eq_of_apply_eq
    intro j
    exact Basis.mk_apply _ _ j
  have hcoord := b.det_smul_mk_coord_eq_det_update b.linearIndependent b.span_eq.ge i
  rw [b.det_self, hb, one_smul] at hcoord
  have hd := congrArg (fun f => f (Function.update (fun j => b j) i v))
    (omegaForm.toAlternatingMap.eq_smul_basis_det b)
  change omegaForm (Function.update (fun j => b j) i v) =
    omegaForm b * b.det (Function.update (fun j => b j) i v) at hd
  have hdet : b.det (Function.update (fun j => b j) i v) = b.coord i v :=
    (congrArg (fun f : V →ₗ[ℝ] ℝ => f v) hcoord).symm
  rw [hdet] at hd
  change omegaForm (Matrix.vecCons v (i.removeNth b)) = _
  rw [← omegaForm.neg_one_pow_smul_map_insertNth i v (i.removeNth b),
    Fin.insertNth_removeNth, hd]
  simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]

private theorem extDeriv_apply_basis_of_coefficients
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (A : E → E [⋀^Fin n]→L[ℝ] ℝ) (b : Basis (Fin (n + 1)) ℝ E) (x : E)
    (hA : DifferentiableAt ℝ A x) (c : ℝ) (f : Fin (n + 1) → E → ℝ)
    (hf : ∀ i, DifferentiableAt ℝ (f i) x)
    (hcoeff : ∀ i : Fin (n + 1), (fun y => A y (i.removeNth b)) =ᶠ[𝓝 x]
      (fun y => (-1 : ℝ) ^ (i : ℕ) * (c * f i y))) :
    extDeriv A x b = c * ∑ i, fderiv ℝ (f i) x (b i) := by
  rw [extDeriv_apply hA, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [(hcoeff i).fderiv_eq, fderiv_const_mul ((hf i).const_mul c),
    fderiv_const_mul (hf i)]
  simp only [_root_.smul_apply, smul_eq_mul, zsmul_eq_mul,
    Int.cast_pow, Int.cast_neg, Int.cast_one]
  have hs : (-1 : ℝ) ^ (i : ℕ) * (-1 : ℝ) ^ (i : ℕ) = 1 := by
    rw [← mul_pow]
    simp
  calc
    _ = ((-1 : ℝ) ^ (i : ℕ) * (-1 : ℝ) ^ (i : ℕ)) *
        (c * fderiv ℝ (f i) x (b i)) := by ring
    _ = _ := by rw [hs, one_mul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

attribute [local instance] Classical.propDecidable

private theorem interiorProduct_localRep_eval {n : ℕ}
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (o : DifferentialGeometry.ManifoldOrientation I M (n + 1))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (e : Fin (finrank ℝ E) ≃ Fin (n + 1)) (p x : M)
    (hx : x ∈ (trivializationAt E (TangentSpace I) p).baseSet) (i : Fin (n + 1)) :
    (trivializationAt (E [⋀^Fin n]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin n) E (TangentSpace I)
        ℝ (Bundle.Trivial M ℝ)) p ⟨x, interiorProduct X (metricVolumeForm g o) x⟩).2
      (i.removeNth ((chartModelBasis E).reindex e)) =
      (-1 : ℝ) ^ (i : ℕ) *
        ((if ((chartModelBasis E).reindex e).orientation = o.inChart p x hx then 1 else -1) *
          (chartCoeff (I := I) p X (e.symm i) x * chartDensity g p x)) := by
  classical
  let b := (chartBasisFamily (I := I) p hx).reindex e
  let b₀ := (chartModelBasis E).reindex e
  have hvec : (fun j => (trivializationAt E (TangentSpace I) p).symmL ℝ x
      ((i.removeNth b₀) j)) = i.removeNth b := by
    funext j
    change (trivializationAt E (TangentSpace I) p).symmL ℝ x
        ((chartModelBasis E).reindex e (i.succAbove j)) =
      (chartBasisFamily (I := I) p hx).reindex e (i.succAbove j)
    rw [Basis.reindex_apply, Basis.reindex_apply, chartBasisFamily_apply]
    rfl
  have hcoord : b.coord i (X x) = chartCoeff (I := I) p X (e.symm i) x := by
    change ((chartBasisFamily (I := I) p hx).reindex e).repr (X x) i = _
    rw [Basis.repr_reindex_apply]
    unfold chartBasisFamily
    rw [Basis.map_repr]
    rfl
  rw [DifferentialGeometry.continuousAlternatingMap_trivializationAt_apply,
    interiorProduct_apply, metricVolumeForm_apply]
  change (metricVolumeFormAt g o x).curryLeft (X x)
    (fun j => (trivializationAt E (TangentSpace I) p).symmL ℝ x ((i.removeNth b₀) j)) = _
  rw [hvec, topForm_curryLeft_apply_removeNth, hcoord]
  change (-1 : ℝ) ^ (i : ℕ) *
    (metricVolumeFormAt g o x ((chartBasisFamily (I := I) p hx).reindex e) *
      chartCoeff (I := I) p X (e.symm i) x) = _
  rw [metricVolumeFormAt_chartBasis]
  ring

/-- The exterior derivative of contraction with the actual oriented metric volume
is the canonical Voss–Weyl divergence times that same volume form. -/
theorem exteriorDerivativeAtInterior_interiorProduct_metricVolumeForm
    {n : ℕ}
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (o : DifferentialGeometry.ManifoldOrientation I M (n + 1))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M)
    (hxi : I.IsInteriorPoint x) :
    DifferentialGeometry.DifferentialForm.exteriorDerivativeAtInterior
        (interiorProduct X (metricVolumeForm g o)) x hxi =
      divergenceG g X x • metricVolumeFormAt g o x := by
  classical
  let e : Fin (finrank ℝ E) ≃ Fin (n + 1) := finCongr o.dimension_eq
  let b₀ := (chartModelBasis E).reindex e
  have hx : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I) x
  let b := (chartBasisFamily (I := I) x hx).reindex e
  let β := interiorProduct X (metricVolumeForm g o)
  let A : E → E [⋀^Fin n]→L[ℝ] ℝ := fun y =>
    (trivializationAt (E [⋀^Fin n]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin n) E (TangentSpace I)
        ℝ (Bundle.Trivial M ℝ)) x ⟨(extChartAt I x).symm y, β ((extChartAt I x).symm y)⟩).2
  let y₀ := extChartAt I x x
  have hyt : y₀ ∈ interior (extChartAt I x).target := I.isInteriorPoint_iff.mp hxi
  have htarget : (extChartAt I x).target ∈ 𝓝 y₀ := mem_interior_iff_mem_nhds.mp hyt
  have hA : DifferentiableAt ℝ A y₀ :=
    ((DifferentialGeometry.DifferentialForm.localRep_contDiffOn β x).contDiffAt htarget).differentiableAt (by simp)
  let c : ℝ := if b₀.orientation = o.inChart x x hx then 1 else -1
  let f : Fin (n + 1) → E → ℝ := fun i y =>
    chartCoeffOnE (I := I) x X (e.symm i) y * chartDensityOnE g x y
  have hf (i : Fin (n + 1)) : DifferentiableAt ℝ (f i) y₀ :=
    ((chartCoeffOnE_mul_chartDensityOnE_contDiffOn g x X (e.symm i)).contDiffAt htarget).differentiableAt (by simp)
  obtain ⟨U, hU, hxU, hUt, ho⟩ := o.locally_constant x x hx
  have hleft : (extChartAt I x).symm y₀ = x := (extChartAt I x).left_inv (mem_extChartAt_source x)
  have hcont : ContinuousAt (extChartAt I x).symm y₀ :=
    continuousAt_extChartAt_symm' (I := I) (M := M) (x := x) (x' := x) (mem_extChartAt_source x)
  have hpre : (extChartAt I x).symm ⁻¹' U ∈ 𝓝 y₀ :=
    hcont.preimage_mem_nhds (by simpa only [hleft] using hU.mem_nhds hxU)
  have hcoeff (i : Fin (n + 1)) : (fun y => A y (i.removeNth b₀)) =ᶠ[𝓝 y₀]
      (fun y => (-1 : ℝ) ^ (i : ℕ) * (c * f i y)) := by
    filter_upwards [hpre] with y hy
    have h := interiorProduct_localRep_eval g o X e x ((extChartAt I x).symm y) (hUt hy) i
    have horient : o.inChart x ((extChartAt I x).symm y) (hUt hy) = o.inChart x x hx :=
      ho _ hy
    rw [horient] at h
    exact h
  have hcalc := extDeriv_apply_basis_of_coefficients A b₀ y₀ hA c f hf hcoeff
  have hsum : (∑ i : Fin (n + 1), fderiv ℝ (f i) y₀ (b₀ i)) =
      ∑ j : Fin (finrank ℝ E), partialDeriv j
        (fun y => chartCoeffOnE (I := I) x X j y * chartDensityOnE g x y) y₀ := by
    simp only [b₀, Basis.reindex_apply]
    exact Equiv.sum_comp e.symm (fun j => partialDeriv j
      (fun y => chartCoeffOnE (I := I) x X j y * chartDensityOnE g x y) y₀)
  rw [hsum] at hcalc
  have hvec : (fun i => (trivializationAt E (TangentSpace I) x).symmL ℝ x (b₀ i)) = b := by
    funext i
    change (trivializationAt E (TangentSpace I) x).symmL ℝ x
      ((chartModelBasis E).reindex e i) = (chartBasisFamily (I := I) x hx).reindex e i
    rw [Basis.reindex_apply, Basis.reindex_apply, chartBasisFamily_apply]
    rfl
  have hlocal := congrArg (fun L : E [⋀^Fin (n + 1)]→L[ℝ] ℝ => L b₀)
    (DifferentialGeometry.DifferentialForm.exteriorDerivative_localRepresentation β
      (mem_extChartAt_source x) hxi)
  rw [DifferentialGeometry.continuousAlternatingMap_trivializationAt_apply] at hlocal
  change DifferentialGeometry.DifferentialForm.exteriorDerivativeAtInterior β x hxi
    (fun i => (trivializationAt E (TangentSpace I) x).symmL ℝ x (b₀ i)) = extDeriv A y₀ b₀ at hlocal
  rw [hvec, hcalc] at hlocal
  have hvol : metricVolumeFormAt g o x b = c * chartDensity g x x :=
    metricVolumeFormAt_chartBasis g o e x x hx
  have hvalue : DifferentialGeometry.DifferentialForm.exteriorDerivativeAtInterior β x hxi b =
      divergenceG g X x * metricVolumeFormAt g o x b := by
    rw [hvol, divergence_g_def, localDivergence_def]
    rw [hlocal]
    have hpos := ne_of_gt (chartDensity_pos g x hx)
    field_simp [hpos]
    ring
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  rw [(DifferentialGeometry.DifferentialForm.exteriorDerivativeAtInterior β x hxi).toAlternatingMap.eq_smul_basis_det b,
    (divergenceG g X x • metricVolumeFormAt g o x).toAlternatingMap.eq_smul_basis_det b]
  exact congrArg (fun r : ℝ => r • b.det) hvalue

/-- On a boundaryless manifold the same identity is an equality of evaluations
of the globally bundled exterior derivative. -/
theorem exteriorDerivative_interiorProduct_metricVolumeForm_apply
    [BoundarylessManifold I M] {n : ℕ}
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (o : DifferentialGeometry.ManifoldOrientation I M (n + 1))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    DifferentialGeometry.DifferentialForm.exteriorDerivative
        (interiorProduct X (metricVolumeForm g o)) x =
      divergenceG g X x • metricVolumeFormAt g o x :=
  exteriorDerivativeAtInterior_interiorProduct_metricVolumeForm g o X x
    BoundarylessManifold.isInteriorPoint

end IndexTheory
