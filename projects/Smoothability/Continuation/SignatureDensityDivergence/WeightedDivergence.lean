import Continuation.SignatureDensityDivergence.DensityDerivative
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Frame

/-! Weighted coordinate divergence for any smooth Riemannian metric. -/
noncomputable section
open Bundle TauCeti TauCeti.Manifold Riemannian.Tensor Filter Set
open scoped Manifold ContDiff Topology Matrix Matrix.Norms.Operator
namespace TauCeti
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ F (TangentSpace I : M → Type _)]

local notation "∇" => CovariantDerivative.leviCivitaConnection I M

/-- The actual metric divergence uses the same chart density as its volume measure.
All coefficients and derivatives are on the original manifold and tangent bundle. -/
theorem chartVolumeDensity_mul_divergence (a x : M)
    (hx : x ∈ (trivializationAt F (TangentSpace I) a).baseSet)
    (Y : ∀ y : M, TangentSpace I y)
    (hY : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y => TotalSpace.mk' F y (Y y)) x) :
    let e := trivializationAt F (TangentSpace I) a
    let b := Module.finBasis ℝ F
    chartVolumeDensity (I := I) a x * divergence I Y x =
      ∑ i, mvfderiv I (fun y => chartVolumeDensity (I := I) a y *
        e.localFrameCoeff I b i y (Y y)) x (e.localFrame b i x) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let _ : IsManifold I (minSmoothness ℝ 2) M := by
    simpa using (inferInstance : IsManifold I 2 M)
  let e := trivializationAt F (TangentSpace I) a
  let b := Module.finBasis ℝ F
  let E := e.localFrame b
  let q := fun i y => e.localFrameCoeff I b i y (Y y)
  let δ := chartVolumeDensity (I := I) a
  let Γ := fun i j k => christoffelSymbol I b e (∇) i j k x
  have hdiag (i) : e.localFrameCoeff I b i x ((∇) Y x (E i x)) =
      mvfderiv I (q i) x (E i x) + ∑ j, q j x * Γ i j i := by
    have h := congrArg (e.localFrameCoeff I b i x)
      (covariantDerivative_apply_localFrame_eq_sum b
        ((∇).isCovariantDerivativeOn (s := e.baseSet)) hx hY i)
    simp only [map_sum, map_smul, smul_eq_mul,
      localFrameCoeff_localFrame (I := I) (e := e) b hx, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
    exact h
  have hdiv : divergence I Y x =
      ∑ i, (mvfderiv I (q i) x (E i x) + ∑ j, q j x * Γ i j i) := by
    rw [divergence_def]
    rw [LinearMap.trace_eq_matrix_trace ℝ (e.basisAt b hx), Matrix.trace]
    apply Finset.sum_congr rfl
    intro i _
    change (LinearMap.toMatrix (e.basisAt b hx) (e.basisAt b hx)
      ((∇) Y x).toLinearMap) i i = _
    rw [LinearMap.toMatrix_apply]
    have hc := e.localFrameCoeff_apply_of_mem_baseSet (I := I) b hx
      (fun y => (∇) Y y (E i y)) i
    have he := e.localFrame_apply_of_mem_baseSet b (i := i) hx
    rw [← he]
    exact hc.symm.trans (hdiag i)
  have ht : (∇).IsTorsionFree :=
    (∇).torsion_eq_zero_iff.mp
      (CovariantDerivative.torsion_leviCivitaConnection_eq_zero I)
  have hsymm (i j k) : Γ i j k = Γ j i k :=
    christoffelSymbol_comm ht b a (by simpa using hx) i j k
  have hδ : MDifferentiableAt I 𝓘(ℝ) δ x :=
    ((contMDiffOn_chartVolumeDensity (I := I) (n := ∞) a).contMDiffAt
      (e.open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)
  have hq (i) : MDifferentiableAt I 𝓘(ℝ) (q i) x :=
    mdifferentiableAt_localFrameCoeff b hx hY i
  have hprod (i) : mvfderiv I (fun y => δ y * q i y) x (E i x) =
      δ x * mvfderiv I (q i) x (E i x) + q i x * (δ x * ∑ j, Γ i j j) := by
    have hp := congrArg (fun D : TangentSpace I x →L[ℝ] ℝ => D (E i x))
      (mvfderiv_mul hδ (hq i))
    have hd := mvfderiv_chartVolumeDensity a x hx (E i x)
    have hd' : mvfderiv I δ x (E i x) = δ x * ∑ j, Γ i j j := by
      simpa only [Γ, christoffelSymbol_apply] using hd
    simp only [add_apply, smul_apply, smul_eq_mul, hd'] at hp
    exact hp
  change δ x * divergence I Y x = ∑ i, mvfderiv I (fun y => δ y * q i y) x (E i x)
  rw [hdiv]
  simp only [hprod, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hsymm j i j]
  ring

end TauCeti
