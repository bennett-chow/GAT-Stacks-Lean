import Continuation.DeterminantCurvature.Adapter.CartanDerivativeComparison
import Continuation.SpinCCompatibility.Donor.SpinCTangentRegularity
import Continuation.SpinCCompatibility.Donor.NativeDiracCoframe
import Continuation.SpinCCompatibility.Donor.MvfderivCLM

/-! Selected donor assembly slice with receiving support proofs.
Exact original sources and adaptations are recorded in Evidence/donor-provenance.json. -/

namespace IndexTheory.Index.Spin4
noncomputable section
open Bundle Filter Set
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology


section Cocycle
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M) (q : ι → ∀ x : M, MetricTangentCoframe g x)

/-- The actual Levi–Civita coefficients satisfy the Cartan overlap law for
the genuine tangent representation. The law is derived from differentiation
of the coframe equality, not supplied as an operator-covariance hypothesis. -/
theorem leviCivitaCartanForm_overlap
    (hmatch : MatchesMetricCoframes (C := C) g q)
    (hq : ∀ i, ∀ u : EuclideanSpace ℝ (Fin 4), ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
      (C.baseSet i))
    (i j : ι) (x : M) (hx : x ∈ C.baseSet i ∩ C.baseSet j) (X : TangentSpace I x) :
    leviCivitaCartanForm g (q j) x X =
      spinCTangentConjugate (C.transition i j x) (leviCivitaCartanForm g (q i) x X) -
        (mvfderiv I (fun y => spinCTangentCLM (C.transition i j y)) x X).comp
          (spinCTangentCLM ((C.transition i j x)⁻¹)) := by
  let R : M → EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    fun y => spinCTangentCLM (C.transition i j y)
  have hnhds := ((C.isOpen_baseSet i).inter (C.isOpen_baseSet j)).mem_nhds hx
  have hR : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
      R x := ((C.contMDiffOn_tangentAction i j).contMDiffAt hnhds).mdifferentiableAt (by simp)
  have hm (y : M) (hy : y ∈ C.baseSet i ∩ C.baseSet j) (v : TangentSpace I y) :
      R y ((q i y).toContinuousLinearEquiv g v) = (q j y).toContinuousLinearEquiv g v := by
    let : ∀ z : M, NormedAddCommGroup (TangentSpace I z) := metricTangentNormedAddCommGroup g
    let : ∀ z : M, InnerProductSpace ℝ (TangentSpace I z) := metricTangentInnerProductSpace g
    have hh : C.MatchesCoframes q := hmatch
    change spinCTangentIsometry (C.transition i j y) (q i y v) = q j y v
    rw [hh i j y hy]
    simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
  have hfund (u : EuclideanSpace ℝ (Fin 4)) :
      mvfderiv I R x X u + leviCivitaCartanForm g (q j) x X (R x u) =
        R x (leviCivitaCartanForm g (q i) x X u) := by
    let Z : ∀ y, TangentSpace I y := fun y => ((q i y).toContinuousLinearEquiv g).symm u
    have hqi (v : EuclideanSpace ℝ (Fin 4)) :=
      ((hq i v).contMDiffAt ((C.isOpen_baseSet i).mem_nhds hx.1)).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
    have hqj (v : EuclideanSpace ℝ (Fin 4)) :=
      ((hq j v).contMDiffAt ((C.isOpen_baseSet j).mem_nhds hx.2)).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
    have hZ : MDifferentiableAt I I.tangent (fun y => (⟨y, Z y⟩ : TangentBundle I M)) x :=
      (hqi u).mdifferentiableAt (by simp)
    have heq : (fun y => R y u) =ᶠ[𝓝 x] (fun y => (q j y).toContinuousLinearEquiv g (Z y)) := by
      filter_upwards [hnhds] with y hy
      simpa only [Z, ContinuousLinearEquiv.apply_symm_apply] using hm y hy (Z y)
    have hd : mvfderiv I (fun y => (q j y).toContinuousLinearEquiv g (Z y)) x X =
        mvfderiv I R x X u := by
      have hd' : mvfderiv I (fun y => (q j y).toContinuousLinearEquiv g (Z y)) x =
          mvfderiv I (fun y => R y u) x := by
        unfold mvfderiv
        rw [heq.mfderiv_eq]
        rfl
      rw [hd', hR.mvfderiv_clm_apply (mdifferentiableAt_const (c := u))]
      simp only [mvfderiv_const, ContinuousLinearMap.comp_zero, zero_add,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    have hj := leviCivitaCartanForm_covariantDerivative g (q j) hqj hZ X
    have hi := leviCivitaCartanForm_apply g (q i) hqi X u
    have hh := hm x hx (LeviCivita g Z x X)
    have hpoint : R x u = (q j x).toContinuousLinearEquiv g (Z x) := heq.self_of_nhds
    rw [hd, ← hpoint] at hj
    rw [← hi] at hh
    exact hj.symm.trans hh.symm
  apply ContinuousLinearMap.ext
  intro v
  have h := hfund (spinCTangentCLM ((C.transition i j x)⁻¹) v)
  have hinv : R x (spinCTangentCLM ((C.transition i j x)⁻¹) v) = v := by
    change spinCTangentIsometry (C.transition i j x)
      (spinCTangentIsometry ((C.transition i j x)⁻¹) v) = v
    rw [map_inv]
    exact (spinCTangentIsometry (C.transition i j x)).apply_symm_apply v
  rw [hinv] at h
  change leviCivitaCartanForm g (q j) x X v =
    R x (leviCivitaCartanForm g (q i) x X (spinCTangentCLM ((C.transition i j x)⁻¹) v)) -
      mvfderiv I R x X (spinCTangentCLM ((C.transition i j x)⁻¹) v)
  exact eq_sub_of_add_eq' h

end Cocycle
end
end IndexTheory.Index.Spin4
