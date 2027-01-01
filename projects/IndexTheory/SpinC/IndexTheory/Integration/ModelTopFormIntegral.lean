import IndexTheory.Integration.EuclideanVolumeForm
import IndexTheory.Integration.TopFormChangeVariables
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Euclidean

/-! # Coordinate formulas for top-form integrals on vector spaces -/

noncomputable section
open Manifold DifferentialGeometry MeasureTheory Module
open scoped Manifold ContDiff

namespace IndexTheory

/-- In positively oriented orthonormal coordinates, a top-form integral is the
Lebesgue integral of its coefficient. -/
theorem integralTopForm_euclidean_basis
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ E)
    (α : DifferentialForm 𝓘(ℝ, E) E n) :
    integralTopForm euclideanMetric
        (ManifoldOrientation.modelSpace b.toBasis.orientation
          (by simpa using finrank_eq_card_basis b.toBasis)) α =
      ∫ x, α x b := by
  borelize E
  let o := ManifoldOrientation.modelSpace b.toBasis.orientation
    (by simpa using finrank_eq_card_basis b.toBasis)
  change integralTopForm euclideanMetric o α = _
  have hd (x : E) : topFormDensity euclideanMetric o α x = α x b := by
    have hv : metricVolumeFormAt euclideanMetric o x b = 1 :=
      metricVolumeFormAt_apply_basis _ _ _ b.toBasis (fun i j => b.inner_eq_ite i j) rfl
    have h := congrArg (fun A : E [⋀^Fin n]→L[ℝ] ℝ => A b)
      (eq_topFormDensity_smul euclideanMetric o α x)
    change α x b = topFormDensity euclideanMetric o α x * metricVolumeFormAt euclideanMetric o x b at h
    rw [hv, mul_one] at h
    exact h.symm
  unfold integralTopForm
  rw [Integral.Measure.riemannianVolumeMeasure_euclideanMetric]
  exact integral_congr_ae (Filter.Eventually.of_forall hd)

/-- The standard coordinate formula uses product Lebesgue measure even though
the coordinate space carries the supremum norm. -/
theorem integralTopForm_pi (m : ℕ)
    (g : SmoothRiemannianMetric 𝓘(ℝ, Fin (m + 1) → ℝ) (Fin (m + 1) → ℝ))
    (α : DifferentialForm 𝓘(ℝ, Fin (m + 1) → ℝ) (Fin (m + 1) → ℝ) (m + 1)) :
    integralTopForm g
        (ManifoldOrientation.modelSpace (Pi.basisFun ℝ (Fin (m + 1))).orientation (by simp)) α =
      ∫ x, α x (Pi.basisFun ℝ (Fin (m + 1))) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) => ℝ)
  let b := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  let oE := ManifoldOrientation.modelSpace b.toBasis.orientation (by simp)
  let oP := ManifoldOrientation.modelSpace (Pi.basisFun ℝ (Fin (m + 1))).orientation (by simp)
  have hmap : b.toBasis.map e.toLinearEquiv = Pi.basisFun ℝ (Fin (m + 1)) := by
    apply Basis.eq_of_apply_eq
    intro i
    ext j
    simp [b, e, EuclideanSpace.basisFun_apply, Pi.single_apply]
  have he (x : EuclideanSpace ℝ (Fin (m + 1))) :
      (e.toDiffeomorph.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv =
        e.toLinearEquiv := by
    ext v
    change mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))
      𝓘(ℝ, Fin (m + 1) → ℝ) e x v = e v
    rw [mfderiv_eq_fderiv]
    exact congrArg (fun L => L v) e.hasFDerivAt.fderiv
  have ho : e.toDiffeomorph.preservesOrientation oE oP := by
    intro x
    change Orientation.map (Fin (m + 1)) _ b.toBasis.orientation = _
    rw [he]
    change Orientation.map (Fin (m + 1)) e.toLinearEquiv b.toBasis.orientation =
      (Pi.basisFun ℝ (Fin (m + 1))).orientation
    exact (b.toBasis.orientation_map e.toLinearEquiv).symm.trans
      (congrArg Basis.orientation hmap)
  rw [← integralTopForm_pullback euclideanMetric g e.toDiffeomorph oE oP ho]
  rw [integralTopForm_euclidean_basis b]
  have hcoeff (x : EuclideanSpace ℝ (Fin (m + 1))) :
      DifferentialForm.pullback e.toDiffeomorph e.toDiffeomorph.contMDiff α x b =
        α (e x) (Pi.basisFun ℝ (Fin (m + 1))) := by
    rw [DifferentialForm.pullback_apply]
    change α (e x) (fun i => mfderiv _ _ e x (b i)) = _
    rw [mfderiv_eq_fderiv, e.hasFDerivAt.fderiv]
    change α (e x) (b.toBasis.map e.toLinearEquiv) = _
    rw [hmap]
  simp_rw [hcoeff]
  exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin (m + 1))).integral_comp' (fun x => α x (Pi.basisFun ℝ (Fin (m + 1))))

end IndexTheory
